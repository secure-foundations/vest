//! Bounds on compiler work, independent of runtime recursion limits.
use crate::ast::*;
use std::collections::HashMap;

const SOURCE_DEPTH: usize = 64;
const ANALYSIS_DEPTH: usize = 64;
pub(crate) const INLINE_DEPTH: usize = 32;

pub(crate) fn inline_error(span: pest::Span<'_>) -> Box<pest::error::Error<Rule>> {
    invalid_token(span, format!(
        "inline format nesting exceeds {INLINE_DEPTH} levels; split the expression into named formats"
    ))
}

/// Check delimiters before the recursive parser sees them. Literals and line
/// comments are opaque here; Pest still checks their syntax.
pub(crate) fn check_source(source: &str) -> BuildResult<()> {
    let mut delimiters = Vec::new();
    let mut tokens = source.char_indices().peekable();
    while let Some((offset, ch)) = tokens.next() {
        match ch {
            '/' if tokens.peek().is_some_and(|(_, c)| *c == '/') => {
                for (_, c) in tokens.by_ref() {
                    if c == '\n' {
                        break;
                    }
                }
            }
            '"' => {
                for (_, c) in tokens.by_ref() {
                    if c == '"' {
                        break;
                    }
                }
            }
            '\'' => {
                if source[offset + 1..].starts_with("\\x") {
                    for _ in 0..4 {
                        tokens.next();
                    }
                } else {
                    tokens.next();
                }
                if tokens.peek().is_some_and(|(_, c)| *c == '\'') {
                    tokens.next();
                }
            }
            '>' if source[offset..].starts_with(">>=") => {
                tokens.next();
                tokens.next();
            }
            '(' | '[' | '{' | '<' => {
                delimiters.push(ch);
                if delimiters.len() > SOURCE_DEPTH {
                    let span = pest::Span::new(source, offset, offset + 1).unwrap();
                    return Err(invalid_token(span, format!(
                        "source nesting exceeds {SOURCE_DEPTH} levels; split the expression into named formats"
                    )));
                }
            }
            ')' | ']' | '}' | '>' => {
                let open = match ch {
                    ')' => '(',
                    ']' => '[',
                    '}' => '{',
                    _ => '<',
                };
                if delimiters.last() == Some(&open) {
                    delimiters.pop();
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn push_fields<'a, 'i>(
    inner: &'a CombinatorInner<'i>,
    depth: usize,
    work: &mut Vec<(&'a Combinator<'i>, usize)>,
) {
    match inner {
        CombinatorInner::Struct(s) => {
            for f in &s.fields {
                match f {
                    StructField::Ordinary { combinator, .. }
                    | StructField::Dependent { combinator, .. } => work.push((combinator, depth)),
                    _ => {}
                }
            }
        }
        CombinatorInner::Choice(c) => match &c.choices {
            Choices::Enums(bs) => work.extend(bs.iter().map(|(_, b)| (b, depth))),
            Choices::Ints(bs) => work.extend(bs.iter().map(|(_, b)| (b, depth))),
            Choices::Arrays(bs) => work.extend(bs.iter().map(|(_, b)| (b, depth))),
        },
        CombinatorInner::Wrap(WrapCombinator { combinator, .. })
        | CombinatorInner::Array(ArrayCombinator { combinator, .. })
        | CombinatorInner::Vec(VecCombinator::Vec(combinator))
        | CombinatorInner::Option(OptionCombinator(combinator)) => work.push((combinator, depth)),
        _ => {}
    }
}

fn check_length(
    len: &LengthExpr<'_>,
    base_depth: usize,
    deps: &mut Vec<(String, usize)>,
) -> BuildResult<()> {
    let mut work = vec![(len, 1)];
    while let Some((len, depth)) = work.pop() {
        if depth > INLINE_DEPTH {
            return Err(inline_error(len.as_span()));
        }
        match len {
            LengthExpr::BinOp { left, right, .. } => {
                work.extend([(left.as_ref(), depth + 1), (right.as_ref(), depth + 1)]);
            }
            LengthExpr::SizeOf { format_name, .. } => {
                deps.push((format_name.name.clone(), base_depth + depth));
            }
            _ => {}
        }
    }
    Ok(())
}

fn const_dependency(c: &ConstCombinator<'_>, depth: usize) -> Option<(String, usize)> {
    let name = match c {
        ConstCombinator::ConstCombinatorInvocation { name, .. } => name,
        ConstCombinator::ConstEnum(c) => &c.combinator.func,
        _ => return None,
    };
    Some((name.name.clone(), depth))
}

pub(crate) fn check_shape(root: &Combinator<'_>) -> BuildResult<Vec<(String, usize)>> {
    let mut work = vec![(root, 1)];
    let mut deps = Vec::new();
    while let Some((node, depth)) = work.pop() {
        if depth > INLINE_DEPTH {
            return Err(inline_error(node.span));
        }
        if let Some(next) = &node.and_then {
            work.push((next, depth + 1));
        }
        match &node.inner {
            CombinatorInner::Invocation(inv) => deps.push((inv.func.name.clone(), depth)),
            CombinatorInner::ConstraintEnum(c) => {
                deps.push((c.combinator.func.name.clone(), depth))
            }
            CombinatorInner::Bytes(b) => check_length(&b.len, depth, &mut deps)?,
            CombinatorInner::Array(a) => check_length(&a.len, depth, &mut deps)?,
            CombinatorInner::Struct(s) => {
                if s.fields.len() + depth > INLINE_DEPTH + 1 {
                    return Err(inline_error(node.span));
                }
                for field in &s.fields {
                    if let StructField::Const { combinator, .. } = field {
                        deps.extend(const_dependency(combinator, depth));
                    }
                }
            }
            CombinatorInner::Wrap(w) => {
                deps.extend(
                    w.prior
                        .iter()
                        .chain(&w.post)
                        .filter_map(|c| const_dependency(c, depth)),
                );
            }
            CombinatorInner::Bits(b) => {
                for field in &b.fields {
                    if let BitFieldCombinator::Invocation(inv) = field.combinator() {
                        deps.push((inv.func.name.clone(), depth));
                    }
                }
            }
            _ => {}
        }
        push_fields(&node.inner, depth + 1, &mut work);
    }
    Ok(deps)
}

pub(crate) fn check_dependencies(definitions: &[Definition<'_>]) -> BuildResult<()> {
    let mut graph = HashMap::new();
    let mut edges = HashMap::new();
    let mut spans = HashMap::new();
    let mut transparent = std::collections::HashSet::new();
    for def in definitions {
        let (name, deps) = match def {
            Definition::Combinator {
                name,
                combinator,
                param_defns,
                ..
            } => {
                if !matches!(
                    combinator.inner,
                    CombinatorInner::Struct(_)
                        | CombinatorInner::Choice(_)
                        | CombinatorInner::Enum(_)
                        | CombinatorInner::Bits(_)
                ) {
                    transparent.insert(name.name.as_str());
                }
                let mut deps = check_shape(combinator)?;
                for ParamDefn::Dependent {
                    combinator, span, ..
                } in param_defns
                {
                    deps.extend(check_shape(&Combinator {
                        inner: combinator.clone(),
                        and_then: None,
                        span: *span,
                    })?);
                }
                (name, deps)
            }
            Definition::ConstCombinator {
                name,
                const_combinator,
                ..
            } => {
                let deps = const_dependency(const_combinator, 1).into_iter().collect();
                (name, deps)
            }
            _ => continue,
        };
        spans.insert(name.name.as_str(), name.span);
        graph.insert(
            name.name.clone(),
            deps.iter().map(|(child, _)| child.clone()).collect(),
        );
        edges.insert(name.name.clone(), deps);
    }
    let mut analyses = HashMap::new();
    let mut aliases = HashMap::new();
    for component in crate::utils::tarjan_scc(&graph) {
        let mut analysis_depth = component.len();
        for name in &component {
            let Some(children) = edges.get(name) else {
                continue;
            };
            for (child, depth) in children {
                analysis_depth = analysis_depth
                    .max(component.len() - 1 + depth + analyses.get(child).copied().unwrap_or(0));
            }
        }
        for name in component {
            if analysis_depth > ANALYSIS_DEPTH {
                if let Some(span) = spans.get(name.as_str()) {
                    return Err(invalid_token(
                        *span,
                        format!("format dependency nesting exceeds {ANALYSIS_DEPTH} levels"),
                    ));
                }
            }
            analyses.insert(name.clone(), analysis_depth);
            // Nominal format calls stop type/combinator expansion; only
            // transparent value definitions contribute their children's depth.
            let inline = if transparent.contains(name.as_str()) {
                edges
                    .get(&name)
                    .into_iter()
                    .flatten()
                    .map(|(child, depth)| depth + aliases.get(child).copied().unwrap_or(0))
                    .max()
                    .unwrap_or(1)
            } else {
                0
            };
            if inline > INLINE_DEPTH {
                return Err(inline_error(spans[name.as_str()]));
            }
            aliases.insert(name, inline);
        }
    }
    Ok(())
}
