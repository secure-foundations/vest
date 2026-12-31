use std::collections::{HashMap, HashSet};
use std::hash::DefaultHasher;

#[derive(Default, Clone)]
pub struct VestHasherBuilder;

impl std::hash::BuildHasher for VestHasherBuilder {
    type Hasher = DefaultHasher;

    fn build_hasher(&self) -> Self::Hasher {
        DefaultHasher::new()
    }
}

/// Compute SCCs via Tarjan's algorithm.
/// Returns SCCs in reverse-topological order (callee SCCs before caller SCCs).
/// Each SCC is a `Vec<String>`; single-node SCCs with no self-edge are non-recursive.
pub fn tarjan_scc(graph: &HashMap<String, Vec<String>>) -> Vec<Vec<String>> {
    struct State {
        index_counter: usize,
        stack: Vec<String>,
        on_stack: HashSet<String>,
        index: HashMap<String, usize>,
        lowlink: HashMap<String, usize>,
        sccs: Vec<Vec<String>>,
    }

    fn discover(v: &str, s: &mut State) {
        s.index.insert(v.to_string(), s.index_counter);
        s.lowlink.insert(v.to_string(), s.index_counter);
        s.index_counter += 1;
        s.stack.push(v.to_string());
        s.on_stack.insert(v.to_string());
    }
    fn finish(v: &str, s: &mut State) {
        if s.lowlink[v] == s.index[v] {
            let mut scc = Vec::new();
            loop {
                let w = s.stack.pop().unwrap();
                s.on_stack.remove(&w);
                scc.push(w.clone());
                if w == v {
                    break;
                }
            }
            s.sccs.push(scc);
        }
    }

    let mut state = State {
        index_counter: 0,
        stack: Vec::new(),
        on_stack: HashSet::new(),
        index: HashMap::new(),
        lowlink: HashMap::new(),
        sccs: Vec::new(),
    };

    // Iterate in sorted order for determinism.
    let mut nodes: Vec<&str> = graph.keys().map(|s| s.as_str()).collect();
    nodes.sort_unstable();
    for v in nodes {
        if !state.index.contains_key(v) {
            discover(v, &mut state);
            let mut work = vec![(v, 0)];
            while let Some((node, next)) = work.last_mut() {
                let node = *node;
                if let Some(child) = graph.get(node).and_then(|neighbors| neighbors.get(*next)) {
                    *next += 1;
                    if !state.index.contains_key(child) {
                        discover(child, &mut state);
                        work.push((child.as_str(), 0));
                    } else if state.on_stack.contains(child) {
                        *state.lowlink.get_mut(node).unwrap() =
                            state.lowlink[node].min(state.index[child]);
                    }
                } else {
                    work.pop();
                    finish(node, &mut state);
                    if let Some((parent, _)) = work.last() {
                        *state.lowlink.get_mut(*parent).unwrap() =
                            state.lowlink[*parent].min(state.lowlink[node]);
                    }
                }
            }
        }
    }

    state.sccs
}

/// Returns true if an SCC is recursive (size > 1, or a singleton with a self-edge).
pub fn scc_is_recursive(scc: &[String], graph: &HashMap<String, Vec<String>>) -> bool {
    if scc.len() > 1 {
        return true;
    }
    let name = &scc[0];
    graph.get(name).is_some_and(|deps| deps.contains(name))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_graph(edges: &[(&str, &[&str])]) -> HashMap<String, Vec<String>> {
        edges
            .iter()
            .map(|(k, vs)| (k.to_string(), vs.iter().map(|s| s.to_string()).collect()))
            .collect()
    }

    #[test]
    fn test_tarjan_self_loop() {
        let g = mk_graph(&[("a", &["a"])]);
        let sccs = tarjan_scc(&g);
        assert_eq!(sccs.len(), 1);
        assert_eq!(sccs[0], vec!["a".to_string()]);
        assert!(scc_is_recursive(&sccs[0], &g));
    }

    #[test]
    fn test_tarjan_2_cycle() {
        let g = mk_graph(&[("expr", &["list"]), ("list", &["expr"])]);
        let sccs = tarjan_scc(&g);
        assert_eq!(sccs.len(), 1);
        assert_eq!(sccs[0].len(), 2);
        assert!(scc_is_recursive(&sccs[0], &g));
    }

    #[test]
    fn test_tarjan_acyclic() {
        let g = mk_graph(&[("a", &["b"]), ("b", &["c"]), ("c", &[])]);
        let sccs = tarjan_scc(&g);
        assert_eq!(sccs.len(), 3);
        for scc in &sccs {
            assert!(!scc_is_recursive(scc, &g));
        }
    }

    #[test]
    fn test_tarjan_5member_cycle() {
        let g = mk_graph(&[
            ("expr", &["expr_v"]),
            ("expr_v", &["list"]),
            ("list", &["list_v"]),
            ("list_v", &["list_v_cons"]),
            ("list_v_cons", &["expr", "list"]),
        ]);
        let sccs = tarjan_scc(&g);
        assert_eq!(sccs.len(), 1);
        assert_eq!(sccs[0].len(), 5);
        assert!(scc_is_recursive(&sccs[0], &g));
    }

    #[test]
    fn test_tarjan_mixed() {
        // enum_kind is non-recursive; expr/list form a 2-cycle
        let g = mk_graph(&[
            ("expr_kind", &[]),
            ("list_kind", &[]),
            ("expr", &["expr_kind", "list"]),
            ("list", &["list_kind", "expr"]),
        ]);
        let sccs = tarjan_scc(&g);
        // 4 SCCs: {expr_kind}, {list_kind}, {expr,list}
        let recursive: Vec<_> = sccs.iter().filter(|s| scc_is_recursive(s, &g)).collect();
        assert_eq!(recursive.len(), 1);
        assert_eq!(recursive[0].len(), 2);
    }
}
