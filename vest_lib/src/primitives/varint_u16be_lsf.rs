//! Unsigned variable-length integer built from big-endian 16-bit groups,
//! least-significant group first.
//!
//! ```text
//! varint := group+
//! group  := u16, big-endian
//!           bit 15      1 = another group follows, 0 = this is the last group
//!           bits 14..0  the next 15 bits of the value, least-significant group first
//! ```
//!
//! The value is a full `u64`. At most five groups are accepted, and the fifth group may set
//! only bits 3..0 (bits 14..4 of a fifth group would lie beyond the 64th bit of the value).
//! With `MINIMAL = true` (the default) every value has exactly one encoding: a final group
//! with a zero payload is rejected unless it is the only group.
//!
//! For values `0..=32767` the encoding is byte-identical to a big-endian `u16`.
use crate::combinators::disjoint::disjointness_lemmas;
use crate::core::exec::output::*;
use crate::core::exec::parser::*;
use crate::{
    combinators::mapped::spec::*,
    combinators::*,
    core::{exec::*, proof::*, spec::*},
};
use input::InputBuf;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::power::*;
use vstd::prelude::*;

verus! {

pub const GROUP_CONTINUATION: u16 = 0x8000;

pub const GROUP_PAYLOAD_MASK: u16 = 0x7fff;

pub const GROUP_BYTES: usize = 2;

/// A full `u64` needs at most five groups: 4 * 15 + 4 = 64 bits.
pub const VARINT_U16BE_LSF_MAX_GROUPS: usize = 5;

pub const FIFTH_GROUP_LIMIT: u16 = 0x10;

/// Value of a sequence of groups, least-significant group first. The continuation bit of
/// each group is ignored.
pub open spec fn nat_from_groups_lsf(groups: Seq<u16>) -> nat
    decreases groups.len(),
{
    if groups.len() == 0 {
        0
    } else {
        (groups[0] % 32768) as nat + 32768 * nat_from_groups_lsf(groups.drop_first())
    }
}

/// Shortest sequence of group payloads encoding `n`, least-significant group first.
/// Continuation bits are not set.
pub open spec fn nat_to_groups_lsf(n: nat) -> Seq<u16>
    decreases n,
{
    if n < 32768 {
        seq![n as u16]
    } else {
        seq![(n % 32768) as u16] + nat_to_groups_lsf(n / 32768)
    }
}

pub type GroupFmt = Refined<U16Be, PredFnSpec<u16>>;

/// A group with the continuation bit set.
pub open spec fn continuation_group() -> GroupFmt {
    Refined(U16Be, |g: u16| g & GROUP_CONTINUATION != 0)
}

/// A group with the continuation bit clear.
pub open spec fn terminal_group() -> GroupFmt {
    Refined(U16Be, |g: u16| g & GROUP_CONTINUATION == 0)
}

pub type VarintU16BeLsfFmt__<const MINIMAL: bool> = Mapped<
    Refined<Repeat<GroupFmt, GroupFmt>, PredFnSpec<(Seq<u16>, u16)>>,
    FnSpecMapper<(Seq<u16>, u16), u64>,
>;

pub open spec fn varint_u16be_lsf_fmt<const MINIMAL: bool>() -> VarintU16BeLsfFmt__<MINIMAL> {
    Mapped {
        inner: Refined(
            Repeat(continuation_group(), terminal_group()),
            |pair: (Seq<u16>, u16)|
                {
                    let (cont_groups, term_group) = pair;
                    &&& cont_groups.len() < VARINT_U16BE_LSF_MAX_GROUPS
                    &&& cont_groups.len() == VARINT_U16BE_LSF_MAX_GROUPS - 1 ==> term_group
                        < FIFTH_GROUP_LIMIT
                    &&& MINIMAL ==> (cont_groups.len() > 0 ==> term_group != 0)
                },
        ),
        mapper: (
            |pair: (Seq<u16>, u16)|
                {
                    let (cont_groups, term_group) = pair;
                    nat_from_groups_lsf(cont_groups.push(term_group)) as u64
                },
            |n: u64|
                {
                    let groups = nat_to_groups_lsf(n as nat);
                    let cont_groups = groups.drop_last().map_values(
                        |g: u16| g | GROUP_CONTINUATION,
                    );
                    (cont_groups, groups.last())
                },
        ),
    }
}

pub proof fn lemma_pow32768_succ(exp: nat)
    ensures
        pow(32768, exp + 1) == pow(32768, exp) * 32768,
{
    lemma_pow_adds(32768, exp, 1);
    lemma_pow1(32768);
}

/// `16 * 32768^4 == 2^64`.
pub proof fn lemma_pow32768_4()
    ensures
        16 * pow(32768, 4) == 0x1_0000_0000_0000_0000,
{
    reveal_with_fuel(pow, 5);
}

pub proof fn lemma_from_groups_lsf_empty(groups: Seq<u16>)
    requires
        groups.len() == 0,
    ensures
        nat_from_groups_lsf(groups) == 0,
{
}

pub proof fn lemma_from_groups_lsf_cons(g: u16, rest: Seq<u16>)
    ensures
        nat_from_groups_lsf(seq![g] + rest) == (g % 32768) as nat + 32768 * nat_from_groups_lsf(
            rest,
        ),
{
    assert((seq![g] + rest).drop_first() =~= rest);
}

pub proof fn lemma_from_groups_lsf_skip(groups: Seq<u16>, j: int)
    requires
        0 <= j < groups.len(),
    ensures
        nat_from_groups_lsf(groups.skip(j)) == (groups[j] % 32768) as nat + 32768
            * nat_from_groups_lsf(groups.skip(j + 1)),
{
    assert(groups.skip(j).drop_first() =~= groups.skip(j + 1));
}

pub proof fn lemma_from_groups_lsf_skip_le(groups: Seq<u16>, j: int)
    requires
        0 <= j <= groups.len(),
    ensures
        nat_from_groups_lsf(groups.skip(j)) <= nat_from_groups_lsf(groups),
    decreases j,
{
    if j == 0 {
        assert(groups.skip(0) =~= groups);
    } else {
        lemma_from_groups_lsf_skip_le(groups, j - 1);
        lemma_from_groups_lsf_skip(groups, j - 1);
    }
}

/// Bounds the value of at most `k + 1` groups whose `(k + 1)`-th group carries at most 4 bits.
pub proof fn lemma_from_groups_lsf_upper_bound(groups: Seq<u16>, k: nat)
    requires
        groups.len() <= k + 1,
        groups.len() == k + 1 ==> groups.last() % 32768 < 16,
    ensures
        nat_from_groups_lsf(groups) < 16 * pow(32768, k),
    decreases groups.len(),
{
    lemma_pow_positive(32768, k);
    if groups.len() == 0 {
    } else {
        let rest = groups.drop_first();
        if k == 0 {
            assert(rest.len() == 0);
            lemma_from_groups_lsf_empty(rest);
            lemma_pow0(32768);
        } else {
            let k1 = (k - 1) as nat;
            if rest.len() > 0 {
                assert(rest.last() == groups.last());
            }
            lemma_from_groups_lsf_upper_bound(rest, k1);
            lemma_pow32768_succ(k1);
            let p = (groups[0] % 32768) as nat;
            let r = nat_from_groups_lsf(rest);
            let b = pow(32768, k1);
            assert(p + 32768 * r < 16 * (b * 32768)) by (nonlinear_arith)
                requires
                    p < 32768,
                    r < 16 * b,
            ;
        }
    }
}

pub proof fn lemma_from_groups_lsf_modulo(groups: Seq<u16>)
    ensures
        nat_from_groups_lsf(groups) == nat_from_groups_lsf(
            groups.map_values(|g: u16| (g % 32768) as u16),
        ),
    decreases groups.len(),
{
    if groups.len() > 0 {
        let rest = groups.drop_first();
        lemma_from_groups_lsf_modulo(rest);
        assert(groups.map_values(|g: u16| (g % 32768) as u16).drop_first() =~= rest.map_values(
            |g: u16| (g % 32768) as u16,
        ));
    }
}

/// Groups whose last payload is non-zero encode a non-zero value.
pub proof fn lemma_from_groups_lsf_positive(groups: Seq<u16>)
    requires
        groups.len() > 0,
        groups.last() % 32768 != 0,
    ensures
        nat_from_groups_lsf(groups) > 0,
    decreases groups.len(),
{
    let rest = groups.drop_first();
    if rest.len() > 0 {
        assert(rest.last() == groups.last());
        lemma_from_groups_lsf_positive(rest);
    }
}

pub proof fn lemma_to_groups_lsf_props(n: nat)
    ensures
        nat_to_groups_lsf(n).len() > 0,
        n < 32768 ==> nat_to_groups_lsf(n) == seq![n as u16],
        n >= 32768 ==> nat_to_groups_lsf(n) == seq![(n % 32768) as u16] + nat_to_groups_lsf(
            n / 32768,
        ),
        nat_to_groups_lsf(n).len() > 1 ==> n >= 32768,
        n > 0 ==> nat_to_groups_lsf(n).last() != 0,
        forall|i: int|
            0 <= i < nat_to_groups_lsf(n).len() ==> #[trigger] nat_to_groups_lsf(n)[i] < 32768,
    decreases n,
{
    if n >= 32768 {
        let q = n / 32768;
        assert(q >= 1);
        lemma_to_groups_lsf_props(q);
        let groups = nat_to_groups_lsf(n);
        let rest = nat_to_groups_lsf(q);
        assert(groups.last() == rest.last());
        assert forall|i: int| 0 <= i < groups.len() implies #[trigger] groups[i] < 32768 by {
            if i > 0 {
                assert(groups[i] == rest[i - 1]);
            }
        }
    }
}

/// A value below `16 * 32768^k` needs at most `k + 1` groups, and if it needs exactly
/// `k + 1` then the last one carries at most 4 bits.
pub proof fn lemma_to_groups_lsf_bound(n: nat, k: nat)
    requires
        n < 16 * pow(32768, k),
    ensures
        nat_to_groups_lsf(n).len() <= k + 1,
        nat_to_groups_lsf(n).len() == k + 1 ==> nat_to_groups_lsf(n).last() < 16,
    decreases k,
{
    lemma_to_groups_lsf_props(n);
    if n < 32768 {
        if k == 0 {
            lemma_pow0(32768);
        }
    } else {
        if k == 0 {
            lemma_pow0(32768);
            assert(false);
        }
        let k1 = (k - 1) as nat;
        let q = n / 32768;
        lemma_pow32768_succ(k1);
        let b = pow(32768, k1);
        assert(n < 32768 * (16 * b)) by (nonlinear_arith)
            requires
                n < 16 * (b * 32768),
        ;
        lemma_multiply_divide_lt(n as int, 32768, 16 * b);
        lemma_to_groups_lsf_bound(q, k1);
        lemma_to_groups_lsf_props(q);
        assert(nat_to_groups_lsf(n).last() == nat_to_groups_lsf(q).last());
    }
}

/// Every `u64` needs at most five groups, and a fifth group carries at most 4 bits.
pub proof fn lemma_to_groups_lsf_u64_bound(v: u64)
    ensures
        nat_to_groups_lsf(v as nat).len() <= VARINT_U16BE_LSF_MAX_GROUPS,
        nat_to_groups_lsf(v as nat).len() == VARINT_U16BE_LSF_MAX_GROUPS ==> nat_to_groups_lsf(
            v as nat,
        ).last() < FIFTH_GROUP_LIMIT,
{
    lemma_pow32768_4();
    lemma_to_groups_lsf_bound(v as nat, 4);
}

pub proof fn lemma_to_from_groups_lsf_roundtrip(n: nat)
    ensures
        nat_from_groups_lsf(nat_to_groups_lsf(n)) == n,
    decreases n,
{
    lemma_to_groups_lsf_props(n);
    if n < 32768 {
        lemma_from_groups_lsf_cons(n as u16, Seq::empty());
        assert(seq![n as u16] + Seq::<u16>::empty() =~= seq![n as u16]);
        lemma_from_groups_lsf_empty(Seq::<u16>::empty());
    } else {
        let q = n / 32768;
        lemma_to_from_groups_lsf_roundtrip(q);
        lemma_from_groups_lsf_cons((n % 32768) as u16, nat_to_groups_lsf(q));
        lemma_fundamental_div_mod(n as int, 32768);
    }
}

pub proof fn lemma_from_to_groups_lsf_roundtrip(groups: Seq<u16>)
    requires
        groups.len() > 0,
        groups.len() > 1 ==> groups.last() != 0,
        forall|i: int| 0 <= i < groups.len() ==> groups[i] < 32768,
    ensures
        nat_to_groups_lsf(nat_from_groups_lsf(groups)) == groups,
    decreases groups.len(),
{
    let g = groups[0];
    let rest = groups.drop_first();
    assert(groups =~= seq![g] + rest);
    lemma_from_groups_lsf_cons(g, rest);
    let n = nat_from_groups_lsf(groups);
    if rest.len() == 0 {
        lemma_from_groups_lsf_empty(rest);
        assert(n == g as nat);
        assert(groups =~= seq![g]);
    } else {
        assert(rest.last() == groups.last());
        lemma_from_to_groups_lsf_roundtrip(rest);
        let r = nat_from_groups_lsf(rest);
        lemma_from_groups_lsf_positive(rest);
        assert(n >= 32768);
        lemma_fundamental_div_mod_converse(n as int, 32768, r as int, g as int);
        lemma_to_groups_lsf_props(n);
    }
}

pub broadcast proof fn lemma_group_payload_mask(g: u16)
    by (bit_vector)
    ensures
        #[trigger] (g & GROUP_PAYLOAD_MASK) == g % 32768,
{
}

pub proof fn lemma_group_bits()
    ensures
        forall|g: u16| #![auto] (g | GROUP_CONTINUATION) & GROUP_CONTINUATION != 0,
        forall|g: u16| #![auto] g < 32768 ==> g & GROUP_CONTINUATION == 0,
        forall|g: u16| #![auto] g & GROUP_CONTINUATION == 0 ==> g < 32768,
        forall|g: u16| #![auto] ((g | GROUP_CONTINUATION) % 32768) == g % 32768,
        forall|g: u16|
            #![auto]
            g & GROUP_CONTINUATION != 0 ==> ((g % 32768) | GROUP_CONTINUATION) == g,
{
    assert(forall|g: u16| #![auto] (g | GROUP_CONTINUATION) & GROUP_CONTINUATION != 0)
        by (bit_vector);
    assert(forall|g: u16| #![auto] g < 32768 ==> g & GROUP_CONTINUATION == 0) by (bit_vector);
    assert(forall|g: u16| #![auto] g & GROUP_CONTINUATION == 0 ==> g < 32768) by (bit_vector);
    assert(forall|g: u16| #![auto] ((g | GROUP_CONTINUATION) % 32768) == g % 32768)
        by (bit_vector);
    assert(forall|g: u16|
        #![auto]
        g & GROUP_CONTINUATION != 0 ==> ((g % 32768) | GROUP_CONTINUATION) == g) by (bit_vector);
}

proof fn lemma_u64_shr15_is_div(v: u64)
    by (bit_vector)
    ensures
        (v >> 15usize) as nat == v as nat / 32768,
{
}

proof fn lemma_u64_low15_is_mod(v: u64)
    by (bit_vector)
    ensures
        (v & 0x7fffu64) as nat == v as nat % 32768,
{
}

proof fn lemma_u64_shl15_or_is_group(v: u64, g: u16)
    by (bit_vector)
    ensures
        (((v << 15usize) | (g & 0x7fffu16) as u64) as nat) == (v as nat * 32768 + (g % 32768) as nat)
            % (0x1_0000_0000_0000_0000nat),
{
}

proof fn lemma_star_byte_len_groups(vs: Seq<u16>)
    ensures
        Star(continuation_group()).byte_len(vs) == GROUP_BYTES * vs.len(),
    decreases vs.len(),
{
    reveal(<Star<_> as SpecByteLen>::byte_len);
    if vs.len() > 0 {
        let prefix = vs.drop_last();
        lemma_star_byte_len_groups(prefix);
    }
}

pub proof fn lemma_varint_u16be_lsf_fmt_byte_len<const MINIMAL: bool>(v: u64)
    ensures
        varint_u16be_lsf_fmt::<MINIMAL>().byte_len(v) == GROUP_BYTES * nat_to_groups_lsf(
            v as nat,
        ).len(),
{
    lemma_to_groups_lsf_props(v as nat);
    let groups = nat_to_groups_lsf(v as nat);
    let cont_groups = groups.drop_last().map_values(|g: u16| g | GROUP_CONTINUATION);
    lemma_star_byte_len_groups(cont_groups);
}

/// Every `u64` is consistent with the format: its canonical encoding fits in five groups.
pub proof fn lemma_varint_u16be_lsf_fmt_consistent<const MINIMAL: bool>(v: u64)
    ensures
        varint_u16be_lsf_fmt::<MINIMAL>().consistent(v),
{
    reveal(<Star<_> as Consistency>::consistent);
    lemma_to_groups_lsf_props(v as nat);
    lemma_to_groups_lsf_u64_bound(v);
    lemma_group_bits();
    let groups = nat_to_groups_lsf(v as nat);
    let cont_groups = groups.drop_last().map_values(|g: u16| g | GROUP_CONTINUATION);
    let term_group = groups.last();
    assert(term_group < 32768);
    assert forall|i: int| 0 <= i < cont_groups.len() implies continuation_group().consistent(
        #[trigger] cont_groups[i],
    ) by {
        assert(cont_groups[i] == groups[i] | GROUP_CONTINUATION);
    }
    if cont_groups.len() > 0 {
        assert(v as nat >= 32768);
        assert(term_group != 0);
    }
}

pub proof fn lemma_varint_u16be_lsf_fmt_sound_nonmal_inv()
    ensures
        varint_u16be_lsf_fmt::<true>().sound_inv(),
        varint_u16be_lsf_fmt::<true>().nonmal_inv(),
{
    reveal(<Star<_> as Consistency>::consistent);
    let fmt = varint_u16be_lsf_fmt::<true>();
    lemma_group_bits();
    assert forall|pair| fmt.inner.consistent(pair) implies (fmt.mapper.1)((fmt.mapper.0)(pair))
        == pair by {
        let (cont_groups, term_group) = pair;
        let groups = cont_groups.push(term_group);
        assert(groups.last() == term_group);
        assert(term_group < 32768);
        lemma_from_groups_lsf_upper_bound(groups, 4);
        lemma_pow32768_4();
        let n = nat_from_groups_lsf(groups);
        assert((n as u64) as nat == n);

        let payload = groups.map_values(|g: u16| (g % 32768) as u16);
        lemma_from_groups_lsf_modulo(groups);
        assert forall|i: int| 0 <= i < payload.len() implies payload[i] < 32768 by {}
        assert(payload.last() == term_group);
        lemma_from_to_groups_lsf_roundtrip(payload);
        let encoded = nat_to_groups_lsf(n);
        assert(encoded == payload);
        assert(encoded.last() == term_group);
        assert forall|i: int|
            0 <= i < cont_groups.len() implies encoded.drop_last().map_values(
            |g: u16| g | GROUP_CONTINUATION,
        )[i] == cont_groups[i] by {
            let g = cont_groups[i];
            assert(g == groups[i]);
            assert(g & GROUP_CONTINUATION != 0);
        }
        assert(encoded.drop_last().map_values(|g: u16| g | GROUP_CONTINUATION) =~= cont_groups);
    }
}

pub proof fn lemma_varint_u16be_lsf_fmt_unambiguous<const MINIMAL: bool>()
    ensures
        varint_u16be_lsf_fmt::<MINIMAL>().unambiguous(),
{
    broadcast use disjointness_lemmas;

    let fmt = varint_u16be_lsf_fmt::<MINIMAL>();
    lemma_group_bits();
    assert forall|o: u64| #[trigger] (fmt.mapper.0)((fmt.mapper.1)(o)) == o by {
        let groups = nat_to_groups_lsf(o as nat);
        lemma_to_groups_lsf_props(o as nat);
        let cont_groups = groups.drop_last().map_values(|g: u16| g | GROUP_CONTINUATION);
        let groups2 = cont_groups.push(groups.last());

        lemma_to_from_groups_lsf_roundtrip(o as nat);
        lemma_from_groups_lsf_modulo(groups);
        lemma_from_groups_lsf_modulo(groups2);
        let m1 = groups2.map_values(|g: u16| (g % 32768) as u16);
        let m2 = groups.map_values(|g: u16| (g % 32768) as u16);
        assert(m1 =~= m2);
    }
}

/// Serializing a nonempty sequence of continuation groups is the first group followed by the
/// rest. (`Star::lemma_spec_serialize_cons` needs a `Copy` element format, which a refinement
/// by a spec closure is not.)
proof fn lemma_star_groups_serialize_cons(first: u16, rest: Seq<u16>)
    ensures
        Star(continuation_group()).spec_serialize(seq![first] + rest) == continuation_group().spec_serialize(
            first,
        ) + Star(continuation_group()).spec_serialize(rest),
{
    use crate::combinators::star::proof::lemma_fold_left_accumulate_seq;
    reveal(<Star<_> as SpecSerializer>::spec_serialize);

    let f = |acc: Seq<u8>, elem: u16| acc + continuation_group().spec_serialize(elem);
    let values = seq![first] + rest;
    assert(values.len() > 0);
    assert(values[0] == first);
    assert(values[1..] =~= rest);
    assert forall|acc: Seq<u8>, x: Seq<u8>, y: u16| #[trigger]
        f(acc + x, y) == acc + #[trigger] f(x, y) by {}
    values.lemma_fold_left_alt(Seq::empty(), f);
    rest.lemma_fold_left_alt(continuation_group().spec_serialize(first), f);
    lemma_fold_left_accumulate_seq(rest, continuation_group().spec_serialize(first), f);
}

proof fn lemma_star_groups_serialize_suffix_step(vs: Seq<u16>, i: int)
    requires
        0 <= i < vs.len(),
    ensures
        Star(continuation_group()).spec_serialize(vs[i..]) == continuation_group().spec_serialize(
            vs[i],
        ) + Star(continuation_group()).spec_serialize(vs[i + 1..]),
{
    assert(vs[i..] =~= seq![vs[i]] + vs[i + 1..]);
    lemma_star_groups_serialize_cons(vs[i], vs[i + 1..]);
}

/// Characterizes the continuation-group star over `k` already-scanned groups.
proof fn lemma_star_scan(ibuf: Seq<u8>, k: int, groups: Seq<u16>)
    requires
        0 <= k,
        2 * k <= ibuf.len(),
        k <= groups.len(),
        forall|j: int|
            0 <= j < k ==> #[trigger] groups[j] & GROUP_CONTINUATION != 0 && U16Be.spec_parse(
                ibuf.skip(2 * j),
            ) == Some((2int, groups[j])),
    ensures
        ({
            let star = Star(continuation_group());
            let (n, vs) = star.parse_rec(ibuf);
            let (n_rest, vs_rest) = star.parse_rec(ibuf.skip(2 * k));
            n == 2 * k + n_rest && vs == groups.take(k) + vs_rest
        }),
    decreases k,
{
    let star = Star(continuation_group());
    if k == 0 {
        assert(ibuf.skip(0) =~= ibuf);
        assert(groups.take(0) + star.parse_rec(ibuf).1 =~= star.parse_rec(ibuf).1);
    } else {
        assert(ibuf.skip(0) =~= ibuf);
        assert(groups[0] & GROUP_CONTINUATION != 0 && U16Be.spec_parse(ibuf.skip(2int * 0)) == Some(
            (2int, groups[0]),
        ));
        let ibuf1 = ibuf.skip(2);
        let groups1 = groups.drop_first();
        let k1 = k - 1;
        assert forall|j: int| 0 <= j < k1 implies #[trigger] groups1[j] & GROUP_CONTINUATION != 0
            && U16Be.spec_parse(ibuf1.skip(2 * j)) == Some((2int, groups1[j])) by {
            assert(groups1[j] == groups[j + 1]);
            assert(ibuf1.skip(2 * j) =~= ibuf.skip(2 * (j + 1)));
            assert(groups[j + 1] & GROUP_CONTINUATION != 0 && U16Be.spec_parse(
                ibuf.skip(2 * (j + 1)),
            ) == Some((2int, groups[j + 1])));
        }
        lemma_star_scan(ibuf1, k1, groups1);
        assert(ibuf1.skip(2 * k1) =~= ibuf.skip(2 * k));
        assert(ibuf[2int..] =~= ibuf1);
        let vs_rest = star.parse_rec(ibuf.skip(2 * k)).1;
        assert(seq![groups[0]] + (groups1.take(k1) + vs_rest) =~= groups.take(k) + vs_rest);
    }
}

/// The continuation-group star stops at a group that is missing or has no continuation bit.
proof fn lemma_star_stop(ibuf: Seq<u8>)
    requires
        match U16Be.spec_parse(ibuf) {
            Some((_, g)) => g & GROUP_CONTINUATION == 0,
            None => true,
        },
    ensures
        Star(continuation_group()).parse_rec(ibuf) == (0int, Seq::<u16>::empty()),
{
}

/// Relates the inner (wire-level) parse to a scan that found `k` continuation groups.
proof fn lemma_inner_parse_from_scan<const MINIMAL: bool>(
    ibuf: Seq<u8>,
    k: int,
    groups: Seq<u16>,
)
    requires
        0 <= k,
        2 * k <= ibuf.len(),
        k <= groups.len(),
        forall|j: int|
            0 <= j < k ==> #[trigger] groups[j] & GROUP_CONTINUATION != 0 && U16Be.spec_parse(
                ibuf.skip(2 * j),
            ) == Some((2int, groups[j])),
        match U16Be.spec_parse(ibuf.skip(2 * k)) {
            Some((_, g)) => g & GROUP_CONTINUATION == 0,
            None => true,
        },
    ensures
        Repeat(continuation_group(), terminal_group()).spec_parse(ibuf) == match U16Be.spec_parse(
            ibuf.skip(2 * k),
        ) {
            Some((_, g)) => Some((2 * k + 2, (groups.take(k), g))),
            None => None,
        },
{
    reveal(<Star<_> as SpecParser>::spec_parse);
    let star = Star(continuation_group());
    lemma_star_scan(ibuf, k, groups);
    lemma_star_stop(ibuf.skip(2 * k));
    assert(groups.take(k) + Seq::<u16>::empty() =~= groups.take(k));
    assert(ibuf[2 * k..] =~= ibuf.skip(2 * k));
    if let Some((n, g)) = U16Be.spec_parse(ibuf.skip(2 * k)) {
        assert(n == 2);
    }
}

/// Scans the wire groups of one varint. On success returns the groups (only the first
/// `count` are meaningful) and their count.
#[verifier::loop_isolation(false)]
fn scan_groups<const MINIMAL: bool>(ibuf: &&[u8]) -> (out: PResult<
    ([u16; VARINT_U16BE_LSF_MAX_GROUPS], usize),
>)
    ensures
        out matches Ok((n, (groups, count))) ==> {
            let gs = groups@.take(count as int);
            &&& 0 < count <= VARINT_U16BE_LSF_MAX_GROUPS
            &&& n == GROUP_BYTES * count
            &&& n <= ibuf@.len()
            &&& varint_u16be_lsf_fmt::<MINIMAL>().inner.spec_parse(ibuf@) == Some(
                (n as int, (gs.drop_last(), gs.last())),
            )
        },
        out is Err ==> varint_u16be_lsf_fmt::<MINIMAL>().inner.spec_parse(ibuf@) is None,
{
    let ghost fmt = varint_u16be_lsf_fmt::<MINIMAL>();
    let ghost star = Star(continuation_group());

    let mut groups = [0u16;VARINT_U16BE_LSF_MAX_GROUPS];
    let mut i: usize = 0;
    let mut rest: &[u8] = *ibuf;
    proof {
        assert(ibuf@.skip(0) =~= ibuf@);
    }
    loop
        invariant
            i <= VARINT_U16BE_LSF_MAX_GROUPS,
            2 * i <= ibuf@.len(),
            rest@ == ibuf@.skip(2 * i),
            forall|j: int|
                0 <= j < i ==> #[trigger] groups@[j] & GROUP_CONTINUATION != 0 && U16Be.spec_parse(
                    ibuf@.skip(2 * j),
                ) == Some((2int, groups@[j])),
        decreases VARINT_U16BE_LSF_MAX_GROUPS - i,
    {
        if i == VARINT_U16BE_LSF_MAX_GROUPS {
            proof {
                // Five continuation groups: whatever follows, the refinement rejects the
                // sequence of continuation groups for being too long.
                reveal(<Star<_> as SpecParser>::spec_parse);
                lemma_star_scan(ibuf@, i as int, groups@);
            }
            return Err(ParseError::overflow());
        }
        let g = match U16Be.parse(&rest) {
            Ok((_, g)) => g,
            Err(e) => {
                proof {
                    lemma_inner_parse_from_scan::<MINIMAL>(ibuf@, i as int, groups@);
                }
                return Err(e);
            },
        };
        proof {
            U16Be.lemma_parse_safe(rest@);
        }
        groups[i] = g;
        if g & GROUP_CONTINUATION == 0 {
            let count = i + 1;
            proof {
                lemma_inner_parse_from_scan::<MINIMAL>(ibuf@, i as int, groups@);
                let gs = groups@.take(count as int);
                assert(gs.drop_last() =~= groups@.take(i as int));
                assert(gs.last() == g);
            }
            if i == VARINT_U16BE_LSF_MAX_GROUPS - 1 && g >= FIFTH_GROUP_LIMIT {
                return Err(ParseError::overflow());
            }
            if MINIMAL && i > 0 && g == 0 {
                return Err(ParseError::non_canonical());
            }
            return Ok((GROUP_BYTES * count, (groups, count)));
        }
        rest = rest.skip(GROUP_BYTES);
        proof {
            assert(ibuf@.skip(2 * i).skip(2) =~= ibuf@.skip(2 * (i + 1)));
        }
        i += 1;
    }
}

/// Decodes the first `count` groups (least-significant first) into a `u64`.
#[verifier::loop_isolation(false)]
fn u64_from_groups_lsf(groups: &[u16; VARINT_U16BE_LSF_MAX_GROUPS], count: usize) -> (result: u64)
    requires
        0 < count <= VARINT_U16BE_LSF_MAX_GROUPS,
        nat_from_groups_lsf(groups@.take(count as int)) < 0x1_0000_0000_0000_0000,
    ensures
        result as nat == nat_from_groups_lsf(groups@.take(count as int)),
{
    broadcast use lemma_group_payload_mask;

    let ghost gs = groups@.take(count as int);
    let mut j = count - 1;
    let mut acc: u64 = (groups[j] & GROUP_PAYLOAD_MASK) as u64;
    proof {
        lemma_from_groups_lsf_skip(gs, j as int);
        lemma_from_groups_lsf_empty(gs.skip(count as int));
    }
    while j > 0
        invariant
            0 <= j < count,
            acc as nat == nat_from_groups_lsf(gs.skip(j as int)),
        decreases j,
    {
        j -= 1;
        proof {
            let g = groups@[j as int];
            assert(gs[j as int] == g);
            lemma_from_groups_lsf_skip(gs, j as int);
            lemma_from_groups_lsf_skip_le(gs, j as int);
            lemma_u64_shl15_or_is_group(acc, g);
            lemma_small_mod(
                acc as nat * 32768 + (g % 32768) as nat,
                0x1_0000_0000_0000_0000nat,
            );
        }
        acc = (acc << 15usize) | ((groups[j] & GROUP_PAYLOAD_MASK) as u64);
    }
    proof {
        assert(gs.skip(0) =~= gs);
    }
    acc
}

/// Number of groups in the canonical encoding of `v`.
pub fn u64_to_groups_lsf_len(v: u64) -> (len: usize)
    ensures
        len == nat_to_groups_lsf(v as nat).len(),
        len <= VARINT_U16BE_LSF_MAX_GROUPS,
{
    proof {
        lemma_to_groups_lsf_u64_bound(v);
    }
    let mut cur = v;
    let mut len: usize = 1;
    while cur >= 0x8000
        invariant
            len + nat_to_groups_lsf(cur as nat).len() == nat_to_groups_lsf(v as nat).len() + 1,
            nat_to_groups_lsf(v as nat).len() <= VARINT_U16BE_LSF_MAX_GROUPS,
        decreases cur,
    {
        proof {
            lemma_u64_shr15_is_div(cur);
            lemma_to_groups_lsf_props(cur as nat);
            lemma_to_groups_lsf_props(cur as nat / 32768);
        }
        cur >>= 15usize;
        len += 1;
    }
    proof {
        lemma_to_groups_lsf_props(cur as nat);
    }
    len
}

/// See the [module documentation](self) for the wire format. `MINIMAL` (the default) rejects
/// non-canonical encodings, making the format non-malleable.
#[derive(Clone, Copy)]
pub struct VarintU16BeLsf<const MINIMAL: bool = true>;

mod derived_specs {
    use super::*;

    impl<const MINIMAL: bool> SpecParser for VarintU16BeLsf<MINIMAL> {
        type PVal = u64;

        open(crate) spec fn spec_parse(&self, ibuf: Seq<u8>) -> Option<(int, Self::PVal)> {
            varint_u16be_lsf_fmt::<MINIMAL>().spec_parse(ibuf)
        }
    }

    impl<const MINIMAL: bool> Consistency for VarintU16BeLsf<MINIMAL> {
        type Val = u64;

        open(crate) spec fn consistent(&self, v: Self::Val) -> bool {
            varint_u16be_lsf_fmt::<MINIMAL>().consistent(v)
        }
    }

    impl<const MINIMAL: bool> SpecSerializerDps for VarintU16BeLsf<MINIMAL> {
        type SValue = u64;

        open(crate) spec fn spec_serialize_dps(&self, v: Self::SValue, obuf: Seq<u8>) -> Seq<u8> {
            varint_u16be_lsf_fmt::<MINIMAL>().spec_serialize_dps(v, obuf)
        }
    }

    impl<const MINIMAL: bool> SpecSerializer for VarintU16BeLsf<MINIMAL> {
        type SVal = u64;

        open(crate) spec fn spec_serialize(&self, v: Self::SVal) -> Seq<u8> {
            varint_u16be_lsf_fmt::<MINIMAL>().spec_serialize(v)
        }
    }

    impl<const MINIMAL: bool> SpecByteLen for VarintU16BeLsf<MINIMAL> {
        type T = u64;

        open(crate) spec fn byte_len(&self, v: Self::T) -> nat {
            varint_u16be_lsf_fmt::<MINIMAL>().byte_len(v)
        }
    }

}

mod derived_proofs {
    use super::*;

    impl<const MINIMAL: bool> SafeParser for VarintU16BeLsf<MINIMAL> {
        proof fn lemma_parse_safe(&self, ibuf: Seq<u8>) {
            varint_u16be_lsf_fmt::<MINIMAL>().lemma_parse_safe(ibuf);
        }
    }

    impl<const MINIMAL: bool> Productive for VarintU16BeLsf<MINIMAL> {
        proof fn lemma_productive(&self, s: Seq<u8>) {
            varint_u16be_lsf_fmt::<MINIMAL>().lemma_productive(s);
        }
    }

    impl<const MINIMAL: bool> SoundParser for VarintU16BeLsf<MINIMAL> {
        proof fn lemma_parse_sound_value(&self, ibuf: Seq<u8>) {
            let fmt = varint_u16be_lsf_fmt::<MINIMAL>();
            assert forall|wire: (Seq<u16>, u16)| #[trigger]
                fmt.inner.consistent(wire) implies fmt.consistent((fmt.mapper.0)(wire)) by {
                lemma_varint_u16be_lsf_fmt_consistent::<MINIMAL>((fmt.mapper.0)(wire));
            }
            fmt.lemma_parse_sound_value(ibuf);
        }
    }

    impl StrictParser for VarintU16BeLsf<true> {
        proof fn lemma_parse_strict_consumption(&self, ibuf: Seq<u8>) {
            lemma_varint_u16be_lsf_fmt_sound_nonmal_inv();
            varint_u16be_lsf_fmt::<true>().lemma_parse_strict_consumption(ibuf);
        }
    }

    impl<const MINIMAL: bool> NonTailFmt for VarintU16BeLsf<MINIMAL> {
        proof fn lemma_serialize_dps_prepend(&self, v: Self::SValue, obuf: Seq<u8>) {
            varint_u16be_lsf_fmt::<MINIMAL>().lemma_serialize_dps_prepend(v, obuf);
        }

        proof fn lemma_serialize_dps_len(&self, v: Self::SValue, obuf: Seq<u8>) {
            varint_u16be_lsf_fmt::<MINIMAL>().lemma_serialize_dps_len(v, obuf);
        }
    }

    impl<const MINIMAL: bool> GoodSerializer for VarintU16BeLsf<MINIMAL> {
        proof fn lemma_serialize_len(&self, v: Self::SVal) {
            varint_u16be_lsf_fmt::<MINIMAL>().lemma_serialize_len(v);
        }
    }

    impl<const MINIMAL: bool> SPRoundTripDps for VarintU16BeLsf<MINIMAL> {
        proof fn theorem_serialize_dps_parse_roundtrip(&self, v: Self::T, obuf: Seq<u8>) {
            lemma_varint_u16be_lsf_fmt_unambiguous::<MINIMAL>();
            varint_u16be_lsf_fmt::<MINIMAL>().theorem_serialize_dps_parse_roundtrip(v, obuf);
        }
    }

    impl<const MINIMAL: bool> NoLookAhead for VarintU16BeLsf<MINIMAL> {
        proof fn lemma_no_lookahead(&self, i1: Seq<u8>, i2: Seq<u8>) {
            broadcast use disjointness_lemmas;

            varint_u16be_lsf_fmt::<MINIMAL>().lemma_no_lookahead(i1, i2);
        }
    }

    impl NonMalleable for VarintU16BeLsf<true> {
        proof fn lemma_parse_non_malleable(&self, buf1: Seq<u8>, buf2: Seq<u8>) {
            lemma_varint_u16be_lsf_fmt_sound_nonmal_inv();
            varint_u16be_lsf_fmt::<true>().lemma_parse_non_malleable(buf1, buf2);
        }
    }

    impl<const MINIMAL: bool> EquivSerializersGeneral for VarintU16BeLsf<MINIMAL> {
        proof fn lemma_serialize_equiv(&self, v: Self::SVal, obuf: Seq<u8>) {
            varint_u16be_lsf_fmt::<MINIMAL>().lemma_serialize_equiv(v, obuf);
        }
    }

    impl<const MINIMAL: bool> EquivSerializers for VarintU16BeLsf<MINIMAL> {
        proof fn lemma_serialize_equiv_on_empty(&self, v: Self::SVal) {
            varint_u16be_lsf_fmt::<MINIMAL>().lemma_serialize_equiv_on_empty(v);
        }
    }

}

impl<const MINIMAL: bool> Parser<&[u8]> for VarintU16BeLsf<MINIMAL> {
    type PT = u64;

    fn min_byte_len(&self) -> usize {
        // A single terminal group is a complete encoding.
        GROUP_BYTES
    }

    fn parse(&self, ibuf: &&[u8]) -> PResult<Self::PT> {
        let (n, (groups, count)) = scan_groups::<MINIMAL>(ibuf)?;
        proof {
            let gs = groups@.take(count as int);
            let (_, (cont_groups, term_group)) = varint_u16be_lsf_fmt::<MINIMAL>().inner.spec_parse(
                ibuf@,
            )->0;
            assert(cont_groups.push(term_group) =~= gs);
            assert(gs.last() & GROUP_CONTINUATION == 0);
            lemma_group_bits();
            lemma_from_groups_lsf_upper_bound(gs, 4);
            lemma_pow32768_4();
        }
        let value = u64_from_groups_lsf(&groups, count);
        Ok((n, value))
    }
}

impl<Output: OutputBuf, const MINIMAL: bool> Serializer<Output, u64> for VarintU16BeLsf<MINIMAL> {
    #[verifier::loop_isolation(false)]
    fn serialize_into(&self, v: &u64, obuf: &mut Output) {
        broadcast use crate::core::exec::output::outbuf_lemmas;
        broadcast use lemma_group_payload_mask;

        let ghost groups = nat_to_groups_lsf(*v as nat);
        let ghost cont_groups = groups.drop_last().map_values(|g: u16| g | GROUP_CONTINUATION);
        let ghost star = Star(continuation_group());
        proof {
            lemma_to_groups_lsf_props(*v as nat);
            lemma_varint_u16be_lsf_fmt_byte_len::<MINIMAL>(*v);
            old(obuf).lemma_same_destination_reflexive();
            assert(cont_groups.skip(0) =~= cont_groups);
            assert(groups.skip(0) =~= groups);
        }

        let mut cur = *v;
        let ghost mut i: int = 0;
        while cur >= 0x8000
            invariant
                0 <= i < groups.len(),
                groups.skip(i) == nat_to_groups_lsf(cur as nat),
                cont_groups.len() == groups.len() - 1,
                obuf@ + star.spec_serialize(cont_groups.skip(i)) == old(obuf)@
                    + star.spec_serialize(cont_groups),
                forall|n: nat| old(obuf).fits((GROUP_BYTES * i + n) as nat) <==> #[trigger] obuf.fits(n),
                old(obuf).same_destination(obuf),
                old(obuf).fits((GROUP_BYTES * groups.len()) as nat),
            decreases cur,
        {
            proof {
                assert(cur & 0x7fffu64 < 0x8000u64) by (bit_vector);
            }
            let g = ((cur & 0x7fff) as u16) | GROUP_CONTINUATION;
            proof {
                lemma_u64_low15_is_mod(cur);
                lemma_u64_shr15_is_div(cur);
                lemma_to_groups_lsf_props(cur as nat);
                let suffix = groups.skip(i);
                assert(suffix[0] == groups[i]);
                assert(groups[i] == (cur as nat % 32768) as u16);
                assert(suffix.len() > 1);
                assert(groups.skip(i + 1) =~= suffix.drop_first());
                assert(suffix.drop_first() =~= nat_to_groups_lsf(cur as nat / 32768));
                assert(cont_groups[i] == g);
                lemma_star_groups_serialize_suffix_step(cont_groups, i);
                assert(cont_groups.skip(i) =~= cont_groups.subrange(
                    i,
                    cont_groups.len() as int,
                ));
            }
            U16Be.serialize_into(&g, obuf);
            proof {
                assert(cont_groups.subrange(i + 1, cont_groups.len() as int)
                    =~= cont_groups.skip(i + 1));
            }
            cur = cur >> 15usize;
            proof {
                i = i + 1;
            }
        }

        let g = cur as u16;
        proof {
            lemma_to_groups_lsf_props(cur as nat);
            let suffix = groups.skip(i);
            assert(suffix.len() == 1);
            assert(i == groups.len() - 1);
            assert(groups.last() == suffix[0]);
            assert(cont_groups.skip(i) =~= Seq::<u16>::empty());
            reveal(<Star<_> as SpecSerializer>::spec_serialize);
            assert(star.spec_serialize(Seq::<u16>::empty()) == Seq::<u8>::empty());
            assert(obuf@ + Seq::<u8>::empty() =~= obuf@);
        }
        U16Be.serialize_into(&g, obuf);
    }
}

impl<const MINIMAL: bool> ByteLen<u64> for VarintU16BeLsf<MINIMAL> {
    fn length(&self, v: &u64) -> (len: usize) {
        let groups = u64_to_groups_lsf_len(*v);
        proof {
            lemma_varint_u16be_lsf_fmt_byte_len::<MINIMAL>(*v);
        }
        GROUP_BYTES * groups
    }
}

impl<const MINIMAL: bool> Prepare<u64> for VarintU16BeLsf<MINIMAL> {
    fn prepare(&self, v: &u64) -> (checked: Result<usize, PreSerializeError>) {
        // Every `u64` fits in at most five groups, so preparation never fails.
        let groups = u64_to_groups_lsf_len(*v);
        proof {
            lemma_varint_u16be_lsf_fmt_byte_len::<MINIMAL>(*v);
            lemma_varint_u16be_lsf_fmt_consistent::<MINIMAL>(*v);
        }
        Ok(GROUP_BYTES * groups)
    }
}

} // verus!
#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::core::exec::{ByteLen, ParseErrorKind, Parser, Prepare, SerializerExt};
    use alloc::vec;

    /// Test vectors from the format definition, plus the `u64` extremes.
    const VECTORS: &[(u64, &[u8])] = &[
        (0, &[0x00, 0x00]),
        (1, &[0x00, 0x01]),
        (32766, &[0x7f, 0xfe]),
        (32767, &[0x7f, 0xff]),
        (32768, &[0x80, 0x00, 0x00, 0x01]),
        (40000, &[0x9c, 0x40, 0x00, 0x01]),
        (65535, &[0xff, 0xff, 0x00, 0x01]),
        (98304, &[0x80, 0x00, 0x00, 0x03]),
        (2147483647, &[0xff, 0xff, 0xff, 0xff, 0x00, 0x01]),
        (
            (1u64 << 60) - 1,
            &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f, 0xff],
        ),
        (
            1u64 << 60,
            &[0x80, 0x00, 0x80, 0x00, 0x80, 0x00, 0x80, 0x00, 0x00, 0x01],
        ),
        (
            u64::MAX,
            &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x0f],
        ),
    ];

    #[test]
    fn varint_u16be_lsf_roundtrip_vectors() {
        let fmt = VarintU16BeLsf::<true>;
        for &(value, expected) in VECTORS {
            assert_eq!(fmt.prepare(&value), Ok(expected.len()), "prepare {value}");
            assert_eq!(fmt.length(&value), expected.len(), "length {value}");

            let mut out = vec![0; expected.len()];
            fmt.serialize(&value, &mut out);
            assert_eq!(out, expected, "serialize {value}");

            let parsed = fmt.parse(&expected);
            assert_eq!(parsed, Ok((expected.len(), value)), "parse {value}");

            // Trailing bytes are not consumed.
            let mut with_tail = expected.to_vec();
            with_tail.extend_from_slice(&[0xaa, 0xbb]);
            let parsed = fmt.parse(&&with_tail[..]);
            assert_eq!(parsed, Ok((expected.len(), value)), "parse with tail {value}");
        }
    }

    #[test]
    fn varint_u16be_lsf_matches_u16_be_for_small_values() {
        let fmt = VarintU16BeLsf::<true>;
        for value in [0u16, 1, 0x00ff, 0x0100, 0x1234, 0x7fff] {
            let input = value.to_be_bytes();
            assert_eq!(fmt.parse(&&input[..]), Ok((2, value as u64)));
        }
    }

    #[test]
    fn varint_u16be_lsf_rejects_non_canonical() {
        let zero_tail = [0x80, 0x00, 0x00, 0x00];
        let err = VarintU16BeLsf::<true>.parse(&&zero_tail[..]).unwrap_err();
        assert_eq!(err.kind, ParseErrorKind::NonCanonical);
        assert_eq!(VarintU16BeLsf::<false>.parse(&&zero_tail[..]), Ok((4, 0)));

        let padded_one = [0x80, 0x01, 0x80, 0x00, 0x00, 0x00];
        let err = VarintU16BeLsf::<true>.parse(&&padded_one[..]).unwrap_err();
        assert_eq!(err.kind, ParseErrorKind::NonCanonical);
        assert_eq!(VarintU16BeLsf::<false>.parse(&&padded_one[..]), Ok((6, 1)));
    }

    #[test]
    fn varint_u16be_lsf_rejects_fifth_group_overflow() {
        // Fifth group sets bit 4, which lies beyond the 64th bit of the value.
        let forbidden_bit = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x10];
        let err = VarintU16BeLsf::<true>.parse(&&forbidden_bit[..]).unwrap_err();
        assert_eq!(err.kind, ParseErrorKind::Overflow);

        // Fifth group sets the continuation bit, announcing a sixth group.
        let sixth_group = [
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x80, 0x01, 0x00, 0x00,
        ];
        let err = VarintU16BeLsf::<true>.parse(&&sixth_group[..]).unwrap_err();
        assert_eq!(err.kind, ParseErrorKind::Overflow);

        // The overflow is reported without reading past the fifth group.
        let err = VarintU16BeLsf::<true>
            .parse(&&sixth_group[..10])
            .unwrap_err();
        assert_eq!(err.kind, ParseErrorKind::Overflow);

        let err = VarintU16BeLsf::<false>.parse(&&forbidden_bit[..]).unwrap_err();
        assert_eq!(err.kind, ParseErrorKind::Overflow);
    }

    #[test]
    fn varint_u16be_lsf_rejects_truncated_input() {
        for input in [&[][..], &[0x00], &[0x80, 0x00], &[0x80, 0x00, 0x00]] {
            let err = VarintU16BeLsf::<true>.parse(&input).unwrap_err();
            assert_eq!(err.kind, ParseErrorKind::UnexpectedEof, "input {input:02x?}");
        }
    }

    #[test]
    fn varint_u16be_lsf_group_counts() {
        for (value, groups) in [
            (0u64, 1usize),
            (0x7fff, 1),
            (0x8000, 2),
            ((1 << 30) - 1, 2),
            (1 << 30, 3),
            ((1 << 45) - 1, 3),
            (1 << 45, 4),
            ((1 << 60) - 1, 4),
            (1 << 60, 5),
            (u64::MAX, 5),
        ] {
            assert_eq!(u64_to_groups_lsf_len(value), groups, "value {value:#x}");
        }
    }
}
