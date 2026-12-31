//! ASN.1 OBJECT IDENTIFIER contents.
//!
//! The first two arcs are represented on the wire by the single subidentifier
//! `40 * first + second`.  Importantly, that subidentifier is itself encoded using
//! the same minimal base-128 form as every later arc; it is not restricted to one
//! octet. Vest accepts up to nine base-128 octets per subidentifier (at most `2^63 - 1`),
//! including the combined first two arcs.
use crate::combinators::{
    mapped::spec::{LosslessMapper, LossyMapper, SpecMapper}, Mapped, Pair, RepeatTillEnd, Star,
};
use crate::core::exec::input::InputBuf;
use crate::core::exec::output::OutputBuf;
use crate::core::exec::{
    parser::{PResult, Parser},
    serializer::{ByteLen, PreSerializeError, Prepare, Serializer},
    ParseError,
};
use crate::core::{proof::*, spec::*};
use crate::primitives::base128::{Base128Fmt, UInt};
#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use vstd::prelude::*;

use super::{ObjectIdentifierFmt, ObjectIdentifierRefFmt};

verus! {

pub type ObjectIdentifierInnerFmt = Pair<Base128Fmt<true>, RepeatTillEnd<Base128Fmt<true>>>;

#[verifier::allow_in_spec]
pub fn object_identifier_inner() -> (inner: ObjectIdentifierInnerFmt)
    returns
        Pair(Base128Fmt::<true>, RepeatTillEnd(Base128Fmt::<true>)),
{
    Pair(Base128Fmt::<true>, RepeatTillEnd(Base128Fmt::<true>))
}

/// Exact semantic representation of an OBJECT IDENTIFIER.
#[verifier::ext_equal]
pub struct ObjectIdentifierSpec {
    pub first: UInt,
    pub second: UInt,
    pub rest: Seq<UInt>,
}

impl ObjectIdentifierSpec {
    /// Structural restrictions imposed by X.690 §8.19, plus the finite `UInt` backend bound
    /// on the combined first subidentifier.
    pub open spec fn wf(&self) -> bool {
        &&& self.first <= 2
        &&& (self.first < 2 ==> self.second < 40)
        &&& (self.first == 2 ==> self.second <= UInt::MAX - 80)
    }
}

pub open spec fn oid_first_subidentifier(v: ObjectIdentifierSpec) -> UInt {
    if !v.wf() {
        0
    } else if v.first < 2 {
        (v.first * 40 + v.second) as UInt
    } else {
        (80 + v.second) as UInt
    }
}

pub open spec fn oid_to_subidentifiers(v: ObjectIdentifierSpec) -> (UInt, Seq<UInt>) {
    (oid_first_subidentifier(v), v.rest)
}

pub open spec fn oid_from_subidentifiers(
    first_subidentifier: UInt,
    rest: Seq<UInt>,
) -> ObjectIdentifierSpec {
    if first_subidentifier < 40 {
        ObjectIdentifierSpec { first: 0, second: first_subidentifier, rest }
    } else if first_subidentifier < 80 {
        ObjectIdentifierSpec { first: 1, second: (first_subidentifier - 40u64) as UInt, rest }
    } else {
        ObjectIdentifierSpec { first: 2, second: (first_subidentifier - 80u64) as UInt, rest }
    }
}

pub proof fn lemma_oid_from_subidentifiers_wf(first: UInt, rest: Seq<UInt>)
    ensures
        oid_from_subidentifiers(first, rest).wf(),
{
}

pub proof fn lemma_oid_subidentifier_roundtrip(first: UInt, rest: Seq<UInt>)
    ensures
        oid_to_subidentifiers(oid_from_subidentifiers(first, rest)) == (first, rest),
{
    lemma_oid_from_subidentifiers_wf(first, rest);
}

pub proof fn lemma_oid_arcs_roundtrip(v: ObjectIdentifierSpec)
    requires
        v.wf(),
    ensures
        oid_from_subidentifiers(oid_first_subidentifier(v), v.rest) == v,
{
}

#[doc(hidden)]
pub struct ObjectIdentifierMapper;

impl SpecMapper for ObjectIdentifierMapper {
    type In = (UInt, Seq<UInt>);
    type Out = ObjectIdentifierSpec;

    open spec fn spec_map(&self, wire: Self::In) -> Self::Out {
        oid_from_subidentifiers(wire.0, wire.1)
    }

    open spec fn spec_map_rev(&self, value: Self::Out) -> Self::In {
        oid_to_subidentifiers(value)
    }

    open spec fn wf_out(&self, value: Self::Out) -> bool {
        value.wf()
    }
}

impl LossyMapper for ObjectIdentifierMapper {
    proof fn lemma_sound_mapper(&self, value: Self::Out) {
        lemma_oid_arcs_roundtrip(value);
    }

    proof fn lemma_mapper_wf_out_in(&self, value: Self::Out) {
    }
}

impl LosslessMapper for ObjectIdentifierMapper {
    proof fn lemma_lossless_mapper(&self, wire: Self::In) {
        lemma_oid_subidentifier_roundtrip(wire.0, wire.1);
    }

    proof fn lemma_mapper_wf_in_out(&self, wire: Self::In) {
        lemma_oid_from_subidentifiers_wf(wire.0, wire.1);
    }
}

#[doc(hidden)]
pub open spec fn object_identifier_fmt() -> Mapped<ObjectIdentifierInnerFmt, ObjectIdentifierMapper> {
    Mapped { inner: object_identifier_inner(), mapper: ObjectIdentifierMapper }
}

proof fn lemma_oid_parser_invariants()
    ensures
        object_identifier_fmt().sound_inv(),
        object_identifier_fmt().strict_inv(),
{
    let fmt = object_identifier_fmt();
    assert forall|wire: (UInt, Seq<UInt>)| #[trigger]
        fmt.inner.consistent(wire) implies {
            &&& fmt.consistent(fmt.mapper.spec_map(wire))
            &&& fmt.mapper.spec_map_rev(fmt.mapper.spec_map(wire)) == wire
        } by {
        fmt.mapper.lemma_lossless_mapper(wire);
        fmt.mapper.lemma_mapper_wf_in_out(wire);
    }
}

mod derived_specs {
    use super::*;

    impl SpecParser for ObjectIdentifierFmt {
        type PVal = ObjectIdentifierSpec;

        open spec fn spec_parse(&self, ibuf: Seq<u8>) -> Option<(int, Self::PVal)> {
            object_identifier_fmt().spec_parse(ibuf)
        }
    }

    impl Consistency for ObjectIdentifierFmt {
        type Val = ObjectIdentifierSpec;

        open spec fn consistent(&self, v: Self::Val) -> bool {
            object_identifier_fmt().consistent(v)
        }
    }

    impl SpecSerializerDps for ObjectIdentifierFmt {
        type SValue = ObjectIdentifierSpec;

        open spec fn spec_serialize_dps(&self, v: Self::SValue, obuf: Seq<u8>) -> Seq<u8> {
            object_identifier_fmt().spec_serialize_dps(v, obuf)
        }
    }

    impl SpecSerializer for ObjectIdentifierFmt {
        type SVal = ObjectIdentifierSpec;

        open spec fn spec_serialize(&self, v: Self::SVal) -> Seq<u8> {
            object_identifier_fmt().spec_serialize(v)
        }
    }

    impl SpecByteLen for ObjectIdentifierFmt {
        type T = ObjectIdentifierSpec;

        open spec fn byte_len(&self, v: Self::T) -> nat {
            object_identifier_fmt().byte_len(v)
        }
    }

}

mod derived_proofs {
    use super::*;

    impl SafeParser for ObjectIdentifierFmt {
        proof fn lemma_parse_safe(&self, ibuf: Seq<u8>) {
            object_identifier_fmt().lemma_parse_safe(ibuf);
        }
    }

    impl Productive for ObjectIdentifierFmt {
        proof fn lemma_productive(&self, ibuf: Seq<u8>) {
            object_identifier_fmt().lemma_productive(ibuf);
        }
    }

    impl SoundParser for ObjectIdentifierFmt {
        proof fn lemma_parse_sound_value(&self, ibuf: Seq<u8>) {
            lemma_oid_parser_invariants();
            object_identifier_fmt().lemma_parse_sound_value(ibuf);
        }
    }

    impl StrictParser for ObjectIdentifierFmt {
        proof fn lemma_parse_strict_consumption(&self, ibuf: Seq<u8>) {
            lemma_oid_parser_invariants();
            object_identifier_fmt().lemma_parse_strict_consumption(ibuf);
        }
    }

    impl GoodSerializer for ObjectIdentifierFmt {
        proof fn lemma_serialize_len(&self, v: Self::SVal) {
            object_identifier_fmt().lemma_serialize_len(v);
        }
    }

    impl SPRoundTripDps for ObjectIdentifierFmt {
        proof fn theorem_serialize_dps_parse_roundtrip(&self, v: Self::T, obuf: Seq<u8>) {
            object_identifier_fmt().theorem_serialize_dps_parse_roundtrip(v, obuf);
        }
    }

    impl NonMalleable for ObjectIdentifierFmt {
        proof fn lemma_parse_non_malleable(&self, buf1: Seq<u8>, buf2: Seq<u8>) {
            object_identifier_fmt().lemma_parse_non_malleable(buf1, buf2);
        }
    }

    impl EquivSerializers for ObjectIdentifierFmt {
        proof fn lemma_serialize_equiv_on_empty(&self, v: Self::SVal) {
            object_identifier_fmt().lemma_serialize_equiv_on_empty(v);
        }
    }

}

/// Executable OBJECT IDENTIFIER value.
///
/// Keeping the first two arcs separate avoids a second allocation when parsing: the
/// remaining subidentifiers are already produced as one `Vec` by `RepeatTillEnd`.
#[cfg(feature = "alloc")]
pub struct ObjectIdentifier {
    first: UInt,
    second: UInt,
    rest: Vec<UInt>,
}

#[cfg(feature = "alloc")]
impl DeepView for ObjectIdentifier {
    type V = ObjectIdentifierSpec;

    closed spec fn deep_view(&self) -> Self::V {
        ObjectIdentifierSpec { first: self.first, second: self.second, rest: self.rest.deep_view() }
    }
}

#[cfg(feature = "alloc")]
impl ObjectIdentifier {
    pub fn new(first: UInt, second: UInt, rest: Vec<UInt>) -> Self {
        Self { first, second, rest }
    }

    pub fn first(&self) -> (first: UInt)
        ensures
            first == self.deep_view().first,
    {
        self.first
    }

    pub fn second(&self) -> (second: UInt)
        ensures
            second == self.deep_view().second,
    {
        self.second
    }

    pub fn rest(&self) -> &[UInt] {
        self.rest.as_slice()
    }

    pub(crate) fn rest_vec(&self) -> (rest: &Vec<UInt>)
        ensures
            rest.deep_view() == self.deep_view().rest,
    {
        &self.rest
    }

    pub(crate) fn combined_first_subidentifier(&self) -> (combined: UInt)
        ensures
            combined == oid_first_subidentifier(self.deep_view()),
    {
        oid_first_subidentifier_exec(self.first, self.second)
    }
}

pub(crate) fn oid_first_subidentifier_exec(first: UInt, second: UInt) -> (combined: UInt)
    ensures
        combined == oid_first_subidentifier(
            ObjectIdentifierSpec { first, second, rest: Seq::empty() },
        ),
{
    if first > 2 || (first < 2 && second >= 40) || (first == 2 && second > UInt::MAX - 80) {
        0
    } else if first < 2 {
        first * 40 + second
    } else {
        80 + second
    }
}

#[cfg(feature = "alloc")]
impl Parser<&[u8]> for ObjectIdentifierFmt {
    type PT = ObjectIdentifier;

    fn parse(&self, ibuf: &&[u8]) -> PResult<Self::PT> {
        let (n, (first_subidentifier, rest)) = object_identifier_inner().parse(ibuf)?;
        let (first, second) = if first_subidentifier < 40 {
            (0, first_subidentifier)
        } else if first_subidentifier < 80 {
            (1, first_subidentifier - 40)
        } else {
            (2, first_subidentifier - 80)
        };
        proof {
            lemma_oid_from_subidentifiers_wf(first_subidentifier, rest.deep_view());
        }
        Ok((n, ObjectIdentifier { first, second, rest }))
    }
}

#[cfg(feature = "alloc")]
impl<Output: OutputBuf> Serializer<Output, ObjectIdentifier> for ObjectIdentifierFmt {
    fn serialize_into(&self, v: &ObjectIdentifier, obuf: &mut Output) {
        let ghost vv = v.deep_view();
        let combined = oid_first_subidentifier_exec(v.first, v.second);
        let rest = v.rest.as_slice();
        let pair = (combined, rest);
        object_identifier_inner().serialize_into(&pair, obuf);
    }
}

#[cfg(feature = "alloc")]
impl Prepare<ObjectIdentifier> for ObjectIdentifierFmt {
    fn prepare(&self, v: &ObjectIdentifier) -> Result<usize, PreSerializeError> {
        if v.first > 2 {
            return Err(PreSerializeError::custom("OBJECT IDENTIFIER first arc exceeds 2"));
        }
        if v.first < 2 && v.second >= 40 {
            return Err(
                PreSerializeError::custom(
                    "OBJECT IDENTIFIER second arc exceeds 39 for first arc 0 or 1",
                ),
            );
        }
        if v.first == 2 && v.second > UInt::MAX - 80 {
            return Err(PreSerializeError::length_too_large());
        }
        let combined = oid_first_subidentifier_exec(v.first, v.second);
        let rest = v.rest.as_slice();
        let pair = (combined, rest);
        let len = object_identifier_inner().prepare(&pair)?;
        Ok(len)
    }
}

#[cfg(feature = "alloc")]
impl ByteLen<ObjectIdentifier> for ObjectIdentifierFmt {
    fn length(&self, v: &ObjectIdentifier) -> usize {
        let combined = oid_first_subidentifier_exec(v.first, v.second);
        let rest = v.rest.as_slice();
        let pair = (combined, rest);
        object_identifier_inner().length(&pair)
    }
}

mod ref_specs {
    use super::*;

    impl SpecParser for ObjectIdentifierRefFmt {
        type PVal = ObjectIdentifierSpec;

        open spec fn spec_parse(&self, ibuf: Seq<u8>) -> Option<(int, Self::PVal)> {
            ObjectIdentifierFmt.spec_parse(ibuf)
        }
    }

    impl Consistency for ObjectIdentifierRefFmt {
        type Val = ObjectIdentifierSpec;

        open spec fn consistent(&self, v: Self::Val) -> bool {
            ObjectIdentifierFmt.consistent(v)
        }
    }

    impl SpecSerializerDps for ObjectIdentifierRefFmt {
        type SValue = ObjectIdentifierSpec;

        open spec fn spec_serialize_dps(&self, v: Self::SValue, obuf: Seq<u8>) -> Seq<u8> {
            ObjectIdentifierFmt.spec_serialize_dps(v, obuf)
        }
    }

    impl SpecSerializer for ObjectIdentifierRefFmt {
        type SVal = ObjectIdentifierSpec;

        open spec fn spec_serialize(&self, v: Self::SVal) -> Seq<u8> {
            ObjectIdentifierFmt.spec_serialize(v)
        }
    }

    impl SpecByteLen for ObjectIdentifierRefFmt {
        type T = ObjectIdentifierSpec;

        open spec fn byte_len(&self, v: Self::T) -> nat {
            ObjectIdentifierFmt.byte_len(v)
        }
    }

}

mod ref_proofs {
    use super::*;

    impl SafeParser for ObjectIdentifierRefFmt {
        proof fn lemma_parse_safe(&self, ibuf: Seq<u8>) {
            ObjectIdentifierFmt.lemma_parse_safe(ibuf);
        }
    }

    impl Productive for ObjectIdentifierRefFmt {
        proof fn lemma_productive(&self, ibuf: Seq<u8>) {
            ObjectIdentifierFmt.lemma_productive(ibuf);
        }
    }

    impl SoundParser for ObjectIdentifierRefFmt {
        proof fn lemma_parse_sound_value(&self, ibuf: Seq<u8>) {
            ObjectIdentifierFmt.lemma_parse_sound_value(ibuf);
        }
    }

    impl StrictParser for ObjectIdentifierRefFmt {
        proof fn lemma_parse_strict_consumption(&self, ibuf: Seq<u8>) {
            ObjectIdentifierFmt.lemma_parse_strict_consumption(ibuf);
        }
    }

    impl GoodSerializer for ObjectIdentifierRefFmt {
        proof fn lemma_serialize_len(&self, v: Self::SVal) {
            ObjectIdentifierFmt.lemma_serialize_len(v);
        }
    }

    impl SPRoundTripDps for ObjectIdentifierRefFmt {
        proof fn theorem_serialize_dps_parse_roundtrip(&self, v: Self::T, obuf: Seq<u8>) {
            ObjectIdentifierFmt.theorem_serialize_dps_parse_roundtrip(v, obuf);
        }
    }

    impl NonMalleable for ObjectIdentifierRefFmt {
        proof fn lemma_parse_non_malleable(&self, buf1: Seq<u8>, buf2: Seq<u8>) {
            ObjectIdentifierFmt.lemma_parse_non_malleable(buf1, buf2);
        }
    }

    impl EquivSerializers for ObjectIdentifierRefFmt {
        proof fn lemma_serialize_equiv_on_empty(&self, v: Self::SVal) {
            ObjectIdentifierFmt.lemma_serialize_equiv_on_empty(v);
        }
    }

}

/// `contents` is exactly one OBJECT IDENTIFIER contents encoding.
pub open spec fn object_identifier_contents_wf(contents: Seq<u8>) -> bool {
    ObjectIdentifierFmt.spec_parse(contents) matches Some((n, _)) && n == contents.len()
}

/// A validated OBJECT IDENTIFIER borrowed from the input, without its tag or length.
///
/// Use this to compare OIDs without allocating. With `alloc`, use `ObjectIdentifier`
/// instead if you need the individual arcs or want to keep the OID after dropping the input.
///
/// ```
/// use vest_lib::asn1::der::OBJECT_IDENTIFIER_REF;
/// use vest_lib::core::exec::Parser;
///
/// let input: &[u8] = &[0x06, 0x03, 0x2a, 0x86, 0x48];
/// let (_, oid) = OBJECT_IDENTIFIER_REF.parse(&input).unwrap();
/// assert_eq!(oid.contents(), &[0x2a, 0x86, 0x48]); // 1.2.840
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObjectIdentifierRef<'a> {
    contents: &'a [u8],
}

impl<'a> DeepView for ObjectIdentifierRef<'a> {
    type V = ObjectIdentifierSpec;

    closed spec fn deep_view(&self) -> Self::V {
        (ObjectIdentifierFmt.spec_parse(self.contents@)->0).1
    }
}

impl<'a> ObjectIdentifierRef<'a> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        object_identifier_contents_wf(self.contents@)
    }

    /// Wraps OBJECT IDENTIFIER contents octets (without the tag and length), or returns
    /// `None` if they are not a valid encoding.
    pub fn from_contents(contents: &'a [u8]) -> (oid: Option<Self>)
        ensures
            oid is Some <==> object_identifier_contents_wf(contents@),
            oid matches Some(oid) ==> oid.deep_view() == (ObjectIdentifierFmt.spec_parse(
                contents@,
            )->0).1,
    {
        match validate_object_identifier_contents(contents) {
            Ok(()) => Some(ObjectIdentifierRef { contents }),
            Err(_) => None,
        }
    }

    /// The contents octets, which are the serialization of this value.
    pub fn contents(&self) -> (contents: &'a [u8])
        ensures
            contents@ == ObjectIdentifierFmt.spec_serialize(self.deep_view()),
            contents@.len() == ObjectIdentifierFmt.byte_len(self.deep_view()),
            ObjectIdentifierFmt.consistent(self.deep_view()),
            object_identifier_contents_wf(contents@),
    {
        proof {
            use_type_invariant(self);
            ObjectIdentifierFmt.theorem_parse_serialize_roundtrip(self.contents@);
            ObjectIdentifierFmt.lemma_parse_sound_value(self.contents@);
            ObjectIdentifierFmt.lemma_parse_strict_consumption(self.contents@);
            assert(self.contents@[0..self.contents@.len()] == self.contents@);
        }
        self.contents
    }
}

/// Validate the combined first subidentifier and all remaining arcs without storing them.
fn validate_object_identifier_contents(ibuf: &[u8]) -> (r: Result<(), ParseError>)
    ensures
        r is Ok <==> object_identifier_contents_wf(ibuf@),
        r is Err ==> ObjectIdentifierFmt.spec_parse(ibuf@) is None,
{
    let ghost star = Star(Base128Fmt::<true>);
    reveal(<Star<_> as SpecParser>::spec_parse);

    let (n, _) = Base128Fmt::<true>.parse(&ibuf)?;
    proof {
        Base128Fmt::<true>.lemma_parse_safe(ibuf@);
    }
    let mut rest = ibuf.skip(n);
    proof {
        star.lemma_parse_safe(rest@);
        assert(rest@[star.parse_rec(rest@).0..].len() == rest@.len() - star.parse_rec(rest@).0);
    }
    // Star stops at the first invalid arc. An OID must consume the entire contents.
    while !rest.is_empty()
        invariant
            (ObjectIdentifierFmt.spec_parse(ibuf@) is Some) <==> star.parse_rec(rest@).0
                == rest@.len(),
            ObjectIdentifierFmt.spec_parse(ibuf@) matches Some((m, _)) ==> m == ibuf@.len(),
        decreases rest@.len(),
    {
        let (n, _) = Base128Fmt::<true>.parse(&rest)?;
        proof {
            Base128Fmt::<true>.lemma_parse_safe(rest@);
            Base128Fmt::<true>.lemma_productive(rest@);
        }
        rest = rest.skip(n);
    }
    Ok(())
}

impl<'a> Parser<&'a [u8]> for ObjectIdentifierRefFmt {
    type PT = ObjectIdentifierRef<'a>;

    fn min_byte_len(&self) -> usize {
        // The combined first subidentifier takes at least one byte.
        1
    }

    fn parse(&self, ibuf: &&'a [u8]) -> PResult<Self::PT> {
        validate_object_identifier_contents(*ibuf)?;
        Ok((ibuf.len(), ObjectIdentifierRef { contents: *ibuf }))
    }
}

impl<'a, Output: OutputBuf> Serializer<Output, ObjectIdentifierRef<'a>> for ObjectIdentifierRefFmt {
    fn serialize_into(&self, v: &ObjectIdentifierRef<'a>, obuf: &mut Output) {
        obuf.write_bytes(v.contents());
    }
}

impl<'a> Prepare<ObjectIdentifierRef<'a>> for ObjectIdentifierRefFmt {
    fn prepare(&self, v: &ObjectIdentifierRef<'a>) -> Result<usize, PreSerializeError> {
        Ok(v.contents().len())
    }
}

impl<'a> ByteLen<ObjectIdentifierRef<'a>> for ObjectIdentifierRefFmt {
    fn length(&self, v: &ObjectIdentifierRef<'a>) -> usize {
        v.contents().len()
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;
    use crate::asn1::der::OBJECT_IDENTIFIER_REF;
    use crate::core::exec::{Parser, Prepare, SerializerExt};

    /// DER OBJECT IDENTIFIER TLVs and whether they are valid.
    const CASES: &[(&[u8], bool)] = &[
        // 1.2.840
        (&[0x06, 0x03, 0x2a, 0x86, 0x48], true),
        // 1.2.840.113549.1.1.11 (sha256WithRSAEncryption)
        (
            &[
                0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b,
            ],
            true,
        ),
        // 0.0
        (&[0x06, 0x01, 0x00], true),
        // 2.999.3
        (&[0x06, 0x03, 0x88, 0x37, 0x03], true),
        // empty contents
        (&[0x06, 0x00], false),
        // non-minimal first subidentifier
        (&[0x06, 0x02, 0x80, 0x2a], false),
        // unterminated last arc
        (&[0x06, 0x02, 0x2a, 0x86], false),
        // non-minimal later arc
        (&[0x06, 0x03, 0x2a, 0x80, 0x01], false),
        // Largest supported subidentifier (2^63 - 1), then the first requiring ten octets.
        (
            &[
                0x06, 9, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
            ],
            true,
        ),
        (
            &[
                0x06, 11, 0x2a, 0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0,
            ],
            false,
        ),
    ];

    #[test]
    fn oid_ref_cases() {
        for &(input, valid) in CASES {
            let contents = &input[2..];
            let wrapped = ObjectIdentifierRef::from_contents(contents);
            assert_eq!(wrapped.is_some(), valid, "{input:02x?}");
            match OBJECT_IDENTIFIER_REF.parse(&input) {
                Ok((n, oid)) => {
                    assert!(valid, "{input:02x?}");
                    assert_eq!(n, input.len());
                    assert_eq!(oid.contents(), contents);
                    assert!(core::ptr::eq(oid.contents(), contents));
                    assert_eq!(Some(oid), wrapped);

                    let mut buf = [0u8; 16];
                    let out = &mut buf[..OBJECT_IDENTIFIER_REF.prepare(&oid).unwrap()];
                    OBJECT_IDENTIFIER_REF.serialize(&oid, out);
                    assert_eq!(out, input);
                }
                Err(_) => assert!(!valid, "{input:02x?}"),
            }
        }
    }

    #[test]
    fn borrowed_ber_oid_preserves_contents_not_framing() {
        use crate::asn1::ber;
        // Non-minimal BER length followed by a separate NULL.
        let input: &[u8] = &[0x06, 0x81, 3, 0x2a, 0x86, 0x48, 0x05, 0];
        assert!(OBJECT_IDENTIFIER_REF.parse(&input).is_err());
        let (n, oid) = ber::OBJECT_IDENTIFIER_REF.parse(&input).unwrap();
        assert_eq!(&input[n..], &[0x05, 0]);
        assert!(core::ptr::eq(oid.contents(), &input[3..n]));
        let mut out = [0; 5];
        assert_eq!(ber::OBJECT_IDENTIFIER_REF.prepare(&oid), Ok(out.len()));
        ber::OBJECT_IDENTIFIER_REF.serialize(&oid, &mut out);
        assert_eq!(out, [0x06, 3, 0x2a, 0x86, 0x48]);
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn borrowed_oids_in_der_set_of() {
        use crate::asn1::der::SET_OF;
        let fmt = SET_OF(OBJECT_IDENTIFIER_REF);
        // Length sorts before contents; equal-length OIDs compare by contents.
        let input = [0x31, 11, 6, 1, 42, 6, 2, 0, 1, 6, 2, 0, 2];
        let (n, mut values) = fmt.parse(&&input[..]).unwrap();
        assert_eq!(n, input.len());
        assert_eq!(fmt.prepare(&values), Ok(input.len()));
        let mut out = [0; 13];
        fmt.serialize(&values, &mut out);
        assert_eq!(out, input);
        values.swap(1, 2);
        assert!(fmt.prepare(&values).is_err());
        out.swap(8, 12);
        assert!(fmt.parse(&&out[..]).is_err());
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn oid_ref_agrees_with_oid() {
        use crate::asn1::der::OBJECT_IDENTIFIER;
        for &(input, _) in CASES {
            let owned = OBJECT_IDENTIFIER.parse(&input);
            let borrowed = OBJECT_IDENTIFIER_REF.parse(&input);
            assert_eq!(owned.is_ok(), borrowed.is_ok(), "{input:02x?}");
            if let (Ok((n, value)), Ok((m, oid))) = (owned, borrowed) {
                assert_eq!(n, m);
                let mut out = vec![0; OBJECT_IDENTIFIER.prepare(&value).unwrap()];
                OBJECT_IDENTIFIER.serialize(&value, &mut out);
                assert_eq!(&out[2..], oid.contents());
            }
        }
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn oid_roundtrips_multibyte_first_subidentifier() {
        use crate::asn1::der::OBJECT_IDENTIFIER;
        let input = [0x06, 0x03, 0x88, 0x37, 0x03]; // 2.999.3
        let (_, value) = OBJECT_IDENTIFIER.parse(&&input[..]).unwrap();
        assert_eq!(value.first(), 2);
        assert_eq!(value.second(), 999);
        assert_eq!(value.rest(), &[3]);

        let mut output = vec![0; OBJECT_IDENTIFIER.prepare(&value).unwrap()];
        OBJECT_IDENTIFIER.serialize(&value, &mut output);
        assert_eq!(output, input);
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn oid_rejects_nonminimal_subidentifier() {
        use crate::asn1::der::OBJECT_IDENTIFIER;
        let input = [0x06, 0x02, 0x80, 0x2a];
        assert!(OBJECT_IDENTIFIER.parse(&&input[..]).is_err());
    }
}
