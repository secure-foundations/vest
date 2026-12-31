#![cfg_attr(verus_only, verifier::allow(autoderive_clone_without_spec))]
// #![verifier::allow(autoderive_clone_without_spec)]

pub mod anonymous_nested;
pub mod bitcoin;
pub mod bits;
pub mod bits_little;
pub mod client_ergonomics;
mod client_ergonomics_checks;
pub mod codegen;
pub mod compiler_regressions;
pub mod elab;
pub mod enum_constraints;
pub mod enums;
pub mod inline_refinements;
pub mod josh;
pub mod length_expr;
pub mod matches;
pub mod names;
// Mutual-recursion code generation remains experimental; this fixture is not
// part of the default compiled and verified regression corpus yet.
// pub mod mutual_rec;
pub mod nested_access;
pub mod nested_bytes;
pub mod opt;
pub mod projected_argument_deref;
#[cfg(test)]
mod recursive_emission;
pub mod repeat;
pub mod stress_depth;
pub mod stress_dynamic_depth;
pub mod stress_width;
pub mod tls;
pub mod tlv;
pub mod varnum;

#[cfg(test)]
mod compiler_runtime_regressions {
    use super::compiler_regressions::{
        FieldNames, FieldNamesFmt, LastByte, LastByteFmt, MacroValueFmt, OutOfOrder, OutOfOrderFmt,
    };
    use vest_lib::prelude::*;

    #[test]
    fn field_names_macros_and_open_enum_boundaries() {
        let (n, value) = FieldNamesFmt.parse(&&[15][..]).unwrap();
        assert_eq!(n, 1);
        assert_eq!(value, FieldNames { Payload: 15 });
        assert_eq!(MacroValueFmt.parse(&&[42][..]).unwrap(), (1, 42));
        assert_eq!(LastByteFmt.parse(&&[255][..]).unwrap(), (1, LastByte::Last));
        assert_eq!(
            LastByteFmt.parse(&&[0][..]).unwrap(),
            (1, LastByte::Unknown(0))
        );
        // The explicit Rust discriminant is 0; the Unknown payload can
        // still hold a different wire value.
        let (n, value) = OutOfOrderFmt.parse(&&[3][..]).unwrap();
        assert_eq!(n, 1);
        assert_eq!(value, OutOfOrder::Unknown(3));
        assert_eq!(OutOfOrderFmt.prepare(&value).unwrap(), 1);
        let mut out = [0];
        OutOfOrderFmt.serialize(&value, &mut out);
        assert_eq!(out, [3]);
    }
}

#[cfg(test)]
mod nested_refinement_regressions {
    use super::inline_refinements::*;
    use vest_lib::prelude::*;

    #[test]
    fn terminator_and_refined_values_agree() {
        for (input, expected) in [(b"\0tail".as_slice(), 1), (b"hello\0tail".as_slice(), 6)] {
            let (n, value) = CstringFmt.parse(&input).unwrap();
            assert_eq!(n, expected);
            assert_eq!(&*value.data, &input[..n - 1]);
            assert_eq!(CstringFmt.prepare(&value).unwrap(), n);
            let mut out = vec![0; n];
            CstringFmt.serialize(&value, &mut out);
            assert_eq!(out, &input[..n]);
        }
        assert!(CstringFmt.parse(&b"hello".as_slice()).is_err());
        assert!(CstringFmt
            .prepare(&Cstring {
                data: vec![0],
                null: 0
            })
            .is_err());
    }

    #[test]
    fn nested_integer_and_enum_checks_are_not_dropped() {
        assert_eq!(PositivePairFmt.parse(&&[3, 9][..]).unwrap(), (2, [3, 9]));
        assert!(PositivePairFmt.prepare(&[0, 9]).is_err());
        assert!(NonzeroBytesFmt.parse(&&[1, 0][..]).is_err());
        assert!(KindListFmt.prepare(&vec![Kind::B]).is_err());
        let (n, blocks) = FixedBlocksFmt.parse(&&[1, 2, 3, 4][..]).unwrap();
        assert_eq!(n, 4);
        assert_eq!(blocks, [&[1, 2][..], &[3, 4][..]]);
        assert_eq!(FixedBlocksFmt.prepare(&blocks).unwrap(), 4);
        assert_eq!(ByteAlignedBitsFmt.parse(&&[24][..]).unwrap().1.tag, Kind::A);
        assert_eq!(
            ByteAlignedBitsFmt.parse(&&[3][..]).unwrap().1.tag,
            Kind::Unknown(3)
        );
    }
}

#[cfg(test)]
mod serializer_composition_regressions {
    use super::nested_bytes::{
        Anything, NestedDynamicBytes, NestedDynamicBytesFmt, NestedFixedBytes, NestedFixedBytesFmt,
        TailVec, TailVecFmt,
    };
    use vest_lib::core::exec::parser::Parser;
    use vest_lib::core::exec::serializer::{Prepare, SerializerExt};

    #[test]
    fn nested_dynamic_bytes_roundtrip_in_place() {
        let first = [0x10, 0x11, 0x12];
        let second = [0x20, 0x21, 0x22];
        let value = NestedDynamicBytes {
            num: 2,
            num_inner: 3,
            xs: vec![first.as_slice(), second.as_slice()],
        };

        let len = NestedDynamicBytesFmt.prepare(&value).unwrap();
        let mut buf = vec![0; len];
        NestedDynamicBytesFmt.serialize(&value, buf.as_mut_slice());
        let (consumed, parsed) = NestedDynamicBytesFmt.parse(&&buf[..]).unwrap();

        assert_eq!(consumed, buf.len());
        assert_eq!(parsed, value);
    }

    #[test]
    fn nested_fixed_bytes_roundtrip_in_place() {
        let first = [0x31; 10];
        let second = [0x42; 10];
        let value = NestedFixedBytes {
            num: 2,
            xs: vec![first.as_slice(), second.as_slice()],
        };

        let len = NestedFixedBytesFmt.prepare(&value).unwrap();
        let mut buf = vec![0; len];
        NestedFixedBytesFmt.serialize(&value, buf.as_mut_slice());
        let (consumed, parsed) = NestedFixedBytesFmt.parse(&&buf[..]).unwrap();

        assert_eq!(consumed, buf.len());
        assert_eq!(parsed, value);
    }

    #[test]
    fn nested_byte_lengths_are_checked_during_prepare() {
        let chunk = [0xaa, 0xbb, 0xcc];
        let wrong_outer_count = NestedDynamicBytes {
            num: 2,
            num_inner: 3,
            xs: vec![chunk.as_slice()],
        };
        assert!(NestedDynamicBytesFmt.prepare(&wrong_outer_count).is_err());

        let short_chunk = [0xaa, 0xbb];
        let wrong_inner_count = NestedDynamicBytes {
            num: 1,
            num_inner: 3,
            xs: vec![short_chunk.as_slice()],
        };
        assert!(NestedDynamicBytesFmt.prepare(&wrong_inner_count).is_err());
    }

    #[test]
    fn tail_then_vec_roundtrip_in_place() {
        let value = TailVec {
            xs: vec![Anything { x: 1 }, Anything { x: 2 }, Anything { x: 3 }],
        };

        let len = TailVecFmt.prepare(&value).unwrap();
        let mut buf = vec![0; len];
        TailVecFmt.serialize(&value, buf.as_mut_slice());
        let (consumed, parsed) = TailVecFmt.parse(&&buf[..]).unwrap();

        assert_eq!(consumed, buf.len());
        assert_eq!(parsed, value);
    }
}

#[cfg(test)]
mod bits_endianness_sanity {
    use super::{bits, bits_little};
    use vest_lib::core::exec::parser::Parser;
    use vest_lib::core::exec::serializer::{Prepare, SerializerExt};

    #[test]
    fn version_ihl_is_byte_endian_invariant() {
        let v = bits::VersionIhl { version: 4, ihl: 5 };

        let mut be = vec![0; bits::VersionIhlFmt.prepare(&v).unwrap()];
        bits::VersionIhlFmt.serialize(&v, be.as_mut_slice());
        assert_eq!(be, vec![0x45]);

        let le_v = bits_little::VersionIhl { version: 4, ihl: 5 };
        let mut le = vec![0; bits_little::VersionIhlFmt.prepare(&le_v).unwrap()];
        bits_little::VersionIhlFmt.serialize(&le_v, le.as_mut_slice());
        assert_eq!(le, vec![0x45]);
        assert_eq!(be, le);

        let (_, parsed_be) = bits::VersionIhlFmt.parse(&&be[..]).unwrap();
        assert_eq!(parsed_be, v);

        let (_, parsed_le) = bits_little::VersionIhlFmt.parse(&&le[..]).unwrap();
        assert_eq!(parsed_le, bits_little::VersionIhl { version: 4, ihl: 5 });
    }

    #[test]
    fn cross_byte_span_differs_by_byte_endianness() {
        let be_v = bits::CrossByteSpan {
            prefix: 5,
            span: 0x155,
            suffix: 3,
        };
        let le_v = bits_little::CrossByteSpan {
            prefix: 5,
            span: 0x155,
            suffix: 3,
        };

        let mut be = vec![0; bits::CrossByteSpanFmt.prepare(&be_v).unwrap()];
        bits::CrossByteSpanFmt.serialize(&be_v, be.as_mut_slice());
        assert_eq!(be, vec![0xAA, 0xAB]);

        let mut le = vec![0; bits_little::CrossByteSpanFmt.prepare(&le_v).unwrap()];
        bits_little::CrossByteSpanFmt.serialize(&le_v, le.as_mut_slice());
        assert_eq!(le, vec![0xAB, 0xAA]);
        assert_ne!(be, le);

        let (_, parsed_be) = bits::CrossByteSpanFmt.parse(&&be[..]).unwrap();
        assert_eq!(parsed_be, be_v);

        let (_, parsed_le) = bits_little::CrossByteSpanFmt.parse(&&le[..]).unwrap();
        assert_eq!(parsed_le, le_v);
    }
}

/// Asserts on the named-format context in an error message.
///
/// With the `error-trace` feature the whole call chain is recorded, so the full
/// chain is required. Without it only the innermost failing format is kept,
/// which is what the default build reports.
#[cfg(test)]
fn assert_trace(msg: &str, full_chain: &str, innermost: &str) {
    if cfg!(feature = "error-trace") {
        assert!(
            msg.contains(full_chain),
            "expected chain {full_chain} in: {msg}"
        );
    } else {
        assert!(
            msg.contains(innermost),
            "expected format {innermost} in: {msg}"
        );
    }
}

#[cfg(test)]
mod named_error_sanity {
    use super::assert_trace;
    use super::nested_access;
    use vest_lib::core::exec::parser::Parser;
    use vest_lib::core::exec::serializer::Prepare;

    #[test]
    fn parse_error_carries_named_format_stack() {
        let input = [0xff, 0xff, 0xff, 0x00];
        let err = nested_access::FinalMsgFmt.parse(&&input[..]).unwrap_err();
        let msg = err.to_string();
        println!("Parse error message: {}", msg);
        assert!(msg.contains("input ended before the format could finish parsing"));
        assert_trace(
            &msg,
            "`combined_example` -> `generic_header`",
            "`generic_header`",
        );
    }

    #[test]
    fn prepare_error_uses_named_nested_format() {
        let empty: &[u8] = &[];
        let v = nested_access::FinalMsg {
            total_len: 16_777_215,
            body: nested_access::CombinedExample {
                header: nested_access::GenericHeader {
                    next_type: 0,
                    reserved: 0,
                    payload_length: 7,
                },
                body: empty,
            },
            hdr_payload: nested_access::PayloadWithHeader {
                hdr: nested_access::GenericHeader {
                    next_type: 0,
                    reserved: 0,
                    payload_length: 8,
                },
                body: empty,
            },
            nested: nested_access::NestedComplex {
                flag: 0,
                data: empty,
            },
        };

        let err = nested_access::FinalMsgFmt.prepare(&v).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("value failed a refinement predicate"));
        assert_trace(
            &msg,
            "`combined_example` -> `generic_header`",
            "`generic_header`",
        );
    }
}

#[cfg(test)]
mod tls_error_sanity {
    use super::assert_trace;
    use super::tls;
    use vest_lib::combinators::Named;
    use vest_lib::core::exec::parser::Parser;
    use vest_lib::core::exec::serializer::{Prepare, SerializerExt};

    #[test]
    fn pre_shared_key_extension_parse_error_is_semantic_and_deeply_nested() {
        let input = [
            0x00, 0x29, // extension_type = PreSharedKey
            0x00, 0x09, // data_len = 9
            0x00, 0x07, // psk_identities total length = 7
            0x00, 0x00, // first identity: identity_len = 0, rejected by predicate
            0x00, 0x00, 0x00, 0x00, 0x00, // remaining bytes inside the exact-length chunk
        ];

        let err = Named("client_hello_extension", tls::ClientHelloExtensionFmt)
            .parse(&&input[..])
            .unwrap_err();
        let msg = err.to_string();
        println!("TLS parse error message: {}", msg);
        assert!(msg.contains("a length-delimited parser did not consume the declared length"));
        assert_trace(
            &msg,
            "`client_hello_extension` -> `client_hello_extension_data` -> `offered_psks` -> `psk_identities`",
            "`psk_identities`",
        );
    }

    #[test]
    fn hello_retry_request_prepare_error_carries_deep_named_stack() {
        let empty: &[u8] = &[];
        let v = tls::HelloRetryRequest {
            legacy_session_id_echo_len: 0,
            legacy_session_id_echo: empty,
            cipher_suite: tls::CipherSuite::TLS_AES_128_GCM_SHA256,
            legacy_compression_method: 0,
            extensions: tls::HelloRetryRequestExtensions {
                len: 6,
                list: vec![tls::HelloRetryRequestExtension {
                    extension_type: tls::ExtensionType::Cookie,
                    data_len: 2,
                    data: tls::HelloRetryRequestExtensionData::Cookie(tls::Cookie {
                        len: 0,
                        data: empty,
                    }),
                }],
            },
        };

        let err = tls::HelloRetryRequestFmt.prepare(&v).unwrap_err();
        let msg = err.to_string();
        println!("TLS prepare error message: {}", msg);
        assert!(msg.contains("value failed a refinement predicate"));
        assert_trace(
            &msg,
            "`hello_retry_request_extensions` -> `hello_retry_request_extension_data` -> `cookie`",
            "`cookie`",
        );
    }

    #[test]
    fn hello_retry_request_roundtrips_when_well_formed() {
        let cookie_data: &[u8] = &[0xaa];
        let v = tls::HelloRetryRequest {
            legacy_session_id_echo_len: 0,
            legacy_session_id_echo: &[],
            cipher_suite: tls::CipherSuite::TLS_AES_128_GCM_SHA256,
            legacy_compression_method: 0,
            extensions: tls::HelloRetryRequestExtensions {
                len: 7,
                list: vec![tls::HelloRetryRequestExtension {
                    extension_type: tls::ExtensionType::Cookie,
                    data_len: 3,
                    data: tls::HelloRetryRequestExtensionData::Cookie(tls::Cookie {
                        len: 1,
                        data: cookie_data,
                    }),
                }],
            },
        };

        let len = tls::HelloRetryRequestFmt.prepare(&v).unwrap();
        let mut buf = vec![0; len];
        tls::HelloRetryRequestFmt.serialize(&v, buf.as_mut_slice());
        let (_, parsed) = tls::HelloRetryRequestFmt.parse(&&buf[..]).unwrap();
        assert_eq!(parsed, v);
        assert_eq!(tls::HelloRetryRequestFmt.prepare(&v).unwrap(), buf.len());
    }
}

#[cfg(test)]
mod never_error_sanity {
    use super::matches;
    use vest_lib::core::exec::parser::Parser;

    #[test]
    fn test_never_error_message() {
        let input = [0x02, 0x00, 0x00];
        let err = matches::Msg4Fmt.parse(&&input[..]).unwrap_err();
        let err_msg = err.to_string();
        println!("Never combinator error: {}", err_msg);
        assert!(err_msg.contains("i for msg4 can only be 1"));
    }
}

#[cfg(test)]
mod refined_tag_dispatch {
    use super::enum_constraints::RefinedDispatchFmt;
    use vest_lib::core::exec::parser::Parser;

    fn accepts(input: &[u8]) -> bool {
        RefinedDispatchFmt.parse(&input).is_ok()
    }

    #[test]
    fn refinement_is_checked_before_dispatch() {
        assert!(
            accepts(&[1, 1, 7]),
            "P is permitted and dispatches to its u8 body"
        );
        assert!(
            accepts(&[99, 2, 7, 8]),
            "an unknown kind still reaches the wildcard"
        );
        assert!(!accepts(&[2, 0]), "Q is excluded by the refinement");
        assert!(!accepts(&[3, 0]), "R is excluded by the refinement");
        assert!(
            !accepts(&[1, 2, 7, 8]),
            "P's body must fill its length exactly"
        );
    }
}

#[cfg(test)]
mod label_names {
    use super::names::*;
    use vest_lib::core::exec::parser::Parser;
    use vest_lib::core::exec::serializer::{Prepare, SerializerExt};

    #[test]
    fn labels_named_like_generated_bindings_roundtrip() {
        let bytes: &[u8] = &[2, 1, 0xa0, 0xa1, 0xb0, 1, 0, 2, 0, 3, 0, 4, 5, 6];
        let (n, v) = InternalNamesFmt.parse(&bytes).unwrap();
        assert_eq!(n, bytes.len());
        assert_eq!(
            (v.n, v.l, v.raw, v.packed),
            (2, 1, &[0xa0, 0xa1][..], &[0xb0][..])
        );
        assert_eq!((v.inner, v.total, v.total_len), (1, 2, 3));
        assert_eq!((v.final_v, v.x, v.tag), (4, 5, 6));
        let mut out = vec![0; InternalNamesFmt.prepare(&v).unwrap()];
        InternalNamesFmt.serialize(&v, out.as_mut_slice());
        assert_eq!(out, bytes);

        let bytes: &[u8] = &[2, 7, 8, 9];
        let (_, v) = UsesCountedFmt.parse(&bytes).unwrap();
        assert_eq!((v.body.items, v.body.final_v), (&[7, 8][..], 9));
        let mut out = vec![0; UsesCountedFmt.prepare(&v).unwrap()];
        UsesCountedFmt.serialize(&v, out.as_mut_slice());
        assert_eq!(out, bytes);
    }
}

#[cfg(test)]
mod varnum_runtime {
    use super::varnum::{
        Blob, BlobFmt, Point, PointFmt, Points, PointsFmt, Versioned, VersionedBody, VersionedFmt,
    };
    use vest_lib::prelude::*;

    #[test]
    fn point_roundtrips_and_matches_u16_be_for_small_values() {
        // 0x1234 fits in one group, so it is byte-identical to a big-endian u16.
        let wire = [0x12, 0x34, 0xff, 0xff, 0x00, 0x01];
        let (n, point) = PointFmt.parse(&&wire[..]).unwrap();
        assert_eq!(n, wire.len());
        assert_eq!(
            point,
            Point {
                x: 0x1234,
                y: 65535
            }
        );

        let len = PointFmt.prepare(&point).unwrap();
        assert_eq!(len, wire.len());
        let mut out = vec![0; len];
        PointFmt.serialize(&point, &mut out);
        assert_eq!(out, wire);
    }

    #[test]
    fn varint_length_prefix_drives_byte_array() {
        let mut wire = vec![0x80, 0x00, 0x00, 0x01];
        wire.extend(std::iter::repeat(0xab).take(32768));
        let (n, blob) = BlobFmt.parse(&&wire[..]).unwrap();
        assert_eq!(n, wire.len());
        assert_eq!(blob.len, 32768);
        assert_eq!(blob.data, &wire[4..]);

        let len = BlobFmt.prepare(&blob).unwrap();
        let mut out = vec![0; len];
        BlobFmt.serialize(&blob, &mut out);
        assert_eq!(out, wire);

        let short = Blob {
            len: 3,
            data: &[1, 2],
        };
        assert!(BlobFmt.prepare(&short).is_err());
    }

    #[test]
    fn varint_count_is_refined_and_drives_repetition() {
        let wire = [
            0x00, 0x02, 0x00, 0x01, 0x00, 0x02, 0x80, 0x00, 0x00, 0x01, 0x00, 0x00,
        ];
        let (n, points) = PointsFmt.parse(&&wire[..]).unwrap();
        assert_eq!(n, wire.len());
        assert_eq!(
            points,
            Points {
                count: 2,
                items: vec![Point { x: 1, y: 2 }, Point { x: 32768, y: 0 }],
            }
        );

        // A count of 17 violates the `0..16` refinement.
        assert!(PointsFmt.parse(&&[0x00, 0x11][..]).is_err());
        assert!(PointsFmt.parse(&&[0x80, 0x00, 0x00, 0x00][..]).is_err());
    }

    #[test]
    fn varint_const_and_choice_tag() {
        // magic = 40000, version = 32768 (two groups), body is a u16. The varint groups are
        // always big-endian; the plain `u16` body follows the schema's (default little)
        // endianness.
        let wire = [0x9c, 0x40, 0x00, 0x01, 0x80, 0x00, 0x00, 0x01, 0xef, 0xbe];
        let (n, v) = VersionedFmt.parse(&&wire[..]).unwrap();
        assert_eq!(n, wire.len());
        assert_eq!(
            v,
            Versioned {
                magic: 40000,
                version: 32768,
                body: VersionedBody::Variant2(0xbeef),
            }
        );
        let mut out = vec![0; VersionedFmt.prepare(&v).unwrap()];
        VersionedFmt.serialize(&v, &mut out);
        assert_eq!(out, wire);

        assert!(VersionedFmt
            .parse(&&[0x9c, 0x41, 0x00, 0x01, 0x00, 0x01, 0x07][..])
            .is_err());
    }
}
