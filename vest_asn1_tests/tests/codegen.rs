use std::collections::BTreeMap;
use vest_asn1::{compile_with_rule_overrides, CodegenOptions, EncodingRules};

#[test]
fn generated_modules_are_current() {
    let cases = [
        (
            include_str!("../../vest_asn1/tests/fixtures/fixture.asn1"),
            include_str!("../src/generated.rs"),
            EncodingRules::Der,
            &[][..],
            false,
        ),
        (
            include_str!("../../vest_asn1/tests/fixtures/fixture.asn1"),
            include_str!("../src/generated_borrowed_oids.rs"),
            EncodingRules::Der,
            &[][..],
            true,
        ),
        (
            include_str!("../../vest_asn1/tests/fixtures/fixture_ber.asn1"),
            include_str!("../src/generated_ber.rs"),
            EncodingRules::Ber,
            &[][..],
            false,
        ),
        (
            include_str!("../../vest_asn1/tests/fixtures/fixture_mixed.asn1"),
            include_str!("../src/generated_mixed.rs"),
            EncodingRules::Ber,
            &["Shared", "Canonical", "Ordered"][..],
            false,
        ),
        (
            include_str!("../../vest_asn1/rfcs/CMS-RFC5652-Curated.asn1"),
            include_str!("../src/generated_cms.rs"),
            EncodingRules::Ber,
            &[
                "SignedAttributes",
                "AuthAttributes",
                "Certificate",
                "CertificateList",
                "AttributeCertificate",
                "AttributeCertificateV1",
            ][..],
            false,
        ),
        (
            include_str!("../sized_set_of.asn1"),
            include_str!("../src/generated_sized_set_of_der.rs"),
            EncodingRules::Der,
            &[][..],
            false,
        ),
        (
            include_str!("../sized_sequence_of.asn1"),
            include_str!("../src/generated_sized_sequence_of_der.rs"),
            EncodingRules::Der,
            &[][..],
            false,
        ),
        (
            include_str!("../sized_set_of.asn1"),
            include_str!("../src/generated_sized_set_of_ber.rs"),
            EncodingRules::Ber,
            &[][..],
            false,
        ),
        (
            include_str!("../sized_sequence_of.asn1"),
            include_str!("../src/generated_sized_sequence_of_ber.rs"),
            EncodingRules::Ber,
            &[][..],
            false,
        ),
    ];
    for (source, expected, encoding_rules, der_definitions, borrow_oids) in cases {
        let overrides = der_definitions
            .iter()
            .map(|name| (name.to_string(), EncodingRules::Der))
            .collect::<BTreeMap<_, _>>();
        let generated = compile_with_rule_overrides(
            source,
            CodegenOptions {
                encoding_rules,
                borrow_oids,
            },
            &overrides,
        )
        .unwrap();
        assert_eq!(generated, expected, "Run make -C vest_asn1_tests generate");
    }
}
