.PHONY: generate test verify

generate:
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- ../vest_asn1/tests/fixtures/fixture.asn1 -o src/generated.rs
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- --borrow-oids \
		../vest_asn1/tests/fixtures/fixture.asn1 -o src/generated_borrowed_oids.rs
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- --rules ber ../vest_asn1/tests/fixtures/fixture_ber.asn1 -o src/generated_ber.rs
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- --rules ber \
		--der-definition Shared \
		--der-definition Canonical \
		--der-definition Ordered \
		../vest_asn1/tests/fixtures/fixture_mixed.asn1 -o src/generated_mixed.rs
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- --rules ber \
		schema_depth.asn1 -o src/generated_stress_depth.rs
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- --rules ber \
		schema_width.asn1 -o src/generated_stress_width.rs
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- \
		sized_set_of.asn1 -o src/generated_sized_set_of_der.rs
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- \
		sized_sequence_of.asn1 -o src/generated_sized_sequence_of_der.rs
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- --rules ber \
		sized_set_of.asn1 -o src/generated_sized_set_of_ber.rs
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- --rules ber \
		sized_sequence_of.asn1 -o src/generated_sized_sequence_of_ber.rs
# CMS is a BER envelope around a DER island.  BER is the default because RFC 5652
# section 1 designs every content type for "single pass processing using
# indefinite-length Basic Encoding Rules".  Each DER override below is a
# structure whose octets are a signature or digest input, so a parser that must
# not re-encode has to receive it already in DER:
#
#   SignedAttributes       RFC 5652 5.3   "MUST be DER encoded, even if the rest
#   AuthAttributes         RFC 5652 9.1    of the structure is BER encoded"
#   Certificate            RFC 5280 4.1.1.3 signature is over the DER tbsCertificate;
#                          RFC 5755 7.3   "the DER encoding of the entire PKC"
#   CertificateList        RFC 5280 5.1.1.3 signature is over the DER tbsCertList
#   AttributeCertificate   RFC 5755 7.3   same signed-object shape
#   AttributeCertificateV1 RFC 5652 12.2  same signed-object shape
#
# The rule propagates to every transitive child, which is what puts the whole
# X.509 subtree (AlgorithmIdentifier, Name, Extensions, GeneralName, ORAddress,
# PersonalName, ...) and Attribute/AttributeValue under DER.  ExtendedCertificate
# is deliberately NOT overridden: its closure reaches UnauthAttributes, which CMS
# leaves BER, and RFC 5652 section 10.2.2 declares PKCS #6 extended certificates
# obsolete.  See ../vest_asn1/rfcs/README.md for the full derivation.
	cargo run --locked --manifest-path ../Cargo.toml -p vest_asn1 -- --rules ber \
		--der-definition SignedAttributes \
		--der-definition AuthAttributes \
		--der-definition Certificate \
		--der-definition CertificateList \
		--der-definition AttributeCertificate \
		--der-definition AttributeCertificateV1 \
		../vest_asn1/rfcs/CMS-RFC5652-Curated.asn1 -o src/generated_cms.rs

test: generate
	cargo test --locked

# schema_width.asn1 is a deliberate scalability probe: a 16-field BER SEQUENCE
# cycling OPTIONAL, DEFAULT, and required components.  Its nominal exec proof
# needs more SMT budget than the Verus default, so this crate raises the ceiling.
# Compile independent groups separately and use two verifier threads to leave
# memory headroom on CI. Default crate features still include every group.
# --rlimit is a resource ceiling, not a soundness setting. Keep these settings
# in step with the Linux ASN.1 verification step in .github/workflows/ci.yml.
VERUS_ARGS := --expand-errors --rlimit 100 --num-threads 2
VERIFY_GROUPS := fixtures cms stress

verify: generate
	set -e; for group in $(VERIFY_GROUPS); do \
		cargo verus verify --no-default-features --features "$$group" \
			--locked --check-toolchain -- $(VERUS_ARGS); \
	done
