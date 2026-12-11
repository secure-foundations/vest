use super::common::Analysis;
use super::writer::render_ts;
use crate::vestir::ParamDefn;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};

impl<'a> Analysis<'a> {
    pub(crate) fn gen_bits_proofs_section(&self, name: &str, param_defns: &[ParamDefn]) -> String {
        let info = self.info(name);
        let fmt_ident = format_ident!("{}", info.names.fmt);
        let inner_ident = info.names.spec_ctor_ident();
        let generics = self.wrapper_generics(param_defns);
        let wrapper_call_args = self.wrapper_spec_call_args(param_defns);
        let inner_expr = quote! { Self::spec_inner(#(#wrapper_call_args),*) };
        let opaque = generics.is_empty();
        let lemma_unpack_pack = format_ident!("lemma_{}_unpack_pack", name);
        let lemma_pack_unpack = format_ident!("lemma_{}_pack_unpack", name);
        let lemma_wf = format_ident!("lemma_{}_mapper_wf_in_out", name);

        let safe = self.gen_safe_parser_impl(&fmt_ident, &generics, &generics, &inner_expr, opaque);
        let productive =
            self.gen_productive_impl(&fmt_ident, &generics, &generics, &inner_expr, opaque);
        let non_tail =
            self.gen_non_tail_impl(&fmt_ident, &generics, &generics, &inner_expr, opaque);
        let good =
            self.gen_good_serializer_impl(&fmt_ident, &generics, &generics, &inner_expr, opaque);
        let equiv_general =
            self.gen_equiv_general_impl(&fmt_ident, &generics, &generics, &inner_expr, opaque);
        let equiv = self.gen_equiv_impl(&fmt_ident, &generics, &generics, &inner_expr, opaque);
        let static_length = self.gen_static_length_impl(name, param_defns);
        let reveal_ty = &fmt_ident;

        let sound = quote! {
            impl #generics StrictParser for #fmt_ident #generics {
                proof fn lemma_parse_strict_consumption(&self, ibuf: Seq<u8>) {
                    reveal(<#reveal_ty as SpecParser>::spec_parse);
                    reveal(<#reveal_ty as SpecByteLen>::byte_len);
                    let fmt = #fmt_ident::#inner_ident(#(#wrapper_call_args),*);
                    broadcast use #lemma_unpack_pack, #lemma_wf;

                    assert(fmt.1.sound_inv());
                    assert(fmt.1.strict_inv());
                    fmt.lemma_parse_strict_consumption(ibuf);
                }
            }
            impl #generics SoundParser for #fmt_ident #generics {
                proof fn lemma_parse_sound_value(&self, ibuf: Seq<u8>) {
                    reveal(<#reveal_ty as SpecParser>::spec_parse);
                    reveal(<#reveal_ty as Consistency>::consistent);
                    broadcast use #lemma_unpack_pack, #lemma_wf;
                    let fmt = #fmt_ident::#inner_ident(#(#wrapper_call_args),*);

                    assert(fmt.1.sound_inv());
                    fmt.lemma_parse_sound_value(ibuf);
                }
            }
        };

        let roundtrip = quote! {
            impl #generics SPRoundTripDps for #fmt_ident #generics {
                proof fn theorem_serialize_dps_parse_roundtrip(&self, v: Self::T, obuf: Seq<u8>) {
                    reveal(<#reveal_ty as SpecSerializerDps>::spec_serialize_dps);
                    reveal(<#reveal_ty as SpecByteLen>::byte_len);
                    reveal(<#reveal_ty as SpecParser>::spec_parse);
                    broadcast use #lemma_pack_unpack;

                    let fmt = #fmt_ident::#inner_ident(#(#wrapper_call_args),*);
                    assert(fmt.1.unambiguous());
                    fmt.theorem_serialize_dps_parse_roundtrip(v, obuf);
                }
            }
        };

        let non_malleable = quote! {
            impl #generics NonMalleable for #fmt_ident #generics {
                proof fn lemma_parse_non_malleable(&self, buf1: Seq<u8>, buf2: Seq<u8>) {
                    reveal(<#reveal_ty as SpecParser>::spec_parse);
                    broadcast use #lemma_unpack_pack, #lemma_wf;

                    let fmt = #fmt_ident::#inner_ident(#(#wrapper_call_args),*);
                    fmt.lemma_parse_non_malleable(buf1, buf2);
                }
            }
        };

        render_ts(quote! {
            #safe
            #productive
            #sound
            #non_tail
            #good
            #roundtrip
            #non_malleable
            #equiv_general
            #equiv
            #static_length
        })
    }

    pub(crate) fn gen_proofs_section(&self, name: &str, param_defns: &[ParamDefn]) -> String {
        let info = self.info(name);
        let fmt_ident = format_ident!("{}", info.names.fmt);
        let generics = self.wrapper_generics(param_defns);
        let wrapper_call_args = self.wrapper_spec_call_args(param_defns);
        let inner_expr = quote! { Self::spec_inner(#(#wrapper_call_args),*) };
        let opaque = generics.is_empty();
        let type_generics = generics.clone();
        let (lossless_certificate, sound_certificate) = match self
            .defs
            .iter()
            .find(|definition| definition.name() == Some(name))
        {
            Some(crate::vestir::Definition::StructDef { .. })
            | Some(crate::vestir::Definition::ChoiceDef { .. }) => {
                let spec_ident = format_ident!("{}", info.names.spec);
                let inner_ident = format_ident!("{}", info.names.inner);
                (
                    quote! {
                        assert forall|input: #inner_ident| #[trigger]
                            fmt.1.inner.consistent(input) implies fmt.1.mapper.lossless(input) by {
                            #spec_ident::lemma_into_from(input);
                        }
                    },
                    quote! {
                        assert forall|output: #spec_ident| #[trigger]
                            fmt.1.consistent(output) implies fmt.1.mapper.sound(output) by {
                            #spec_ident::lemma_from_into(output);
                        }
                    },
                )
            }
            Some(crate::vestir::Definition::EnumDef { .. }) => {
                let exec_ident = format_ident!("{}", info.names.exec);
                let inner_ident = format_ident!("{}", info.names.inner);
                let spec_ident = format_ident!("{}", info.names.spec);
                (
                    quote! {
                        assert forall|input: #inner_ident| #[trigger]
                            fmt.1.inner.consistent(input) implies fmt.1.mapper.lossless(input) by {
                            assert(#exec_ident::structural_valid(input));
                            #exec_ident::lemma_into_from(input);
                        }
                    },
                    quote! {
                        assert forall|output: #spec_ident| #[trigger]
                            fmt.1.consistent(output) implies fmt.1.mapper.sound(output) by {
                            #exec_ident::lemma_from_into(output);
                        }
                    },
                )
            }
            _ => (TokenStream::new(), TokenStream::new()),
        };

        let safe =
            self.gen_safe_parser_impl(&fmt_ident, &generics, &type_generics, &inner_expr, opaque);
        let productive =
            self.gen_productive_impl(&fmt_ident, &generics, &type_generics, &inner_expr, opaque);
        let sound = self.gen_sound_parser_impl(
            &fmt_ident,
            &generics,
            &type_generics,
            &inner_expr,
            opaque,
            &lossless_certificate,
            info.non_malleable,
        );
        let non_tail = if info.non_tail {
            self.gen_non_tail_impl(&fmt_ident, &generics, &type_generics, &inner_expr, opaque)
        } else {
            TokenStream::new()
        };
        let good = self.gen_good_serializer_impl(
            &fmt_ident,
            &generics,
            &type_generics,
            &inner_expr,
            opaque,
        );
        let roundtrip = self.gen_sp_roundtrip_impl(
            &fmt_ident,
            &generics,
            &type_generics,
            &inner_expr,
            opaque,
            &sound_certificate,
        );
        let non_malleable = if info.non_malleable {
            self.gen_non_malleable_impl(
                &fmt_ident,
                &generics,
                &type_generics,
                &inner_expr,
                opaque,
                &lossless_certificate,
            )
        } else {
            TokenStream::new()
        };
        let equiv_general = if info.non_tail {
            self.gen_equiv_general_impl(&fmt_ident, &generics, &type_generics, &inner_expr, opaque)
        } else {
            TokenStream::new()
        };
        let equiv = self.gen_equiv_impl(&fmt_ident, &generics, &type_generics, &inner_expr, opaque);
        let static_length = self.gen_static_length_impl(name, param_defns);

        render_ts(quote! {
            #safe
            #productive
            #sound
            #non_tail
            #good
            #roundtrip
            #non_malleable
            #equiv_general
            #equiv
            #static_length
        })
    }

    fn gen_static_length_impl(&self, name: &str, params: &[ParamDefn]) -> TokenStream {
        let Some(size) = self.ctx.static_sizes.get(name) else {
            return TokenStream::new();
        };
        let format = format_ident!("{}", self.info(name).names.fmt);
        let v = self.fresh_value_binding(&format.to_string(), "v");
        let spec = format_ident!("{}", self.info(name).names.spec);
        let exec = format_ident!("{}", self.info(name).names.exec);
        let generics = self.wrapper_generics(params);
        let size = proc_macro2::Literal::usize_unsuffixed(*size);
        let conversion = match self.definition(name) {
            crate::vestir::Definition::StructDef { .. }
            | crate::vestir::Definition::ChoiceDef { .. } => {
                quote! { reveal(#spec::into_structural); }
            }
            crate::vestir::Definition::EnumDef { .. } => {
                quote! { reveal(#exec::into_structural); }
            }
            _ => TokenStream::new(),
        };
        let cases = match self.definition(name) {
            crate::vestir::Definition::ChoiceDef { combinator, .. } => {
                let arms = self
                    .choice_variant_names(combinator)
                    .into_iter()
                    .map(|variant| {
                        let variant = format_ident!("{}", variant);
                        quote! { #spec::#variant(_) => {}, }
                    });
                quote! { match #v { #(#arms)* } }
            }
            _ => TokenStream::new(),
        };
        quote! {
            impl #generics StaticByteLen for #format #generics {
                open spec fn static_byte_len() -> nat { #size as nat }

                proof fn lemma_static_len_matches_byte_len(&self, #v: Self::T) {
                    reveal(<#format as SpecByteLen>::byte_len);
                    #conversion
                    #cases
                }
            }
        }
    }

    pub(crate) fn gen_productive_impl(
        &self,
        fmt_ident: &proc_macro2::Ident,
        impl_generics: &TokenStream,
        type_generics: &TokenStream,
        inner_expr: &TokenStream,
        opaque: bool,
    ) -> TokenStream {
        let reveal_ty = quote! { #fmt_ident #type_generics };
        let reveal_spec_parse = if opaque {
            quote! { reveal(<#reveal_ty as SpecParser>::spec_parse); }
        } else {
            quote! {}
        };
        quote! {
            impl #impl_generics Productive for #fmt_ident #type_generics {
                open spec fn productive_inv(&self) -> bool {
                    #inner_expr.productive_inv()
                }

                proof fn lemma_productive(&self, s: Seq<u8>) {
                    #reveal_spec_parse
                    let fmt = #inner_expr;
                    assert(fmt.productive_inv());
                    fmt.lemma_productive(s);
                }
            }
        }
    }

    pub(crate) fn gen_safe_parser_impl(
        &self,
        fmt_ident: &proc_macro2::Ident,
        impl_generics: &TokenStream,
        type_generics: &TokenStream,
        inner_expr: &TokenStream,
        opaque: bool,
    ) -> TokenStream {
        let reveal_ty = quote! { #fmt_ident #type_generics };
        let reveal_spec_parse = if opaque {
            quote! { reveal(<#reveal_ty as SpecParser>::spec_parse); }
        } else {
            quote! {}
        };
        quote! {
            impl #impl_generics SafeParser for #fmt_ident #type_generics {
                proof fn lemma_parse_safe(&self, ibuf: Seq<u8>) {
                    #reveal_spec_parse
                    #inner_expr.lemma_parse_safe(ibuf);
                }
            }
        }
    }

    pub(crate) fn gen_sound_parser_impl(
        &self,
        fmt_ident: &proc_macro2::Ident,
        impl_generics: &TokenStream,
        type_generics: &TokenStream,
        inner_expr: &TokenStream,
        opaque: bool,
        mapper_certificate: &TokenStream,
        strict: bool,
    ) -> TokenStream {
        let reveal_projection = self.model_projection_reveal(fmt_ident);
        let reveal_ty = quote! { #fmt_ident #type_generics };
        let reveal_spec_parse = if opaque {
            quote! { reveal(<#reveal_ty as SpecParser>::spec_parse); }
        } else {
            quote! {}
        };
        let reveal_byte_len = if opaque {
            quote! { reveal(<#reveal_ty as SpecByteLen>::byte_len); }
        } else {
            quote! {}
        };
        let reveal_consistent = if opaque {
            quote! { reveal(<#reveal_ty as Consistency>::consistent); }
        } else {
            quote! {}
        };
        let strict_impl = strict.then(|| {
            quote! {
                impl #impl_generics StrictParser for #fmt_ident #type_generics {
                    proof fn lemma_parse_strict_consumption(&self, ibuf: Seq<u8>) {
                        #reveal_projection
                        #reveal_spec_parse
                        #reveal_byte_len
                        let fmt = #inner_expr;
                        #mapper_certificate
                        assert(fmt.sound_inv());
                        assert(fmt.strict_inv());
                        fmt.lemma_parse_strict_consumption(ibuf);
                    }
                }
            }
        });
        quote! {
            #strict_impl
            impl #impl_generics SoundParser for #fmt_ident #type_generics {
                proof fn lemma_parse_sound_value(&self, ibuf: Seq<u8>) {
                    #reveal_projection
                    #reveal_spec_parse
                    #reveal_consistent
                    let fmt = #inner_expr;
                    #mapper_certificate
                    assert(fmt.sound_inv());
                    fmt.lemma_parse_sound_value(ibuf);
                }
            }
        }
    }

    pub(crate) fn gen_non_tail_impl(
        &self,
        fmt_ident: &proc_macro2::Ident,
        impl_generics: &TokenStream,
        type_generics: &TokenStream,
        inner_expr: &TokenStream,
        opaque: bool,
    ) -> TokenStream {
        let v = self.fresh_value_binding(&fmt_ident.to_string(), "v");
        let reveal_projection = self.model_projection_reveal(fmt_ident);
        let reveal_ty = quote! { #fmt_ident #type_generics };
        let reveal_serialize_dps = if opaque {
            quote! { reveal(<#reveal_ty as SpecSerializerDps>::spec_serialize_dps); }
        } else {
            quote! {}
        };
        let reveal_byte_len = if opaque {
            quote! { reveal(<#reveal_ty as SpecByteLen>::byte_len); }
        } else {
            quote! {}
        };
        quote! {
            impl #impl_generics NonTailFmt for #fmt_ident #type_generics {
                proof fn lemma_serialize_dps_prepend(&self, #v: Self::SValue, obuf: Seq<u8>) {
                    #reveal_serialize_dps
                    let fmt = #inner_expr;
                    assert(fmt.serialize_dps_inv());
                    fmt.lemma_serialize_dps_prepend(#v, obuf);
                }

                proof fn lemma_serialize_dps_len(&self, #v: Self::SValue, obuf: Seq<u8>) {
                    #reveal_projection
                    #reveal_serialize_dps
                    #reveal_byte_len
                    let fmt = #inner_expr;
                    assert(fmt.serialize_dps_inv());
                    fmt.lemma_serialize_dps_len(#v, obuf);
                }
            }
        }
    }

    pub(crate) fn gen_good_serializer_impl(
        &self,
        fmt_ident: &proc_macro2::Ident,
        impl_generics: &TokenStream,
        type_generics: &TokenStream,
        inner_expr: &TokenStream,
        opaque: bool,
    ) -> TokenStream {
        let v = self.fresh_value_binding(&fmt_ident.to_string(), "v");
        let reveal_projection = self.model_projection_reveal(fmt_ident);
        let reveal_ty = quote! { #fmt_ident #type_generics };
        let reveal_serialize = if opaque {
            quote! { reveal(<#reveal_ty as SpecSerializer>::spec_serialize); }
        } else {
            quote! {}
        };
        let reveal_byte_len = if opaque {
            quote! { reveal(<#reveal_ty as SpecByteLen>::byte_len); }
        } else {
            quote! {}
        };
        quote! {
            impl #impl_generics GoodSerializer for #fmt_ident #type_generics {
                proof fn lemma_serialize_len(&self, #v: Self::SVal) {
                    #reveal_projection
                    #reveal_serialize
                    #reveal_byte_len
                    let fmt = #inner_expr;
                    assert(fmt.serialize_inv());
                    fmt.lemma_serialize_len(#v);
                }
            }
        }
    }

    pub(crate) fn gen_sp_roundtrip_impl(
        &self,
        fmt_ident: &proc_macro2::Ident,
        impl_generics: &TokenStream,
        type_generics: &TokenStream,
        inner_expr: &TokenStream,
        opaque: bool,
        mapper_certificate: &TokenStream,
    ) -> TokenStream {
        let v = self.fresh_value_binding(&fmt_ident.to_string(), "v");
        let reveal_projection = self.model_projection_reveal(fmt_ident);
        let reveal_ty = quote! { #fmt_ident #type_generics };
        let reveal_spec_parse = if opaque {
            quote! { reveal(<#reveal_ty as SpecParser>::spec_parse); }
        } else {
            quote! {}
        };
        let reveal_serialize_dps = if opaque {
            quote! { reveal(<#reveal_ty as SpecSerializerDps>::spec_serialize_dps); }
        } else {
            quote! {}
        };
        let reveal_consistent = if opaque {
            quote! { reveal(<#reveal_ty as Consistency>::consistent); }
        } else {
            quote! {}
        };
        let reveal_byte_len = if opaque {
            quote! { reveal(<#reveal_ty as SpecByteLen>::byte_len); }
        } else {
            quote! {}
        };
        quote! {
            impl #impl_generics SPRoundTripDps for #fmt_ident #type_generics {
                proof fn theorem_serialize_dps_parse_roundtrip(&self, #v: Self::T, obuf: Seq<u8>) {
                    #reveal_projection
                    #reveal_spec_parse
                    #reveal_serialize_dps
                    #reveal_consistent
                    #reveal_byte_len
                    let fmt = #inner_expr;
                    #mapper_certificate
                    assert(fmt.unambiguous());
                    fmt.theorem_serialize_dps_parse_roundtrip(#v, obuf);
                }
            }
        }
    }

    pub(crate) fn gen_non_malleable_impl(
        &self,
        fmt_ident: &proc_macro2::Ident,
        impl_generics: &TokenStream,
        type_generics: &TokenStream,
        inner_expr: &TokenStream,
        opaque: bool,
        mapper_certificate: &TokenStream,
    ) -> TokenStream {
        let reveal_ty = quote! { #fmt_ident #type_generics };
        let reveal_spec_parse = if opaque {
            quote! { reveal(<#reveal_ty as SpecParser>::spec_parse); }
        } else {
            quote! {}
        };
        quote! {
            impl #impl_generics NonMalleable for #fmt_ident #type_generics {
                proof fn lemma_parse_non_malleable(&self, buf1: Seq<u8>, buf2: Seq<u8>) {
                    #reveal_spec_parse
                    let fmt = #inner_expr;
                    #mapper_certificate
                    assert(fmt.nonmal_inv());
                    fmt.lemma_parse_non_malleable(buf1, buf2);
                }
            }
        }
    }

    pub(crate) fn gen_equiv_general_impl(
        &self,
        fmt_ident: &proc_macro2::Ident,
        impl_generics: &TokenStream,
        type_generics: &TokenStream,
        inner_expr: &TokenStream,
        opaque: bool,
    ) -> TokenStream {
        let v = self.fresh_value_binding(&fmt_ident.to_string(), "v");
        let reveal_ty = quote! { #fmt_ident #type_generics };
        let reveal_serialize_dps = if opaque {
            quote! { reveal(<#reveal_ty as SpecSerializerDps>::spec_serialize_dps); }
        } else {
            quote! {}
        };
        let reveal_serialize = if opaque {
            quote! { reveal(<#reveal_ty as SpecSerializer>::spec_serialize); }
        } else {
            quote! {}
        };
        quote! {
            impl #impl_generics EquivSerializersGeneral for #fmt_ident #type_generics {
                proof fn lemma_serialize_equiv(&self, #v: Self::SVal, obuf: Seq<u8>) {
                    #reveal_serialize_dps
                    #reveal_serialize
                    let fmt = #inner_expr;
                    assert(fmt.equiv_general_inv());
                    fmt.lemma_serialize_equiv(#v, obuf);
                }
            }
        }
    }

    pub(crate) fn gen_equiv_impl(
        &self,
        fmt_ident: &proc_macro2::Ident,
        impl_generics: &TokenStream,
        type_generics: &TokenStream,
        inner_expr: &TokenStream,
        opaque: bool,
    ) -> TokenStream {
        let v = self.fresh_value_binding(&fmt_ident.to_string(), "v");
        let reveal_ty = quote! { #fmt_ident #type_generics };
        let reveal_serialize_dps = if opaque {
            quote! { reveal(<#reveal_ty as SpecSerializerDps>::spec_serialize_dps); }
        } else {
            quote! {}
        };
        let reveal_serialize = if opaque {
            quote! { reveal(<#reveal_ty as SpecSerializer>::spec_serialize); }
        } else {
            quote! {}
        };
        quote! {
            impl #impl_generics EquivSerializers for #fmt_ident #type_generics {
                proof fn lemma_serialize_equiv_on_empty(&self, #v: Self::SVal) {
                    #reveal_serialize_dps
                    #reveal_serialize
                    let fmt = #inner_expr;
                    assert(fmt.equiv_inv());
                    fmt.lemma_serialize_equiv_on_empty(#v);
                }
            }
        }
    }
}
