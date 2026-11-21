# Coq-HoTT

- Upstream: <https://github.com/HoTT/Coq-HoTT>
- License: BSD 2-clause, `LICENSE.txt` in the repository, read 2026-10-16;
  kept verbatim in `docs/sources/licenses/Coq-HoTT.md`. The kernel
  directories of `docs/standards/kernel.md` are a build dependency,
  imported and not copied. Files re-proved from the directories above
  the kernel line are derived work: they stay under BSD 2-clause, carry
  the notice, and name the module in their header.
- Commit the ports read from: `fd312335d7949eb2b29aa33ad8552d5f49018a32`
  (the `coq-hott` 9.1 pin in `quince.opam`).
- Inventory: every module of the re-prove directories, covered, in an
  existing node or in a new one, is in `docs/sources/coq-hott-inventory.md`
  (2026-10-21).
- Route: translated onto the Quince tower per `docs/standards/hierarchy.md`;
  `reproved` when the shape changed, `adapted` when only names and scope
  handling changed.

| Coq-HoTT module | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
| HoTT.Algebra.AbGroups.Coequalizer (`ab_coeq`, the cokernel of the difference) | `theories/Algebra/AbCoequalizer.v` | 125 | reproved |
| HoTT.Algebra.AbSES.Ext | `theories/Algebra/AbExt.v` | 177 | reproved |
| HoTT.Algebra.AbSES.Ext (`is0bifunctor_ext` to `is1bifunctor_abext`) | `theories/Algebra/AbExtBifunctor.v` | 85 | reproved |
| HoTT.Algebra.AbSES.SixTerm (`cyclic'` to `ext_cyclic_ab`) | `theories/Algebra/AbExtCyclic.v` | 248 | reproved |
| HoTT.Algebra.AbGroups.AbelianGroup (`equiv_path_abgroup`), with HoTT.Algebra.Groups.Group (`equiv_path_group'`) | `theories/Algebra/AbGroupPath.v` | 1644 | reproved |
| HoTT.Algebra.Groups.Group (`isgraph_group` to `hasmorext_group`), HoTT.Algebra.AbGroups.AbelianGroup (`isgraph_abgroup` to `hasmorext_abgroup`) | `theories/Algebra/AbGroupWild.v` | 63 | reproved |
| HoTT.Algebra.AbGroups.AbHom (the action of `ab_hom` on maps in each variable; its functor laws and bifunctor instances not stated) | `theories/Algebra/AbHom.v` | 143 | reproved |
| HoTT.Spaces.FreeInt (`equiv_Z1_hom`, `Z1_mul_nat`, `ab_Z1_projective`), with HoTT.Algebra.AbGroups.AbelianGroup (`ab_mul`, `ab_mul_natural`) | `theories/Algebra/AbIntHom.v` | 71 | reproved |
| HoTT.Algebra.AbGroups.AbProjective | `theories/Algebra/AbProjective.v` | 40 | reproved |
| HoTT.Algebra.AbGroups.AbPullback | `theories/Algebra/AbPullback.v` | 57 | reproved |
| HoTT.Algebra.AbGroups.AbPushout (the pushout and its universal property) | `theories/Algebra/AbPushout.v` | 193 | reproved |
| HoTT.Algebra.AbGroups.AbPushout (`ab_pushout_embedding_inl`, `ab_pushout_surjection_inr`, `functor_ab_pushout`) | `theories/Algebra/AbPushoutMaps.v` | 193 | reproved |
| HoTT.Algebra.AbSES.Core (`AbSES'` to `ispointed_abses`, `short_five_lemma`) | `theories/Algebra/AbSES.v` | 753 | reproved |
| HoTT.Algebra.AbSES.BaerSum (`abses_trinary_baer_sum` to `baer_sum_pullback`), with HoTT.Algebra.AbGroups.Biproduct (`ab_triagonal`, `ab_cotriagonal`) | `theories/Algebra/AbSESBaerAssoc.v` | 617 | adapted |
| HoTT.Algebra.AbSES.BaerSum (`abses_baer_sum` to `baer_sum_distributive_pushouts`) | `theories/Algebra/AbSESBaerSum.v` | 279 | adapted |
| HoTT.Algebra.AbSES.Pullback (`is0functor_abses'10` to `is1functor_abses10`), AbSES.Pushout (`is0functor_abses'01` to `is1functor_abses01`), AbSES.BaerSum (`is0bifunctor_abses'`, `is1bifunctor_abses'`) | `theories/Algebra/AbSESBifunctor.v` | 69 | adapted |
| HoTT.Algebra.AbSES.DirectSum | `theories/Algebra/AbSESDirectSum.v` | 103 | reproved |
| HoTT.Algebra.AbSES.Core (`abses_from_inclusion` to the end), with HoTT.Algebra.AbGroups.AbelianGroup (`ab_kernel`, `ab_cokernel`) | `theories/Algebra/AbSESKernel.v` | 1086 | reproved |
| HoTT.Algebra.AbSES.Core (`abses_endomorphism_trivial` to `hom_loops_data_abses`) | `theories/Algebra/AbSESLoops.v` | 753 | reproved |
| HoTT.Algebra.AbSES.Core (`AbSESMorphism` to `absesmorphism_compose`) | `theories/Algebra/AbSESMorphism.v` | 753 | reproved |
| HoTT.Algebra.AbSES.Core (`abses_path_data_iso` to `path_abses`) | `theories/Algebra/AbSESPath.v` | 753 | reproved |
| HoTT.Algebra.AbSES.Core (`equiv_path_abses_1` to `equiv_ptransformation_phomotopy`) | `theories/Algebra/AbSESPathData.v` | 753 | reproved |
| HoTT.Algebra.AbSES.Pullback (`abses_pullback` to `abses_path_pullback_projection_commsq`) | `theories/Algebra/AbSESPullback.v` | 501 | reproved |
| HoTT.Algebra.AbSES.Pullback (`abses_pullback_projection_morphism` to `iscomplex_pullback_abses`) | `theories/Algebra/AbSESPullbackComplex.v` | 501 | reproved |
| HoTT.Algebra.AbSES.PullbackFiberSequence (`hfiber_cxfib'_inhabited` to `isexact_abses_pullback`) | `theories/Algebra/AbSESPullbackExact.v` | 402 | reproved |
| HoTT.Algebra.AbSES.Pullback (`equiv_hfiber_abses` to `equiv_hfiber_abses_pullback`) | `theories/Algebra/AbSESPullbackFiber.v` | 501 | reproved |
| HoTT.Algebra.AbSES.PullbackFiberSequence (`cxfib'` to `equiv_path_hfiber_cxfib'`) | `theories/Algebra/AbSESPullbackFiberSeq.v` | 402 | adapted |
| HoTT.Algebra.AbSES.Pullback (`is0functor_abses_pullback` to `abses_pullback_pmap`) | `theories/Algebra/AbSESPullbackFunctor.v` | 501 | reproved |
| HoTT.Algebra.AbSES.PullbackFiberSequence (`hfiber_cxfib'_induced_map`, `abses_pullback_splits_induced_map'`, `fmap_hfiber_abses_lemma`, `induced_map_eq`) | `theories/Algebra/AbSESPullbackInduced.v` | 402 | reproved |
| HoTT.Algebra.AbSES.Pullback (`abses_pullback_id` to `abses_pullback_pconst`) | `theories/Algebra/AbSESPullbackLaws.v` | 501 | reproved |
| HoTT.Algebra.AbSES.PullbackFiberSequence (`abses_pullback_trivial_preimage` to `abses_pullback_inclusion0_map'`) | `theories/Algebra/AbSESPullbackPreimage.v` | 402 | reproved |
| HoTT.Algebra.AbSES.PullbackFiberSequence (`abses_pullback_inclusion_transpose_map` to `abses_pullback_inclusion_transpose_beta`) | `theories/Algebra/AbSESPullbackTranspose.v` | 402 | reproved |
| HoTT.Algebra.AbSES.Pushout (`abses_pushout` to `abses_path_pushout_inclusion_commsq`) | `theories/Algebra/AbSESPushout.v` | 453 | reproved |
| HoTT.Algebra.AbSES.Pushout (`is0functor_abses_pushout` to `abses_pushout_pmap`) | `theories/Algebra/AbSESPushoutFunctor.v` | 453 | reproved |
| HoTT.Algebra.AbSES.Pushout (`abses_pushout_trivial_morphism` to `abses_pushout_pcompose`) | `theories/Algebra/AbSESPushoutLaws.v` | 453 | reproved |
| HoTT.Algebra.AbSES.SixTerm (`isexact_abses_sixterm_i` to `isexact_ext_contra_sixterm_iii`) | `theories/Algebra/AbSESSixTerm.v` | 248 | reproved |
| HoTT.Algebra.AbSES.SixTerm (`isexact_ext_contra_sixterm_iv_mor` to `isexact_ext_contra_sixterm_v`) | `theories/Algebra/AbSESSixTermExt.v` | 248 | reproved |
| HoTT.Algebra.AbSES.Core (`projection_split_iso` to `iff_abses_trivial_split`) | `theories/Algebra/AbSESSplit.v` | 753 | reproved |
| HoTT.Algebra.AbSES.Core (`projection_split_to_kernel`, `projection_split_to_kernel_beta`, `projection_split_iso1`) | `theories/Algebra/AbSESSplitKernel.v` | 51 | reproved |
| HoTT.Algebra.AbSES.Core (`isgraph_abses_path_data` to `hasmorext_abses`) | `theories/Algebra/AbSESWild.v` | 753 | reproved |
| HoTT.Algebra.AbGroups.Abelianization (`abel`, its recursor, functoriality), Algebra.Groups.Commutator (the derived quotient) | `theories/Algebra/Abelianization.v` | 923 | reproved |
| HoTT.Algebra.AbGroups.Abelianization (`IsAbelianization`, uniqueness, surjectivity, `isabelianization_identity`), Algebra.Groups.Commutator (`isabelianization_derived_quotient`) | `theories/Algebra/AbelianizationUnique.v` | 923 | reproved |
| HoTT.Algebra.AbGroups.AbelianGroup (`equiv_path_abgroup`), with HoTT.Algebra.Groups.Group (`equiv_path_group'`); the precategory of abelian groups | `theories/Algebra/AlgebraPrecategory.v` | 1644 | reproved |
| HoTT.Algebra.Groups.FreeProduct (the amalgamated free product) | `theories/Algebra/AmalgamatedFreeProduct.v` | 797 | reproved |
| HoTT.Classes.implementations.binary_naturals (the map into semirings of naturals) | `theories/Algebra/BinNatInitial.v` | 749 | reproved |
| HoTT.Algebra.AbGroups.Biproduct (`functor_ab_biprod`, `functor_ab_biprod_embedding`, `functor_ab_biprod_surjection`, `direct_sum_swap`, `ab_biprod_twist`) | `theories/Algebra/BiprodFunctor.v` | 338 | reproved |
| HoTT.Algebra.AbGroups.Biproduct (injections, projections, its beta and eta laws) | `theories/Algebra/Biproduct.v` | 338 | reproved |
| HoTT.Algebra.Groups.Group (`grp_prod`, `grp_prod_corec`: the direct product of groups, section 5) | `theories/Algebra/Biproduct.v` | 1311 | reproved |
| HoTT.Algebra.AbGroups.Centralizer | `theories/Algebra/Centralizer.v` | 138 | reproved |
| HoTT.Algebra.Rings.ChineseRemainder | `theories/Algebra/ChineseRemainder.v` | 153 | reproved |
| HoTT.Algebra.Groups.Commutator (commutators of elements, sections through `issubgroup_precomp_commutator_r`) | `theories/Algebra/Commutator.v` | 490 | reproved |
| HoTT.Algebra.Groups.Commutator (commutator subgroups, the derived subgroup; not `subgroup_eq_commutator_grp_op`) | `theories/Algebra/CommutatorSubgroup.v` | 490 | reproved |
| HoTT.Algebra.AbGroups.Cyclic, Algebra.AbGroups.Z | `theories/Algebra/Cyclic.v` | 69 | reproved |
| HoTT.Algebra.Groups.QuotientGroup, Classes.theory.ua_first_isomorphism | `theories/Algebra/FirstIsomorphism.v` | 687 | reproved |
| HoTT.Classes.implementations.field_of_fractions (`Frac`: `equiv`, `equiv_dec`, `dec_rec`, `dec_recip_respect`; `FracField`: `classes_eq_related`, `dec_recip_0`, `dec_recip_nonzero`, `F_field`, `dec_class`, `F_dec`) | `theories/Algebra/FracField.v` | 377 | reproved |
| HoTT.Classes.implementations.field_of_fractions (`nonzero_num`, `mult_num_den`, `recip_den_num`, `inject_injective`, `Frac.lift`, `FracField.Lift`) | `theories/Algebra/FracFieldLift.v` | 97 | reproved |
| HoTT.Algebra.AbGroups.FreeAbelianGroup | `theories/Algebra/FreeAbelianGroup.v` | 81 | reproved |
| HoTT.Algebra.Groups.FreeGroup | `theories/Algebra/FreeGroup.v` | 582 | reproved |
| HoTT.Algebra.Groups.FreeGroup | `theories/Algebra/FreeGroupWords.v` | 582 | reproved |
| HoTT.Spaces.FreeInt (`Z1`, `Z1_gen`, `Z1_rec`, `Z1_rec_beta`, `Z1_commutative`, `ab_Z1`, `Z1_to_Z`) | `theories/Algebra/FreeInt.v` | 57 | reproved |
| HoTT.Algebra.Rings.Vector, Algebra.Rings.KroneckerDelta | `theories/Algebra/FreeModule.v` | 365 | reproved |
| HoTT.Algebra.Groups.FreeProduct (`FreeProduct` and its recursor) | `theories/Algebra/FreeProduct.v` | 797 | reproved |
| HoTT.Algebra.AbGroups.Coequalizer (`functor_ab_coeq_id`, `functor_ab_coeq_compose`, `grp_iso_ab_coeq`, for any groups) | `theories/Algebra/GroupCoeq.v` | 125 | reproved |
| HoTT.Algebra.Groups.GroupCoeq | `theories/Algebra/GroupCoeq.v` | 115 | reproved |
| HoTT.Algebra.Groups.ShortExactSequence | `theories/Algebra/GroupExact.v` | 79 | reproved |
| HoTT.Algebra.Groups.Group | `theories/Algebra/GroupHom.v` | 1311 | reproved |
| HoTT.Algebra.Groups.Group (`equiv_path_group'`, `equiv_path_group`) | `theories/Algebra/GroupPath.v` | 41 | reproved |
| HoTT.Algebra.Groups.GrpPullback | `theories/Algebra/GroupPullback.v` | 262 | reproved |
| HoTT.Algebra.Rings.Ideal | `theories/Algebra/Ideal.v` | 1253 | reproved |
| HoTT.Algebra.Rings.Ideal | `theories/Algebra/IdealGenerated.v` | 1253 | reproved |
| HoTT.Algebra.Rings.Idempotent | `theories/Algebra/Idempotent.v` | 128 | reproved |
| HoTT.Algebra.Rings.Z | `theories/Algebra/IntInitial.v` | 87 | reproved |
| HoTT.Algebra.Groups.Group, Algebra.AbGroups.Z, Algebra.AbGroups.FiniteSum | `theories/Algebra/IntPower.v` | 1440 | reproved |
| HoTT.Classes.interfaces.integers, Classes.theory.integers | `theories/Algebra/Integers.v` | 220 | reproved |
| HoTT.Classes.theory.int_abs (and `IntAbs` of Classes.interfaces.integers) | `theories/Algebra/IntegersAbs.v` | 151 | reproved |
| HoTT.Classes.orders.integers, Classes.orders.nat_int (`induction`, `Biinduction`, the order-preserving homomorphisms) | `theories/Algebra/IntegersInduction.v` | 354 | reproved |
| HoTT.Classes.orders.integers, Classes.orders.nat_int, Classes.orders.naturals (the decomposition, the order, trichotomy and decidability) | `theories/Algebra/IntegersOrder.v` | 354 | reproved |
| HoTT.Algebra.Groups.Subgroup | `theories/Algebra/KernelImage.v` | 1382 | reproved |
| HoTT.Algebra.Groups.Finite | `theories/Algebra/Lagrange.v` | 64 | reproved |
| HoTT.Algebra.Groups.QuotientGroup, Algebra.Groups.Subgroup | `theories/Algebra/LeftCoset.v` | 1796 | reproved |
| HoTT.Algebra.Rings.Localization (the operation instances) | `theories/Algebra/Localization.v` | 548 | reproved |
| HoTT.Algebra.Rings.Localization | `theories/Algebra/LocalizationRec.v` | 548 | reproved |
| HoTT.Algebra.Rings.Localization (with `rng_localization_ind`) | `theories/Algebra/LocalizationRing.v` | 548 | reproved |
| HoTT.Algebra.Rings.Matrix | `theories/Algebra/Matrix.v` | 1049 | reproved |
| HoTT.Algebra.Rings.Matrix | `theories/Algebra/MatrixRing.v` | 1049 | reproved |
| HoTT.Algebra.Rings.Matrix | `theories/Algebra/MatrixTranspose.v` | 1049 | reproved |
| HoTT.Algebra.Rings.Module | `theories/Algebra/Module.v` | 718 | reproved |
| HoTT.Algebra.Rings.Module | `theories/Algebra/ModuleHom.v` | 718 | reproved |
| HoTT.Algebra.Groups.Subgroup | `theories/Algebra/NormalSubgroup.v` | 1382 | reproved |
| HoTT.Algebra.ooAction, Algebra.Aut | `theories/Algebra/OoAction.v` | 27 | reproved |
| HoTT.Algebra.ooGroup | `theories/Algebra/OoGroup.v` | 296 | reproved |
| HoTT.Algebra.ooGroup (section `Subgroups`) | `theories/Algebra/OoGroupCoset.v` | 296 | adapted |
| HoTT.Algebra.ooGroup (the wild-category instances) | `theories/Algebra/OoGroupWild.v` | 296 | reproved |
| HoTT.Algebra.Groups.Perfect, Algebra.Groups.Subgroup (`IsSimpleGroup`) | `theories/Algebra/Perfect.v` | 1465 | reproved |
| HoTT.Algebra.Groups.Presentation, UniMath Algebra.Free_Monoids_and_Groups | `theories/Algebra/Presentation.v` | 165 | reproved |
| HoTT.Algebra.Rings.Ring | `theories/Algebra/ProductRing.v` | 913 | reproved |
| HoTT.Algebra.AbGroups.AbelianGroup (`QuotientAbGroup`, section 5) | `theories/Algebra/QuotientGroup.v` | 333 | reproved |
| HoTT.Algebra.Groups.QuotientGroup | `theories/Algebra/QuotientGroup.v` | 414 | reproved |
| HoTT.Algebra.Rings.Module | `theories/Algebra/QuotientModule.v` | 718 | reproved |
| HoTT.Algebra.Rings.QuotientRing | `theories/Algebra/QuotientRing.v` | 184 | reproved |
| HoTT.Classes.interfaces.rationals | `theories/Algebra/RationalsInterface.v` | 28 | reproved |
| HoTT.Classes.interfaces.round, Classes.theory.rationals (order, averages, density) | `theories/Algebra/RationalsInterfaceOrder.v` | 630 | reproved |
| HoTT.Classes.interfaces.rationals (`RationalsToField`), Classes.interfaces.abstract_algebra (`FieldCharacteristic`; cited as `canonical_names` until 2026-11-11) | `theories/Algebra/RationalsToField.v` | 28 | reproved |
| HoTT.Algebra.Rings.QuotientRing | `theories/Algebra/RingFirstIsomorphism.v` | 184 | reproved |
| HoTT.Algebra.Rings.Ring | `theories/Algebra/RingHom.v` | 913 | reproved |
| HoTT.Algebra.Rings.Ring (`rng_op`; the involution is upstream's test `test1` in `test/Algebra/Rings/Ring.v`, there is no `rng_op_op`) | `theories/Algebra/RingOpposite.v` | 913 | reproved |
| HoTT.Classes.isomorphisms.rings (the identification of two structures, `iso_same_semirings`, `iso_same_rings`) | `theories/Algebra/RingPrecategory.v` | 137 | reproved |
| HoTT.Classes.isomorphisms.rings | `theories/Algebra/RingTransport.v` | 137 | reproved |
| HoTT.Classes.theory.ua_second_isomorphism, Algebra.Groups.Subgroup | `theories/Algebra/SecondIsomorphism.v` | 1610 | reproved |
| HoTT.Algebra.Groups.Subgroup, with HoTT.Algebra.AbGroups.AbelianGroup (`isabgroup_subgroup`) | `theories/Algebra/Subgroup.v` | 1715 | reproved |
| HoTT.Algebra.Groups.Subgroup | `theories/Algebra/SubgroupGenerated.v` | 1382 | adapted |
| HoTT.Algebra.Rings.Module | `theories/Algebra/Submodule.v` | 718 | reproved |
| HoTT.Classes.theory.ua_third_isomorphism | `theories/Algebra/ThirdIsomorphism.v` | 195 | reproved |
| HoTT.Algebra.Groups.Commutator (`three_subgroups_lemma`, `three_trivial_commutators`) | `theories/Algebra/ThreeSubgroups.v` | 490 | reproved |
| HoTT.Classes.categories.ua_category | `theories/Algebra/UACategory.v` | 82 | reproved |
| HoTT.Algebra.Universal.Congruence, Classes.theory.ua_first_isomorphism, Algebra.Universal.TermAlgebra | `theories/Algebra/UACongruence.v` | 748 | adapted |
| HoTT.Classes.theory.ua_first_isomorphism | `theories/Algebra/UAFirstIso.v` | 273 | reproved |
| HoTT.Algebra.Universal.Homomorphism, Classes.theory.ua_homomorphism | `theories/Algebra/UAHom.v` | 560 | adapted |
| HoTT.Classes.theory.ua_isomorphic, Classes.theory.ua_homomorphism (`path_isomorphism`) | `theories/Algebra/UAIsomorphic.v` | 523 | reproved |
| HoTT.Algebra.Universal.Operation | `theories/Algebra/UAOperation.v` | 219 | reproved |
| HoTT.Classes.theory.ua_prod_algebra | `theories/Algebra/UAProduct.v` | 188 | reproved |
| HoTT.Classes.theory.ua_quotient_algebra | `theories/Algebra/UAQuotient.v` | 359 | reproved |
| HoTT.Classes.theory.ua_second_isomorphism | `theories/Algebra/UASecondIso.v` | 228 | reproved |
| HoTT.Classes.theory.ua_subalgebra, ua_first_isomorphism, ua_homomorphism | `theories/Algebra/UASubalgebra.v` | 834 | reproved |
| HoTT.Algebra.Universal.TermAlgebra | `theories/Algebra/UATerm.v` | 392 | adapted |
| HoTT.Algebra.Universal.TermAlgebra | `theories/Algebra/UATermRec.v` | 392 | adapted |
| HoTT.Algebra.Universal.TermAlgebra | `theories/Algebra/UATermSet.v` | 392 | adapted |
| HoTT.Classes.theory.ua_third_isomorphism | `theories/Algebra/UAThirdIso.v` | 195 | reproved |
| HoTT.Algebra.Universal.Algebra | `theories/Algebra/UAlgebra.v` | 153 | adapted |
| HoTT.Categories.Adjoint.Composition.Core, Adjoint.Dual | `theories/Categories/AdjunctionCompose.v` | 121 | reproved |
| HoTT.Categories.Adjoint.Composition.IdentityLaws, .AssociativityLaw, .LawsTactic | `theories/Categories/AdjunctionComposeLaws.v` | 149 | reproved |
| HoTT.Categories.Adjoint.Functorial.Parts, Functorial.Laws (the `_nondep` forms, `left_identity_of`, `right_identity_of`) | `theories/Categories/AdjunctionConjugate.v` | 319 | reproved |
| HoTT.Categories.Adjoint.Functorial.Core | `theories/Categories/AdjunctionFunctorial.v` | 60 | reproved |
| HoTT.Categories.Adjoint.Hom, Adjoint.HomCoercions | `theories/Categories/AdjunctionHom.v` | 319 | reproved |
| HoTT.Categories.Adjoint.Functorial.Parts, Functorial.Laws (`left_morphism_of`, `right_morphism_of`, `left_composition_of`, `right_composition_of`) | `theories/Categories/AdjunctionMate.v` | 319 | reproved |
| HoTT.Categories.Adjoint.Paths | `theories/Categories/AdjunctionPath.v` | 80 | reproved |
| HoTT.Categories.Adjoint.Pointwise | `theories/Categories/AdjunctionPointwise.v` | 179 | reproved |
| HoTT.Categories.Cat.Core, Cat.Morphisms, InitialTerminalCategory.Core, .Functors, .NaturalTransformations, DualFunctor | `theories/Categories/CatPrecategory.v` | 394 | reproved |
| HoTT.Categories.ChainCategory, NatCategory | `theories/Categories/ChainCategory.v` | 155 | reproved |
| HoTT.Categories.ExponentialLaws.Law4.Functors, Law4.Law, Tactics | `theories/Categories/ExponentialCurry.v` | 318 | reproved |
| HoTT.Categories.ExponentialLaws.Law0, Law1.*, Law2.*, Law3.* | `theories/Categories/ExponentialLaws.v` | 399 | reproved |
| HoTT.Categories.Functor.Composition.Functorial.Core, .Attributes, Functor.Prod.Functorial, NaturalTransformation.Composition.Functorial, FunctorCategory.Functorial | `theories/Categories/FunctorComposeFunctor.v` | 242 | reproved |
| HoTT.Categories.Functor.Paths, Functor.Composition.Laws | `theories/Categories/FunctorPath.v` | 334 | reproved |
| HoTT.Categories.Functor.Pointwise.Core, Pointwise.Properties, NaturalTransformation.Pointwise | `theories/Categories/FunctorPointwise.v` | 258 | reproved |
| HoTT.Categories.NaturalTransformation.Composition.Laws (`associator_1`, the `left_identity_natural_transformation`s and `right_identity_natural_transformation`s), NaturalTransformation.Isomorphisms (`iso_whisker_l`) | `theories/Categories/FunctorUnitors.v` | 347 | reproved |
| HoTT.Categories.FundamentalPreGroupoidCategory, HomotopyPreCategory | `theories/Categories/FundamentalPregroupoid.v` | 152 | reproved |
| HoTT.Categories.Grothendieck.PseudofunctorToCat (`Pair`, its morphisms, `compose`, `identity`) | `theories/Categories/Grothendieck.v` | 46 | reproved |
| HoTT.Categories.Grothendieck.PseudofunctorToCat (the helpers, `category`, `pr1`), Grothendieck.ToCat, DependentProduct | `theories/Categories/GrothendieckLaws.v` | 323 | reproved |
| HoTT.Categories.CategoryOfGroupoids | `theories/Categories/GroupoidCat.v` | 24 | reproved |
| HoTT.Categories.GroupoidCategory, GroupoidCategory.Core, .Morphisms, .Dual | `theories/Categories/GroupoidCategory.v` | 139 | reproved |
| HoTT.Categories.LaxComma.CoreParts | `theories/Categories/LaxComma.v` | 261 | reproved |
| HoTT.Categories.LaxComma, LaxComma.Core, LaxComma.CoreLaws, LaxComma.Notations, LaxComma.Utf8 | `theories/Categories/LaxCommaLaws.v` | 706 | reproved |
| HoTT.Categories.Category.Prod, Functor.Prod.Core, Functor.Prod.Universal, NaturalTransformation.Prod | `theories/Categories/ProdCategory.v` | 347 | reproved |
| HoTT.Categories.ProductLaws | `theories/Categories/ProductLaws.v` | 139 | reproved |
| HoTT.Categories.Profunctor, Profunctor.Core, Profunctor.Identity, Profunctor.Representable, Profunctor.Notations, Profunctor.Utf8; HomFunctor (`hom_functor`, `contravariant_hom_functor`) | `theories/Categories/Profunctor.v` | 164 | reproved |
| HoTT.Categories.Pseudofunctor.Core, Pseudofunctor.RewriteLaws, InitialTerminalCategory.Pseudofunctors | `theories/Categories/Pseudofunctor.v` | 448 | reproved |
| HoTT.Categories.Pseudofunctor.Identity, Pseudofunctor.FromFunctor | `theories/Categories/PseudofunctorCat.v` | 245 | reproved |
| HoTT.Categories.PseudonaturalTransformation, PseudonaturalTransformation.Core | `theories/Categories/PseudonaturalTransformation.v` | 230 | reproved |
| HoTT.Categories.CategoryOfSections, CategoryOfSections.Core | `theories/Categories/SectionCategory.v` | 67 | reproved |
| HoTT.Categories.Category.Sigma.Core, Sigma.OnObjects, Sigma.OnMorphisms, Subcategory.Full, Subcategory.Wide | `theories/Categories/SigmaCategory.v` | 414 | reproved |
| HoTT.Categories.Category.Sigma.OnObjects (`sig_obj_as_sig` to `sig_obj_eq`) | `theories/Categories/SigmaCategoryIso.v` | 81 | reproved |
| HoTT.Categories.Category.Sigma.Univalent | `theories/Categories/SigmaUnivalent.v` | 362 | reproved |
| HoTT.Categories.SimplicialSets, SemiSimplicialSets | `theories/Categories/SimplicialSets.v` | 99 | reproved |
| HoTT.Categories.Category.Strict, DiscreteCategory, IndiscreteCategory | `theories/Categories/StrictCategory.v` | 103 | reproved |
| HoTT.Categories.Structure.Core, Structure.IdentityPrinciple, Structure.Notations, Structure.Utf8 | `theories/Categories/Structure.v` | 391 | reproved |
| HoTT.Categories.Category.Sum, Functor.Sum, NaturalTransformation.Sum | `theories/Categories/SumCategory.v` | 189 | reproved |
| HoTT.WildCat.AbEnriched (`IsGroupHom_0gpd`, `IsAbEnriched`, composition with sums, zero and negatives) | `theories/Categories/WildAbEnriched.v` | 344 | reproved |
| HoTT.WildCat.EpiStable (`IsAbEpiStable`, `CatIsAbExact`, monos and epis as exact pairs with zero) | `theories/Categories/WildAbEpiStable.v` | 324 | reproved |
| HoTT.WildCat.AbEnriched (`IsAbGroup_0gpd`, the operations as equivalences, cancellation and moves) | `theories/Categories/WildAbGroup0Gpd.v` | 344 | reproved |
| HoTT.WildCat.Adjoint (adjunctions, their natural equivalences, unit, counit, triangles) | `theories/Categories/WildAdjoint.v` | 408 | reproved |
| HoTT.WildCat.Adjoint (adjunctions from a unit and counit, composites, natural equivalences, postcomposition) | `theories/Categories/WildAdjointBuild.v` | 408 | reproved |
| HoTT.WildCat.HomologicalAlgebra (the baby dragon lemmas) | `theories/Categories/WildBabyDragon.v` | 816 | reproved |
| HoTT.WildCat.Core (basepoint-preserving functors) | `theories/Categories/WildBasepointFunctor.v` | 723 | reproved |
| HoTT.WildCat.Bifunctor (bifunctors, their actions and laws, equivalences and squares) | `theories/Categories/WildBifunctor.v` | 502 | reproved |
| HoTT.WildCat.Bifunctor (flipping, composites, natural transformations, opposites) | `theories/Categories/WildBifunctorCompose.v` | 502 | reproved |
| HoTT.WildCat.Coproducts (binary coproducts, the bifunctor, duality, the swap, coproducts to products) | `theories/Categories/WildBinCoproducts.v` | 454 | reproved |
| HoTT.WildCat.Coproducts (the associator, copairing against it, the cocartesian monoidal and symmetric monoidal structures) | `theories/Categories/WildBinCoproductsMonoidal.v` | 454 | adapted |
| HoTT.WildCat.Products (binary products, iterated products, the diagonal, binary products in `Type` and `ZeroGpd`) | `theories/Categories/WildBinProducts.v` | 1069 | reproved |
| HoTT.WildCat.Products (the symmetric braiding, the associator, its projection laws, the right unitor and the triangle) | `theories/Categories/WildBinProductsAssoc.v` | 1069 | adapted |
| HoTT.WildCat.Products (the binary product bifunctor, its actions against projections and pairing) | `theories/Categories/WildBinProductsFunctor.v` | 1069 | reproved |
| HoTT.WildCat.Products (the pentagon, the hexagon, the cartesian monoidal and symmetric monoidal structures) | `theories/Categories/WildBinProductsMonoidal.v` | 1069 | reproved |
| HoTT.WildCat.Products (the swap and the twist) | `theories/Categories/WildBinProductsSym.v` | 1069 | reproved |
| HoTT.WildCat.Monoidal (the braid as an equivalence, moving braids, naturality, the opposite braiding) | `theories/Categories/WildBraiding.v` | 692 | reproved |
| HoTT.WildCat.Coproducts (indexed coproducts, the coproduct functor, coproducts in `Type`, coproducts to products) | `theories/Categories/WildCoproducts.v` | 454 | reproved |
| HoTT.WildCat.Core (graphs through 1-functors) | `theories/Categories/WildCore.v` | 723 | reproved |
| HoTT.WildCat.HomologicalAlgebra (the spider, incomplete snail and diamond lemmas) | `theories/Categories/WildDiagramLemmas.v` | 816 | reproved |
| HoTT.WildCat.Displayed (displayed graphs through displayed wild 1-categories, whiskering, `DMonic`, `DEpic`) | `theories/Categories/WildDisplayed.v` | 517 | reproved |
| HoTT.WildCat.DisplayedEquiv (`DHasEquivs`, displayed inverses, `hasequivs_total`) | `theories/Categories/WildDisplayedEquiv.v` | 557 | reproved |
| HoTT.WildCat.DisplayedEquiv (identities and composites of displayed equivalences) | `theories/Categories/WildDisplayedEquivCompose.v` | 557 | reproved |
| HoTT.WildCat.DisplayedEquiv (cancellation, monic and epic displayed equivalences, movement, inverses) | `theories/Categories/WildDisplayedEquivLaws.v` | 557 | reproved |
| HoTT.WildCat.DisplayedEquiv (`diemap` to `demap_inv`, displayed univalence, `isunivalent1cat_total`) | `theories/Categories/WildDisplayedEquivMaps.v` | 557 | reproved |
| HoTT.WildCat.Displayed (`IsD1Functor`, the total functor, identity, constant and composite displayed functors, products) | `theories/Categories/WildDisplayedFunctor.v` | 517 | reproved |
| HoTT.WildCat.Displayed (the total category, `IsD1Cat_Strong`) | `theories/Categories/WildDisplayedTotal.v` | 517 | reproved |
| HoTT.WildCat.EpiStable (epi-stable categories, lifts, mono-epi cancellation) | `theories/Categories/WildEpiStable.v` | 324 | reproved |
| HoTT.WildCat.Equiv (`HasEquivs`, inverses, identities and composites) | `theories/Categories/WildEquiv.v` | 719 | reproved |
| HoTT.WildCat.Equiv (the core, initial and terminal objects up to equivalence, bi-invertible morphisms) | `theories/Categories/WildEquivCore.v` | 719 | reproved |
| HoTT.WildCat.Equiv (functors on equivalences, univalent wild 1-categories) | `theories/Categories/WildEquivFunctor.v` | 719 | reproved |
| HoTT.WildCat.EquivGpd | `theories/Categories/WildEquivGpd.v` | 252 | reproved |
| HoTT.WildCat.Equiv, Universe, Prod, Induced (the `HasEquivs` instances) | `theories/Categories/WildEquivInstances.v` | 1267 | adapted |
| HoTT.WildCat.Equiv (cancellation and movement) | `theories/Categories/WildEquivMove.v` | 719 | reproved |
| HoTT.WildCat.HomologicalAlgebra (the weak four lemmas, the two-by-three lemmas) | `theories/Categories/WildFourLemma.v` | 816 | reproved |
| HoTT.WildCat.FunctorCat, Graph, Category | `theories/Categories/WildFunctorCat.v` | 272 | adapted |
| HoTT.WildCat.Core (1-groupoids, epimorphisms, monomorphisms, sections, retractions) | `theories/Categories/WildGroupoid.v` | 723 | reproved |
| HoTT.WildCat.Core (initial and terminal objects) | `theories/Categories/WildInitialTerminal.v` | 723 | reproved |
| HoTT.Algebra.Categorical.MonoidObject (the monoid of maps into a monoid object, `mo_preserved`) | `theories/Categories/WildMonoidEnriched.v` | 317 | reproved |
| HoTT.Algebra.Categorical.MonoidObject (monoid, commutative monoid, comonoid and cocommutative comonoid objects) | `theories/Categories/WildMonoidObject.v` | 317 | reproved |
| HoTT.Algebra.Categorical.MonoidObject (`mo_co_op`, `cmo_coco_op`) | `theories/Categories/WildMonoidObjectOp.v` | 317 | reproved |
| HoTT.WildCat.Monoidal (associators, unitors, triangle, pentagon, braidings, hexagons, monoidal and symmetric monoidal categories, naturality of the associator, opposites) | `theories/Categories/WildMonoidal.v` | 692 | reproved |
| HoTT.WildCat.Monoidal (Kelly's coherences, monoidal functors) | `theories/Categories/WildMonoidalCoherence.v` | 692 | reproved |
| HoTT.WildCat.Monoidal (`ismonoidal_op'`, `issymmetricmonoidal_op'`) | `theories/Categories/WildMonoidalOp.v` | 692 | reproved |
| HoTT.WildCat.NatTrans (natural equivalences, pointed transformations) | `theories/Categories/WildNatEquiv.v` | 375 | reproved |
| HoTT.WildCat.NatTrans (transformations, naturality, bundled natural transformations) | `theories/Categories/WildNatTrans.v` | 375 | reproved |
| HoTT.WildCat.Opposite, WildCat.Induced | `theories/Categories/WildOpposite.v` | 213 | adapted |
| HoTT.Pointed.Core (lines 535–625, 705–718: pType and pForall as graphs, 0-coherent categories, is1cat_ptype, is1cat_pforall, is1gpd_pforall, ispointedcat_ptype, the forgetful functor) | `theories/Categories/WildPType.v` | 91 | adapted |
| HoTT.Pointed.Core (lines 720–768, 989–1033: binary and indexed products, hasmorext_ptype, hasequivs_ptype, hasmorext_core_ptype, isunivalent_ptype) | `theories/Categories/WildPTypeEquiv.v` | 90 | adapted |
| HoTT.Pointed.Core (lines 627–703: is3graph_ptype, is21cat_ptype) | `theories/Categories/WildPTypeTwoOne.v` | 76 | adapted |
| HoTT.WildCat.Paths | `theories/Categories/WildPaths.v` | 126 | adapted |
| HoTT.WildCat.Forall, Sigma | `theories/Categories/WildPiSigma.v` | 110 | adapted |
| HoTT.WildCat.PointedCat | `theories/Categories/WildPointed.v` | 115 | adapted |
| HoTT.WildCat.Prod | `theories/Categories/WildProd.v` | 287 | adapted |
| HoTT.WildCat.Products (indexed products, uniqueness, the product functor, products in `Type` and `ZeroGpd`) | `theories/Categories/WildProducts.v` | 1069 | reproved |
| HoTT.WildCat.Pullbacks | `theories/Categories/WildPullbacks.v` | 244 | reproved |
| HoTT.WildCat.Square | `theories/Categories/WildSquare.v` | 165 | reproved |
| HoTT.WildCat.Core (strong 1-categories, morphism extensionality) | `theories/Categories/WildStrong.v` | 723 | reproved |
| HoTT.WildCat.EmptyCat, UnitCat, Sum | `theories/Categories/WildSum.v` | 144 | adapted |
| HoTT.WildCat.Monoidal (the second hexagon, opposite monoidal and symmetric monoidal categories) | `theories/Categories/WildSymmetricMonoidal.v` | 692 | reproved |
| HoTT.WildCat.HomologicalAlgebra (the 3×3 lemmas) | `theories/Categories/WildThreeByThree.v` | 816 | reproved |
| HoTT.WildCat.MonoidalTwistConstruction (the twist as an equivalence, its finer naturality, the move lemmas, the associator) | `theories/Categories/WildTwist.v` | 525 | adapted |
| HoTT.WildCat.MonoidalTwistConstruction (`twist_hex'`) | `theories/Categories/WildTwistHexagon.v` | 525 | adapted |
| HoTT.WildCat.MonoidalTwistConstruction (the left unitor, triangle, pentagon, hexagon, monoidal and symmetric monoidal structures) | `theories/Categories/WildTwistMonoidal.v` | 525 | adapted |
| HoTT.WildCat.TwoOneCat, Paths (`is21cat_paths`), Universe (`is21cat_type`) | `theories/Categories/WildTwoOneCat.v` | 375 | reproved |
| HoTT.WildCat.Universe | `theories/Categories/WildUniverse.v` | 170 | adapted |
| HoTT.WildCat.Yoneda (the hom-functor into types, `opyon`, `yon`) | `theories/Categories/WildYoneda.v` | 547 | adapted |
| HoTT.WildCat.Yoneda (the hom-functor into 0-groupoids, `opyon_0gpd`, `yon_0gpd`) | `theories/Categories/WildYonedaZeroGpd.v` | 547 | adapted |
| HoTT.WildCat.ZeroGroupoid (the wild category of 0-groupoids, its equivalences, induced 0-groupoids) | `theories/Categories/WildZeroGpd.v` | 333 | reproved |
| HoTT.WildCat.ZeroGroupoid (products, the terminal 0-groupoid, pullbacks) | `theories/Categories/WildZeroGpdLimits.v` | 333 | adapted |
| HoTT.Spaces.Nat.Binomial (nat_choose_step, nat_choose, nat_choose_succ to nat_choose_sub) | `theories/Combinatorics/BinomialCoefficient.v` | 136 | mechanical |
| HoTT.Spaces.Cantor | `theories/Combinatorics/CantorSpace.v` | 37 | mechanical |
| HoTT.Misc.CompactTypes (issigmacompact_contr to issigmacompact_decidable_hprop, issigmacompact_sigma to issigmacompact_detachable_subtype) | `theories/Combinatorics/CompactClosure.v` | 434 | adapted |
| HoTT.Misc.CompactTypes (issearchable_hprop to issearchable_suspension) | `theories/Combinatorics/CompactImages.v` | 434 | adapted |
| HoTT.Misc.CompactTypes (IsSigmaCompact to issigmacompact_iff_not_or_issearchable) | `theories/Combinatorics/CompactTypes.v` | 434 | adapted |
| HoTT.Spaces.Nat.Factorial (factorial, nat_factorial_zero to nat_divides_factorial_mul_factorial_add') | `theories/Combinatorics/Factorial.v` | 95 | mechanical |
| HoTT.Spaces.Finite.Finite (lines 233–391: finite_sum to fcard_aut) | `theories/Combinatorics/FiniteClosure.v` | 140 | mechanical |
| HoTT.Spaces.Finite.Finite (lines 148–232: decidablepaths_finite to isprojective_fin_n) | `theories/Combinatorics/FiniteDecidable.v` | 74 | mechanical |
| HoTT.Spaces.Finite.Finite (lines 630–755: leq_inj_finite to finite_enumeration_repeats) | `theories/Combinatorics/FiniteInjSurj.v` | 118 | mechanical |
| HoTT.Spaces.Finite.Finite (lines 392–493: finite_sigma to finmult_const) | `theories/Combinatorics/FiniteSigma.v` | 86 | mechanical |
| HoTT.Spaces.Finite.Finite (lines 494–629: finite_detachable_subset to fcard_quotient) | `theories/Combinatorics/FiniteSubset.v` | 126 | mechanical |
| HoTT.Spaces.Finite.Finite (lines 1–147: Finite to fcard_succ) | `theories/Combinatorics/FiniteType.v` | 122 | mechanical |
| HoTT.Spaces.Finite.Finite (whole, re-exported) | `theories/Combinatorics/FiniteTypes.v` | 0 | mechanical |
| HoTT.Spaces.Nat.Division (lines 857–1043: NatBezout to nat_lcm_unique) | `theories/Combinatorics/NatBezoutLcm.v` | 166 | mechanical |
| HoTT.Spaces.Nat.Division (lines 1206–1341: IsComposite to prime_factorization) | `theories/Combinatorics/NatComposite.v` | 127 | mechanical |
| HoTT.Spaces.Nat.Division (lines 166–342: nat_div_mod_unique to nat_div_mul_add_cancel_l) | `theories/Combinatorics/NatDivMod.v` | 157 | mechanical |
| HoTT.Spaces.Nat.Division (lines 506–677: nat_div_cancel_mul_l to nat_divides_l_mul) | `theories/Combinatorics/NatDivModCancel.v` | 156 | mechanical |
| HoTT.Spaces.Nat.Division (lines 343–505: nat_div_mul_add_cancel_r to nat_divides_sub_mod) | `theories/Combinatorics/NatDivModLaws.v` | 144 | mechanical |
| HoTT.Spaces.Nat.Division (lines 10–165: NatDivides to divides_divisor) | `theories/Combinatorics/NatDivides.v` | 132 | mechanical |
| HoTT.Spaces.Nat.Division (whole, re-exported) | `theories/Combinatorics/NatDivision.v` | 0 | mechanical |
| HoTT.Spaces.Nat.Division (lines 678–856: nat_gcd_zero_l to nat_gcd_r_sub) | `theories/Combinatorics/NatGcd.v` | 155 | mechanical |
| HoTT.Spaces.Nat.Division (lines 1044–1205: nat_lcm_comm, nat_lcm_assoc, IsPrime to nat_divides_prime_l) | `theories/Combinatorics/NatPrime.v` | 146 | mechanical |
| HoTT.Classes.theory.apartness, Classes.theory.fields; also UniMath Algebra.Apartness, Algebra.ConstructiveStructures | `theories/Hierarchy/ApartRing.v` | 548 | reproved |
| HoTT.Classes.interfaces.abstract_algebra | `theories/Hierarchy/Apartness.v` | 463 | reproved |
| HoTT.Universes.BAut (lines 1–97) | `theories/Hierarchy/BAut.v` | 78 | mechanical |
| HoTT.Universes.BAut (lines 98–228) | `theories/Hierarchy/BAutCenter.v` | 122 | mechanical |
| HoTT.Universes.BAut (lines 229–end) | `theories/Hierarchy/BAutClassifying.v` | 55 | mechanical |
| HoTT.Classes.interfaces.abstract_algebra (`IsBoundedSemiLattice`, `IsBoundedJoinSemiLattice`, `IsBoundedMeetSemiLattice`) and Classes.theory.lattices (`bounded_join_sl_is_join_sl`, `bounded_meet_sl_is_meet_sl`, `projected_bounded_sl`) | `theories/Hierarchy/BoundedSemiLattice.v` | 34 | reproved |
| HoTT.Truncations.Constant (lines 1–138) | `theories/Hierarchy/ConditionallyConstant.v` | 119 | mechanical |
| HoTT.Classes.theory.fields; also UniMath Algebra.ConstructiveStructures | `theories/Hierarchy/ConstructiveField.v` | 318 | reproved |
| HoTT.Classes.interfaces.orders, Classes.orders.fields; HoTT Book section 11.2 | `theories/Hierarchy/ConstructiveOrderedField.v` | 295 | reproved |
| HoTT.Classes.orders.lattices (join_lt_l_l, join_lt_l_r, join_lt_r, meet_lt_r_l, meet_lt_r_r, meet_lt_l) | `theories/Hierarchy/ConstructiveOrderedField.v` | 656 | reproved |
| HoTT.Universes.DProp (lines 1–143) | `theories/Hierarchy/DProp.v` | 110 | mechanical |
| HoTT.Universes.DProp (lines 144–318) | `theories/Hierarchy/DPropOps.v` | 140 | mechanical |
| HoTT.Classes.orders.orders, Classes.orders.lattices | `theories/Hierarchy/DecidablePseudoOrder.v` | 1219 | reproved |
| HoTT.Classes.interfaces.abstract_algebra | `theories/Hierarchy/Field.v` | 463 | reproved |
| HoTT.Spaces.Finite.Fin (lines 1–126: Fin to path_nat_fin_last), HoTT.Spaces.Finite.Tactics | `theories/Hierarchy/Fin.v` | 104, 12 | mechanical |
| HoTT.Spaces.Finite.Fin (lines 244–368: fin_equiv to nat_eq_fin_equiv) | `theories/Hierarchy/FinEquiv.v` | 113 | mechanical |
| HoTT.Spaces.Finite.FinInduction | `theories/Hierarchy/FinInduction.v` | 71 | mechanical |
| HoTT.Spaces.Finite.FinNat | `theories/Hierarchy/FinNat.v` | 143 | mechanical |
| HoTT.Spaces.Finite.Fin (lines 369–439: nat_fin to sperners_lemma_1d) | `theories/Hierarchy/FinSegments.v` | 64 | mechanical |
| HoTT.Spaces.Finite.FinSeq | `theories/Hierarchy/FinSeq.v` | 181 | mechanical |
| HoTT.Spaces.Finite.Fin (whole, re-exported) | `theories/Hierarchy/FinSets.v` | 0 | mechanical |
| HoTT.Spaces.Finite.Fin (lines 127–243: fin_transpose_last_two to fin_transpose_last_with_invol) | `theories/Hierarchy/FinTranspose.v` | 101 | mechanical |
| HoTT.Classes.theory.groups | `theories/Hierarchy/Group.v` | 233 | reproved |
| HoTT.Classes.interfaces.orders, Classes.orders.lattices | `theories/Hierarchy/LatticeOfOrder.v` | 855 | reproved |
| HoTT.Spaces.List.Core | `theories/Hierarchy/List.v` | 159 | mechanical |
| HoTT.Spaces.List.Theory (lines 1023–1294: repeat, forall) | `theories/Hierarchy/ListForall.v` | 249 | mechanical |
| HoTT.Spaces.List.Theory (lines 1–241: length_0 to list_map2_repeat_r) | `theories/Hierarchy/ListLength.v` | 213 | mechanical |
| HoTT.Spaces.List.Theory (lines 329–557: getting elements) | `theories/Hierarchy/ListNth.v` | 210 | mechanical |
| HoTT.Spaces.List.Paths | `theories/Hierarchy/ListPaths.v` | 89 | mechanical |
| HoTT.Spaces.List.Theory (lines 558–826: drop, take, remove, filter) | `theories/Hierarchy/ListRemove.v` | 238 | mechanical |
| HoTT.Spaces.List.Theory (lines 242–328: reversal) | `theories/Hierarchy/ListReverse.v` | 78 | mechanical |
| HoTT.Spaces.List.Theory (lines 827–1022: sequences) | `theories/Hierarchy/ListSeq.v` | 175 | mechanical |
| HoTT.Spaces.List.Theory (whole, re-exported) | `theories/Hierarchy/ListTheory.v` | 0 | mechanical |
| HoTT.Truncations.Constant (lines 139–end) | `theories/Hierarchy/MerelyRecHSet.v` | 64 | mechanical |
| HoTT.Classes.interfaces.abstract_algebra (`IsSemiGroup` through `IsAbGroup`) | `theories/Hierarchy/Monoid.v` | 463 | reproved |
| HoTT.Spaces.NatSeq.Core | `theories/Hierarchy/NatSeq.v` | 59 | mechanical |
| HoTT.Classes.interfaces.canonical_names (`mc_scope` notations) | `theories/Hierarchy/Notations.v` | 513 | adapted |
| HoTT.Universes.ObjectClassifier | `theories/Hierarchy/ObjectClassifier.v` | 145 | mechanical |
| HoTT.Classes.interfaces.canonical_names (operation classes) | `theories/Hierarchy/Operations.v` | 513 | reproved |
| HoTT.Classes.interfaces.orders | `theories/Hierarchy/OrderedRing.v` | 199 | reproved |
| HoTT.Classes.interfaces.orders and canonical_names | `theories/Hierarchy/Orders.v` | 199 | reproved |
| HoTT.Pointed.pFiber (lines 1–19, 59–121: ispointed_fiber, pfiber, pfib, functor_pfiber, pequiv_pfiber, square_functor_pfiber, square_pequiv_pfiber, pfiber2_loops, pfiber2_loops_beta) | `theories/Hierarchy/PointedFiber.v` | 70 | mechanical |
| HoTT.Pointed.pMap (lines 98–end: functor_pforall_right, equiv_functor_pforall_id, functor2_pforall_right, functor2_pforall_right_refl, pmap_compose_ppforall and its laws) | `theories/Hierarchy/PointedForallFunctor.v` | 108 | mechanical |
| HoTT.Pointed.pMap (lines 1–97: pmap_from_point, pmap_from_pointed, pforall_from_pointed, precompose_pconst, postcompose_pconst, pconst_factor, equiv_inverse_path_pmap_1, fiberwise_pointed_map_rec, Build_pHomotopy_pForall) | `theories/Hierarchy/PointedMap.v` | 85 | mechanical |
| HoTT.Pointed.pModality | `theories/Hierarchy/PointedModality.v` | 62 | mechanical |
| HoTT.Pointed.pTrunc (lines 1–101, 160–end: pTr, ptr, pequiv_ptr, pTr_rec, pTr_rec_beta_path, pTr_rec_beta, pTr_ind, pequiv_ptr_rec, is0functor_ptr, is1functor_ptr, ptr_natural_path, ptr_natural, ptr_functor_pconst, pequiv_ptr_functor, istrunc_pforall, istrunc_pmap, contr_pmap_isconnected_inO, is_minus_one_connected_pointed) | `theories/Hierarchy/PointedTrunc.v` | 108 | adapted |
| HoTT.Projective | `theories/Hierarchy/Projective.v` | 151 | mechanical |
| HoTT.Classes.interfaces.orders, Classes.orders.orders | `theories/Hierarchy/PseudoOrder.v` | 762 | reproved |
| HoTT.Classes.interfaces.orders, Classes.orders.rings, Classes.orders.semirings | `theories/Hierarchy/PseudoOrderedRing.v` | 1540 | reproved |
| HoTT.Universes.Rigid | `theories/Hierarchy/Rigid.v` | 129 | mechanical |
| HoTT.Classes.interfaces.abstract_algebra | `theories/Hierarchy/Ring.v` | 463 | reproved |
| HoTT.Universes.Smallness | `theories/Hierarchy/Smallness.v` | 172 | mechanical |
| HoTT.Homotopy.Suspension (lines 1–191: Susp, North, South, merid, Susp_ind, Susp_ind_beta_merid, Susp_ind_FlFr, Susp_ind_FFlr, Susp_ind_FFlFr, Susp_ind_FFlFFr, Susp_rec, Susp_rec_beta_merid, Susp_rec_beta_zigzag, Susp_rec_homotopic, Susp_rec_homotopic', Susp_ind_eta_homotopic, Susp_rec_eta_homotopic, Susp_ind_eta, Susp_rec_eta) | `theories/Hierarchy/Suspension.v` | 165 | mechanical |
| HoTT.HIT.unique_choice | `theories/Hierarchy/UniqueChoice.v` | 27 | mechanical |
| HoTT.Universes.Automorphisms (lines 1–131) | `theories/Hierarchy/UniverseAutomorphisms.v` | 113 | mechanical |
| HoTT.Universes.Automorphisms (lines 132–end) | `theories/Hierarchy/UniverseAutomorphismsLEM.v` | 79 | mechanical |
| HoTT.Universes.UniverseLevel | `theories/Hierarchy/UniverseLevel.v` | 112 | mechanical |
| HoTT.Spaces.BinInt.Core (lines 1–105, 229–250) | `theories/Numbers/BinInt.v` | 98 | mechanical |
| HoTT.Spaces.BinInt.Spec (lines 276–458) | `theories/Numbers/BinIntAssoc.v` | 169 | mechanical |
| HoTT.Spaces.BinInt.Equiv | `theories/Numbers/BinIntIter.v` | 95 | mechanical |
| HoTT.Spaces.BinInt.Spec (lines 1–162) | `theories/Numbers/BinIntLaws.v` | 132 | mechanical |
| HoTT.Spaces.BinInt.LoopExp (lines 1–105) | `theories/Numbers/BinIntLoopExp.v` | 93 | mechanical |
| HoTT.Spaces.BinInt.LoopExp (lines 106–198) | `theories/Numbers/BinIntLoopExpAdd.v` | 88 | mechanical |
| HoTT.Spaces.BinInt.Core (lines 106–228) | `theories/Numbers/BinIntOps.v` | 94 | mechanical |
| HoTT.Spaces.BinInt.Spec (lines 163–275) | `theories/Numbers/BinIntPosSub.v` | 105 | mechanical |
| HoTT.Classes.implementations.binary_naturals (basics, binary_equiv, semiring_struct, decidable) | `theories/Numbers/BinNat.v` | 749 | reproved |
| HoTT.Classes.implementations.binary_naturals (the orders of naturals, other_laws, trichotomy) | `theories/Numbers/BinNatOrder.v` | 749 | reproved |
| HoTT.Classes.implementations.binary_naturals (semiring_laws) | `theories/Numbers/BinNatSemiRing.v` | 749 | reproved |
| HoTT.Classes.implementations.binary_naturals (minus) | `theories/Numbers/BinNatSub.v` | 749 | reproved |
| HoTT.Classes.implementations.natpair_integers (`Z_ring`, `Z_zero_product`) and Classes.theory.integers (`int_integral_domain`) | `theories/Numbers/Int.v` | 1299 | reproved |
| HoTT.Classes.implementations.natpair_integers (the semiring orders) | `theories/Numbers/IntOrder.v` | 1116 | reproved |
| HoTT.Classes.implementations.natpair_integers (`Zle_cast_embedding`, `Z_is_apart`, `Z_full_psorder`, `Zmult_strong_ext_l`, `Z_full_pseudo_srorder`) | `theories/Numbers/IntPseudoOrder.v` | 120 | reproved |
| HoTT.Analysis.Locator (locator to ltrx_locates_right, all_reals_locators, locator_left, locator_second) | `theories/Numbers/Locator.v` | 793 | reproved |
| HoTT.Analysis.Locator (locator_minus, locator_meet, locator_join, locator_plus, locator_recip_pos, locator_recip_neg, locator_recip) | `theories/Numbers/LocatorArith.v` | 793 | reproved |
| HoTT.Analysis.Locator (lower_bound, upper_bound, tight_bound, archimedean_structure) | `theories/Numbers/LocatorBounds.v` | 793 | reproved |
| HoTT.Analysis.Locator (locator_limit) | `theories/Numbers/LocatorLimit.v` | 793 | reproved |
| HoTT.Classes.implementations.peano_naturals (semiring, order), Classes.theory.naturals (initiality), Classes.interfaces.naturals and Classes.theory.nat_distance (distance) | `theories/Numbers/Nat.v` | 1052 | reproved |
| HoTT.Spaces.Nat.Arithmetic (lines 1–172, 224–252: nataddsub_comm_ineq_lemma to n_leq_m_n_leq_plus_m_k, ineq_sub') | `theories/Numbers/NatArithmetic.v` | 179 | mechanical |
| HoTT.Spaces.Nat.Arithmetic (lines 173–223, 253–287: increasing_geq and its schemes, increasing_geq_S_n, increasing_geq_n_0, increasing_geq_minus, leq_equivalent, leq_wrapper, symmetric_rel_total_order) | `theories/Numbers/NatClimb.v` | 75 | mechanical |
| HoTT.Spaces.Nat.Paths (code_nat, idcode_nat, path_nat, isequiv_path_nat, equiv_path_nat) | `theories/Numbers/NatPaths.v` | 39 | mechanical |
| HoTT.Spaces.Pos.Core (lines 1–125) | `theories/Numbers/Pos.v` | 99 | mechanical |
| HoTT.Spaces.Pos.Spec (lines 1–156, 169–208) | `theories/Numbers/PosLaws.v` | 171 | mechanical |
| HoTT.Spaces.Pos.Spec (lines 157–168, 209–275) | `theories/Numbers/PosMult.v` | 68 | mechanical |
| HoTT.Spaces.Pos.Core (lines 299–427) | `theories/Numbers/PosNumerals.v` | 103 | mechanical |
| HoTT.Spaces.Pos.Core (lines 126–298) | `theories/Numbers/PosOps.v` | 137 | mechanical |
| HoTT.Classes.theory.premetric (the classes, approximations, limits, section cauchy) | `theories/Numbers/Premetric.v` | 1054 | reproved |
| HoTT.Classes.theory.premetric (section interval) | `theories/Numbers/PremetricInterval.v` | 1054 | reproved |
| HoTT.Classes.theory.premetric (`NonExpanding`, `Lipschitz`, `Uniform`, `Continuous`; sections closeness and compositions; section lipschitz_lim since 2026-10-22) | `theories/Numbers/PremetricMaps.v` | 1054 | reproved |
| HoTT.Classes.theory.premetric (`map2`; sections currying, pair, prod_equiv, map2) | `theories/Numbers/PremetricPairs.v` | 1054 | reproved |
| HoTT.Classes.theory.premetric (sections close_prod and close_arrow) | `theories/Numbers/PremetricProd.v` | 1054 | reproved |
| HoTT.Classes.theory.premetric (`Q_close` and the rationals' premetric instance) | `theories/Numbers/PremetricQ.v` | 1054 | reproved |
| HoTT.Classes.theory.premetric (section rationals: `Qclose_alt` and the operations), Classes.theory.rationals (`Qpos_upper`, `Qpos_upper_inject`) | `theories/Numbers/PremetricQOps.v` | 1054 | reproved |
| HoTT.Classes.theory.rationals (the absolute value: `Qabs_nonneg` through `Qabs_neg_flip`, `pos_of_Q`, `Q_abs_plus_1_bounds`, `Qabs_mult`) | `theories/Numbers/QAbs.v` | 617 | reproved |
| HoTT.Classes.theory.rationals (`Q+`: `Qpos`, `Qpos_plus`, `pos_eq`, `Qpos_isset`, `Qpos_one`, `Qpos_mult`, `qpos_plus_comm`, `Qpos_plus_assoc`, `pos_split2`, `pos_split3`, `Qpos_meet`, the join as `qpos_max`, `Qpos_lt_min` (subsuming `Qpos_le_lt_min`), `Qpos_diff`, `Qpos_diff_pr`; `pos_unconjugate`, since 2026-10-22; with the original `qpos_recip_succ`, 2026-10-22) | `theories/Numbers/QPos.v` | 617 | reproved |
| HoTT.Classes.implementations.field_of_fractions (module Frac: the fraction record, its equivalence, the operations and their respect proofs) | `theories/Numbers/Rationals.v` | 560 | reproved |
| HoTT.Classes.implementations.field_of_fractions (FracField) | `theories/Numbers/RationalsField.v` | 560 | reproved |
| HoTT.Classes.implementations.field_of_fractions (module Frac ring laws, FracField `F_ring`) | `theories/Numbers/RationalsRing.v` | 560 | reproved |
| HoTT.Spaces.No.Addition (lines 154–276) | `theories/Numbers/SurrealAddition.v` | 116 | mechanical |
| HoTT.Spaces.No.Addition (lines 278–383) | `theories/Numbers/SurrealAdditionLaws.v` | 95 | mechanical |
| HoTT.Spaces.No.Negation | `theories/Numbers/SurrealNegation.v` | 58 | mechanical |
| HoTT.Spaces.No.Addition (lines 1–152) | `theories/Numbers/SurrealPlusInner.v` | 138 | mechanical |
| HoTT.Sets.GCHtoAC (Cantor to Cantor_injects_injects) | `theories/OrderTheory/CantorVariants.v` | 315 | reproved |
| HoTT.Spaces.Card (lines 1–147: Card to preorder_card) | `theories/OrderTheory/Cardinal.v` | 113 | adapted |
| HoTT.Sets.GCHtoAC (path_sum_prod to path_infinite_power) | `theories/OrderTheory/CardinalEquivalences.v` | 315 | reproved |
| HoTT.Sets.AC | `theories/OrderTheory/Choice.v` | 49 | reproved |
| HoTT.Sets.GCH | `theories/OrderTheory/GCH.v` | 133 | reproved |
| HoTT.Sets.GCHtoAC (powfix, InjectsInto_sum, Sierpinski_step, GCH_injects', GCH_injects, GCH_AC) | `theories/OrderTheory/GCHtoAC.v` | 315 | reproved |
| HoTT.Sets.Hartogs (hartogs_number' to hartogs_number_no_injection) | `theories/OrderTheory/Hartogs.v` | 273 | reproved |
| HoTT.Sets.Ordinals (initial_segment, in_, out, initial_segment_property, is_simulation_out, isinjective_initial_segment, equiv_initial_segment_simulation, path_initial_segment_simulation) | `theories/OrderTheory/InitialSegment.v` | 840 | reproved |
| HoTT.Spaces.Card (lines 148–194: Injection to infinite) | `theories/OrderTheory/Injection.v` | 35 | adapted |
| HoTT.Sets.Ordinals (Extensional, IsOrdinal, Ordinal, Isomorphism and its groupoid laws, equiv_path_Ordinal, path_Ordinal) | `theories/OrderTheory/Ordinal.v` | 840 | reproved |
| HoTT.Sets.Ordinals (Section Image, limit, le_on_Ordinal, limit_is_upper_bound) | `theories/OrderTheory/OrdinalLimit.v` | 840 | reproved |
| HoTT.Sets.Ordinals (lt_Ordinal, is_mere_relation_lt_on_Ordinal, bound, bound_property, isembedding_initial_segment, Ordinal_is_ordinal, isomorphism_to_initial_segment, ordinal_initial) | `theories/OrderTheory/OrdinalOfOrdinals.v` | 840 | reproved |
| HoTT.Sets.Ordinals (successor, lt_successor) | `theories/OrderTheory/OrdinalSuccessor.v` | 840 | adapted |
| HoTT.Sets.Ordinals (trichotomy_ordinal, ordinal_has_minimal_hsolutions) | `theories/OrderTheory/OrdinalTrichotomy.v` | 840 | reproved |
| HoTT.Sets.Hartogs (power_inj, injective_power_inj, power_morph, injective_power_morph, le_Cardinal_lt_Ordinal); HoTT.Sets.Ordinals (resize_ordinal, resize_ordinal_iso) | `theories/OrderTheory/PowerResizing.v` | 273 | reproved |
| HoTT.Sets.Powers | `theories/OrderTheory/PowerSets.v` | 67 | reproved |
| HoTT.Sets.Hartogs (proper_subtype_inclusion, subtype_as_type', the isomorphism inside hartogs_number'_injection) | `theories/OrderTheory/SegmentImages.v` | 273 | reproved |
| HoTT.Sets.Ordinals (IsSimulation, isinjective_simulation, simulation_is_minimal, path_simulation, is_simulation_isomorphism, ishprop_Isomorphism, ishset_Ordinal, isordinal_simulation) | `theories/OrderTheory/Simulation.v` | 840 | reproved |
| HoTT.Sets.Ordinals (Accessible, WellFounded, irreflexive_ordinal_relation) | `theories/OrderTheory/WellFounded.v` | 840 | reproved |
| HoTT.Algebra.AbSES.BaerSum (`ishspace_abses`, `is0bifunctor_abses`, `is1bifunctor_abses`) | `theories/SyntheticHomotopy/AbSESHSpace.v` | 23 | adapted |
| HoTT.Homotopy.InjectiveTypes.InjectiveTypes (lines 134–296: alg_uuinj_alg_usu_inj, IsAlgebraicFlabbyType, cconst_is_const_cond, alg_flab_alg_inj, alg_inj_alg_flab, resize_alg_inj, alg_flab_Type_sigma, alg_flab_Type_forall, section AssumePropResizing, alg_inj_retract_power_universe) | `theories/SyntheticHomotopy/AlgebraicFlabby.v` | 382 | adapted |
| HoTT.Spaces.BAut.Bool (lines 1–208) | `theories/SyntheticHomotopy/BAutBool.v` | 181 | mechanical |
| HoTT.Spaces.BAut.Bool (lines 369–443) | `theories/SyntheticHomotopy/BAutBoolAut.v` | 64 | mechanical |
| HoTT.Spaces.BAut.Bool.IncoherentIdempotent | `theories/SyntheticHomotopy/BAutBoolIncoherent.v` | 45 | adapted |
| HoTT.Spaces.BAut.Bool (lines 209–368) | `theories/SyntheticHomotopy/BAutBoolPairing.v` | 147 | mechanical |
| HoTT.Spaces.BAut.Cantor | `theories/SyntheticHomotopy/BAutCantor.v` | 164 | mechanical |
| HoTT.Homotopy.BlakersMassey (lines 525–end: blakers_massey_connected_paths, blakers_massey, blakers_massey', blakers_massey_total_map, blakers_massey_po, blakers_massey_po', freudenthal) | `theories/SyntheticHomotopy/BlakersMassey.v` | 101 | mechanical |
| HoTT.Homotopy.BlakersMassey (lines 1–524: transport_singleton, section GBM: frobnicate, the codes, codeglue, bm_code, center_code, contraction_code, contr_code_inhab) | `theories/SyntheticHomotopy/BlakersMasseyGBM.v` | 439 | mechanical |
| HoTT.Homotopy.Bouquet (Bouquet, isconnected_bouquet, natequiv_pi1bouquet_rec, equiv_pi1bouquet_rec, is1natural_equiv_pi1bouquet_rec, pi1bouquet_incl, isfreegroupon_pi1bouquet), HoTT.Pointed.pSusp (loop_susp_adjoint, at a pointified type), HoTT.Pointed.Core (equiv_pointify_map) | `theories/SyntheticHomotopy/Bouquet.v` | 89 | reproved |
| HoTT.Homotopy.CayleyDickson (lines 1–156: CayleyDicksonSpheroid, cds_factorneg_l, cds_conj_right_inv, conjugate_susp, negate_susp, swapop_conjugate_susp, involutive_conjugate_susp, involutive_negate_susp, CayleyDicksonImaginaroid, cds_susp_cdi) | `theories/SyntheticHomotopy/CayleyDickson.v` | 127 | reproved |
| HoTT.Homotopy.CayleyDickson (lines 157–288, section ImaginaroidHSpace: lemma1 to lemma4, cd_op, cd_op_left_identity, cd_op_right_identity, hspace_cdi_susp_assoc) | `theories/SyntheticHomotopy/CayleyDicksonJoin.v` | 116 | adapted |
| HoTT.Homotopy.ClassifyingSpace.Core (ClassifyingSpace, bbase, bloop, bloop_pp, ClassifyingSpace_rec, ClassifyingSpace_rec_beta_bloop, ClassifyingSpace_ind_hset, ClassifyingSpace_ind_hprop, isconnected_classifyingspace, pClassifyingSpace, bloop_id, bloop_inv) | `theories/SyntheticHomotopy/ClassifyingSpace.v` | 773 | reproved |
| HoTT.Homotopy.ClassifyingSpace.Core (bloop_natural, pbloop_natural, isconnmap_fmap_pclassifyingspace, natequiv_bg_pi1_adjoint, equiv_bg_pi1_adjoint, natequiv_map_bg, equiv_map_bg), HoTT.Homotopy.HomotopyGroup (grp_iso_pi_Tr), HoTT.Pointed.pTrunc (pequiv_ptr_rec), HoTT.Pointed.pEquiv (pequiv_pequiv_precompose) | `theories/SyntheticHomotopy/ClassifyingSpaceAdjoint.v` | 773 | reproved |
| HoTT.Homotopy.ClassifyingSpace.Core (pClassifyingSpace_rec, pClassifyingSpace_rec_beta_bloop, ClassifyingSpace_rec_homotopy, is0functor_pclassifyingspace, ap_fmap_b_beta_bloop, bloop_natural, is1functor_pclassifyingspace) | `theories/SyntheticHomotopy/ClassifyingSpaceFunctor.v` | 773 | reproved |
| HoTT.Homotopy.ClassifyingSpace.Core (section HSpace_bg, lines 738–773: bg_mul, bg_mul_left_id, bg_mul_right_id, ishspace_bg; not bg_mul_symm) | `theories/SyntheticHomotopy/ClassifyingSpaceHSpace.v` | 29 | reproved |
| HoTT.Homotopy.ClassifyingSpace.Core (isequiv_fmap_pclassifyingspace, equiv_grp_homo_pmap_bg, pequiv_pclassifyingspace_pi1, contr_pclassifyingspace) | `theories/SyntheticHomotopy/ClassifyingSpaceHom.v` | 773 | reproved |
| HoTT.Homotopy.ClassifyingSpace.Core (section EncodeDecode: codes, encode, codes_transport, decode, decode_encode, isequiv_bloop, equiv_g_loops_bg, grp_iso_g_pi1_bg) | `theories/SyntheticHomotopy/ClassifyingSpaceLoops.v` | 773 | reproved |
| HoTT.Homotopy.ClassifyingSpace.Maps (groupreps, groupreps_to_pi0_map_bg, isemb_groupreps_to_pi0_map_bg as injectivity, issurj_pointed_fun_conn inlined, issurj_groupreps_to_pi0_map_bg, isequiv_groupreps_to_pi0_map_bg, equiv_groupreps_to_pi0_map_bg), HoTT.Algebra.Groups.Group (conj_grp_homo) | `theories/SyntheticHomotopy/ClassifyingSpaceMaps.v` | 241 | reproved |
| HoTT.Homotopy.ClassifyingSpace.Maps (lines 219–243: pi0_map_bg_groupreps_pi1, pi1_map_bg_groupreps_pi1) | `theories/SyntheticHomotopy/ClassifyingSpaceMapsAdjoint.v` | 241 | reproved |
| HoTT.Homotopy.ClassifyingSpace.Maps (b_centralizer_grp_image_to_map_bg, centralizer_grp_image_to_loops_map_bg, centralizer_grp_image_to_pi1_map_bg, pi1_map_bg_to_centralizer_group_image, isequiv_pi1_map_bg_to_centralizer_group_image, equiv_pi1_map_bg_to_centralizer_group_image) | `theories/SyntheticHomotopy/ClassifyingSpaceMapsPi1.v` | 241 | reproved |
| HoTT.Homotopy.ClassifyingSpace.Core (ClassifyingSpace_rec_forall, ClassifyingSpace_rec2, ClassifyingSpace_rec2_beta_bloop1_bbase, fmap11_B, fmap11_B_bbase, fmap11_B_bbase'), HoTT.Homotopy.ClassifyingSpace.Maps (idmap_fmap_grp_conj) | `theories/SyntheticHomotopy/ClassifyingSpaceRec2.v` | 773 | reproved |
| HoTT.Modalities.Closed | `theories/SyntheticHomotopy/ClosedModality.v` | 92 | mechanical |
| HoTT.Diagrams.Cocone (lines 1–90: Cocone, path_cocone, cocone_postcompose, UniversalCocone) | `theories/SyntheticHomotopy/Cocone.v` | 258 | adapted |
| HoTT.Diagrams.Cocone (lines 93–258: section FunctorialityCocone) | `theories/SyntheticHomotopy/CoconeFunctor.v` | 258 | adapted |
| HoTT.Colimits.CoeqUnivProp (lines 1–117: section UnivProp, Coeq_ind_type, Coeq_ind_data and its displayed 0-groupoid, Coeq_ind_inv, issurjinj_Coeq_ind_inv, equiv_0gpd_Coeq_ind) | `theories/SyntheticHomotopy/CoeqUnivProp.v` | 204 | adapted |
| HoTT.Colimits.CoeqUnivProp (lines 119–228: section UnivPropNat, functor_Coeq_ind_data, functor_Coeq_ind_type, their 0-functors, Coeq_ind_inv_nat) | `theories/SyntheticHomotopy/CoeqUnivPropNat.v` | 100 | adapted |
| HoTT.Homotopy.Cofiber (lines 61–162: functor_cofiber, functor_cofiber_homotopy, functor_cofiber_idmap, functor_cofiber_compose, isconnected_cofiber, fiber_to_path_cofiber, isconnected_fiber_to_cofiber, isconnmap_isconnected_cofiber) | `theories/SyntheticHomotopy/CofiberConnectivity.v` | 90 | mechanical |
| HoTT.Idempotents (lines 668–845: retract_retractof_qidem, splitting_retractof_isqidem, Splitting_PreIdempotent, IsIdempotent, Idempotent, equiv_idempotent_retractof, contr_splitting_preidem_idmap) | `theories/SyntheticHomotopy/CoherentIdempotent.v` | 852 | adapted |
| HoTT.Colimits.Colimit (lines 1–200: IsColimit, Colimit, colim, colimp, Colimit_ind, Colimit_rec and their computation on colimp, Colimit_rec_homotopy, equiv_colimit_rec, iscolimit_colimit) | `theories/SyntheticHomotopy/Colimit.v` | 368 | adapted |
| HoTT.Colimits.Colimit_Coequalizer | `theories/SyntheticHomotopy/ColimitCoequalizer.v` | 72 | adapted |
| HoTT.Colimits.Colimit (lines 201–280: functor_Colimit_half, functor_Colimit, their homotopies and composition) | `theories/SyntheticHomotopy/ColimitConcreteFunctor.v` | 368 | adapted |
| HoTT.Colimits.Colimit_Flattening (lines 81–233: cocone_extends, cocone_isretr, cocone_issect, unicocone_cocone_E', flattening_lemma) | `theories/SyntheticHomotopy/ColimitFlattening.v` | 209 | adapted |
| HoTT.Colimits.Colimit_Flattening (lines 1–79: E', transport_E', transport_E'_V, transport_E'_V_E', cocone_E') | `theories/SyntheticHomotopy/ColimitFlatteningFamily.v` | 209 | adapted |
| HoTT.Colimits.Colimit (lines 282–425: section FunctorialityColimit, colimit_unicity, colimit_adjoint) | `theories/SyntheticHomotopy/ColimitFunctor.v` | 368 | adapted |
| HoTT.Colimits.Colimit_Pushout (lines 1–151: Build_span_cocone, PO, PO_ind, PO_rec and their computation on popp, PO_of_equiv) | `theories/SyntheticHomotopy/ColimitPushout.v` | 203 | adapted |
| HoTT.Colimits.Colimit_Pushout (lines 152–234: is_PO_pushout, equiv_pushout_PO, Pushout_rec_PO_rec) | `theories/SyntheticHomotopy/ColimitPushoutEquiv.v` | 203 | adapted |
| HoTT.Colimits.Colimit_Pushout_Flattening | `theories/SyntheticHomotopy/ColimitPushoutFlattening.v` | 70 | adapted |
| HoTT.Colimits.Colimit_Prod | `theories/SyntheticHomotopy/ColimitSigma.v` | 38 | adapted |
| HoTT.Colimits.Colimit_Sigma | `theories/SyntheticHomotopy/ColimitSigma.v` | 127 | adapted |
| HoTT.Diagrams.Cone (lines 1–95: Cone, path_cone, cone_precompose, UniversalCone) | `theories/SyntheticHomotopy/Cone.v` | 73 | adapted |
| HoTT.Diagrams.Cone (lines 92–246: section FunctorialityCone) | `theories/SyntheticHomotopy/ConeFunctor.v` | 133 | adapted |
| HoTT.Homotopy.ExactSequence (lines 444–617: square_pfib_pequiv_cxfib, connect_fiberseq, connecting_map, isexact_connect_R, connecting_map_family, pequiv_pfiber_cxfib_taut, connecting_map_natural_functor, connecting_map_natural, connecting_map_cxfib, connecting_map_pfib2, pfiber2_loops_pfib2) | `theories/SyntheticHomotopy/ConnectingMap.v` | 161 | adapted |
| HoTT.Diagrams.ConstantDiagram | `theories/SyntheticHomotopy/ConstantDiagram.v` | 71 | adapted |
| HoTT.Modalities.CoreflectiveSubuniverse | `theories/SyntheticHomotopy/CoreflectiveSubuniverse.v` | 118 | mechanical |
| HoTT.Homotopy.Cover | `theories/SyntheticHomotopy/Cover.v` | 82 | adapted |
| HoTT.Diagrams.DDiagram | `theories/SyntheticHomotopy/DDiagram.v` | 38 | adapted |
| HoTT.Diagrams.Diagram (lines 1–139: Diagram, path_diagram, DiagramMap, DiagramMap_homotopy, path_DiagramMap, diagram_idmap, diagram_comp) | `theories/SyntheticHomotopy/Diagram.v` | 213 | adapted |
| HoTT.Diagrams.Diagram (lines 140–213: diagram_equiv, diagram_equiv_inv, diagram_inv_is_section, diagram_inv_is_retraction, the equivalence-relation instances) | `theories/SyntheticHomotopy/DiagramEquiv.v` | 213 | adapted |
| HoTT.Diagrams.ParallelPair (parallel_pair, the cocone; parallel_pair_graph covered by Combinatorics/Graph's `parallel_pair_graph`) | `theories/SyntheticHomotopy/DiagramShapes.v` | 34 | adapted |
| HoTT.Diagrams.Sequence (Sequence, Build_Sequence, equiv_sequence; sequence_graph covered by Categories/Chain's `nat_graph`) | `theories/SyntheticHomotopy/DiagramShapes.v` | 52 | adapted |
| HoTT.Diagrams.Span | `theories/SyntheticHomotopy/DiagramShapes.v` | 35 | adapted |
| HoTT.Homotopy.EMSpace (lines 1–113: EilenbergMacLane, istrunc_em, isconnected_em, isconnected_em', is0connected_em, pequiv_ptr_loop_psusp', pequiv_loops_em_em, pequiv_loops_em_g, equiv_g_pi_n_em, iscohhspace_em) | `theories/SyntheticHomotopy/EMSpace.v` | 98 | reproved |
| HoTT.Homotopy.EMSpace (lines 248–271 and 384–468: isconnmap_em_fmap, equiv_deloop_em_pmap, equiv_deloop_em_pmap_unfold) | `theories/SyntheticHomotopy/EMSpaceDeloop.v` | 100 | reproved |
| HoTT.Homotopy.EMSpace (lines 115–157 and 227–235: K', is0functor_em, is1functor_em, contr_em_contr; not ispointedfunctor_em) | `theories/SyntheticHomotopy/EMSpaceFunctor.v` | 50 | reproved |
| HoTT.Homotopy.EMSpace (lines 273–327 and 355–380: isequiv_em_fmap, equiv_em_fmap, path_em_pmap_pi, path_pmap_pi_connected) | `theories/SyntheticHomotopy/EMSpaceMaps.v` | 79 | reproved |
| HoTT.Homotopy.EMSpace (lines 159–225: loops_em_em_ptr_unit, em_fmap_loops_natural, equiv_g_pi_n_em_succ, pi_em_fmap) | `theories/SyntheticHomotopy/EMSpaceNatural.v` | 63 | reproved |
| HoTT.Homotopy.EMSpace (lines 329–353: pequiv_em_connected_truncated) | `theories/SyntheticHomotopy/EMSpaceUnique.v` | 25 | reproved |
| HoTT.Homotopy.Syllepsis (lines 282–440: eh_p_pp_gen, eh_p_pp, eh_pp_p_gen, eh_pp_p) | `theories/SyntheticHomotopy/EckmannHiltonConcat.v` | 156 | adapted |
| HoTT.Homotopy.Syllepsis (lines 164–281: ehlnat, ehrnat, ehlnat_1p, ehrnat_p1, whiskerL_pp, whiskerR_pp, ulnat_pp, urnat_pp, ehlnat_pp, ehrnat_pp, wlrnat_p_pp, wlrnat_pp_p, wlrnat_V) | `theories/SyntheticHomotopy/EckmannHiltonNatural.v` | 103 | adapted |
| HoTT.Homotopy.Syllepsis (lines 1–162: concat_square_vert, concat_square_hor, rlucancel_inv, equiv_path_ind_rlucancel, equiv_path_ind_lrucancel, the unit cancellations against squares, ulnat, urnat, wlrnat, eh, eh_1p, eh_p1) | `theories/SyntheticHomotopy/EckmannHiltonSquares.v` | 136 | adapted |
| HoTT.Homotopy.EncodeDecode | `theories/SyntheticHomotopy/EncodeDecode.v` | 59 | adapted |
| HoTT.Limits.Equalizer | `theories/SyntheticHomotopy/Equalizer.v` | 32 | adapted |
| HoTT.EquivGroupoids | `theories/SyntheticHomotopy/EquivGroupoid.v` | 222 | adapted |
| HoTT.Homotopy.EvaluationFibration | `theories/SyntheticHomotopy/EvaluationFibration.v` | 17 | adapted |
| HoTT.Homotopy.ExactSequence (lines 1–134: IsComplex, cxfib, pfib_cxfib, iscomplex_ptr, iscomplex_loops, iscomplex_iterated_loops, iscomplex_homotopic_i, iscomplex_homotopic_f, iscomplex_cancelL, iscomplex_equiv_i, iscomplex_equiv_fiber, iscomplex_trivial, ishprop_iscomplex_hset) | `theories/SyntheticHomotopy/ExactComplex.v` | 117 | adapted |
| HoTT.Homotopy.ExactSequence (lines 135–320: IsExact, issig_isexact, ishprop_isexact_hset, isexact_preimage, isexact_preimage_hfiber, isconnmap_O_isexact_base_contr, isexact_homotopic_i, isexact_homotopic_f, isexact_equiv_i, moveL_isexact_equiv, isexact_equiv_fiber, isexact_square_if, isequiv_cxfib, equiv_cxfib, equiv_cxfib_beta, isexact_purely_O) | `theories/SyntheticHomotopy/ExactSequence.v` | 168 | mechanical |
| HoTT.Homotopy.Wedge (lines 203–275: FamilyWedge, fwedge_in', fwedge_in, fwedge_rec, hasallcoproducts_ptype, fwedge_incl) | `theories/SyntheticHomotopy/FamilyWedge.v` | 67 | adapted |
| HoTT.Colimits.Sequential (lines 266–370: FibSequence, sig_seq, fib_seq_to_seq, equiv_fib_seq_to_seq, fib_seq_to_type_fam, seq_colim_sum_to_sum_seq_colim) | `theories/SyntheticHomotopy/FibSequence.v` | 91 | adapted |
| HoTT.Homotopy.ExactSequence (lines 321–443: iscomplex_pfib, isexact_pfib, cxfib_pfib, FiberSeq, i_fiberseq, isexact_purely_fiberseq, pequiv_cxfib, fiberseq_isexact_purely, fiberseq_loops, isexact_loops, isexact_iterated_loops, isexact_ptr, isexact_ptr_purely) | `theories/SyntheticHomotopy/FiberSequence.v` | 110 | adapted |
| HoTT.Modalities.Fracture (lines 156–212) | `theories/SyntheticHomotopy/FractureOpenClosed.v` | 51 | mechanical |
| HoTT.Modalities.Fracture (lines 1–155) | `theories/SyntheticHomotopy/FractureTheorem.v` | 130 | mechanical |
| HoTT.HIT.FreeIntQuotient | `theories/SyntheticHomotopy/FreeIntQuotient.v` | 91 | mechanical |
| HoTT.Functorish | `theories/SyntheticHomotopy/Functorish.v` | 38 | adapted |
| HoTT.Metatheory.IntervalImpliesFunext, HoTT.Metatheory.TruncImpliesFunext | `theories/SyntheticHomotopy/FunextFromInterval.v` | 12, 53 | adapted |
| HoTT.Metatheory.Core, HoTT.Metatheory.FunextVarieties | `theories/SyntheticHomotopy/FunextVarieties.v` | 10, 125 | adapted |
| HoTT.Homotopy.HSpace.Core (lines 1–116: IsHSpace, issig_ishspace, translations, pmap_hspace_left_op, pequiv_hspace_left_op, connected H-spaces, IsHomogeneous, ishspace_homogeneous, ishomogeneous_hspace) | `theories/SyntheticHomotopy/HSpace.v` | 91 | adapted |
| HoTT.Homotopy.HSpace.Coherent | `theories/SyntheticHomotopy/HSpaceCoherent.v` | 39 | adapted |
| HoTT.Homotopy.HSpace.Core (lines 117–193: phomotopy_from_path_arrow, phomotopy_from_homotopy, hspace_phomotopy_from_homotopy, hspace_path_pforall_from_path_arrow, ishspace_equiv_hspace, ishspace_loops) | `theories/SyntheticHomotopy/HSpaceHomotopy.v` | 70 | adapted |
| HoTT.Homotopy.HSpace.Moduli (lines 1–137: path_ishspace_type, equiv_path_ishspace, equiv_iscohhspace_psect, equiv_pmap_hspace, equiv_map_pmap_hspace, pequiv_map_pmap_hspace, hspace_ev_trivialization, equiv_cohhspace_ppmap) | `theories/SyntheticHomotopy/HSpaceModuli.v` | 120 | adapted |
| HoTT.Homotopy.HSpace.Pointwise | `theories/SyntheticHomotopy/HSpacePointwise.v` | 103 | adapted |
| HoTT.Homotopy.HSpaceS1 | `theories/SyntheticHomotopy/HSpaceS1.v` | 104 | adapted |
| HoTT.Homotopy.HSpace.Moduli (lines 138–226: equiv_iscohhspace_ptd_action, iscohhspace_homogeneous, iscoherent_homogeneous, iscohhspace_hspace', iscohhspace_hspace'_beta_mu, iscohhspace_hspace) | `theories/SyntheticHomotopy/HSpaceUpgrade.v` | 83 | adapted |
| HoTT.Homotopy.HomotopyGroup (Pi, pi_succ, ishset_pi, commutative_pi, is0functor_pi, fmap_pi_succ, is1functor_pi without the action of homotopies, pPi) | `theories/SyntheticHomotopy/HomotopyGroup.v` | 465 | reproved |
| HoTT.Homotopy.HomotopyGroup (lines 284–382: isequiv_pi_connmap, grp_iso_pi_connmap, pequiv_pi_Tr, issurj_pi_connmap, contr_pi_succ_istrunc, istrunc_contr_pi, isembedding_pi_psect) | `theories/SyntheticHomotopy/HomotopyGroupConnMap.v` | 85 | reproved |
| HoTT.Homotopy.HomotopyGroup (section PiLES: pi_carrier, pi_connecting_map, pi_les_fn, Pi_les, isexact_pi_fiber, isexact_pi_total, isexact_pi_base) | `theories/SyntheticHomotopy/HomotopyLES.v` | 465 | reproved |
| HoTT.Homotopy.Hopf (lines 1–137: hopf_construction, pequiv_hopf_total_join, transport_hopf_construction, hopf_retraction, freudenthal_hspace', freudenthal_hspace, licata_finster; not isequiv_Pi_connected_hspace, grp_iso_Pi_connected_hspace) | `theories/SyntheticHomotopy/Hopf.v` | 102 | reproved |
| HoTT.Homotopy.Hopf (lines 138–198: pequiv_pfiber_loops_susp_counit_join, conn_map_loop_susp_counit, pequiv_ptr_psusp_loops) | `theories/SyntheticHomotopy/HopfCounit.v` | 58 | reproved |
| HoTT.Modalities.Identity (purely, accmodality_purely) | `theories/SyntheticHomotopy/IdentityModality.v` | 22 | mechanical |
| HoTT.Metatheory.Nat (lines 194–386) | `theories/SyntheticHomotopy/ImpredNat.v` | 173 | adapted |
| HoTT.Metatheory.Nat (lines 458–546) | `theories/SyntheticHomotopy/ImpredNatAdd.v` | 76 | adapted |
| HoTT.Metatheory.Nat (lines 1–193, 387–457) | `theories/SyntheticHomotopy/ImpredNatGraph.v` | 229 | adapted |
| HoTT.Metatheory.Nat (lines 547–760) | `theories/SyntheticHomotopy/ImpredNatOrder.v` | 189 | adapted |
| HoTT.Metatheory.Nat (lines 761–1088) | `theories/SyntheticHomotopy/ImpredNatRec.v` | 305 | adapted |
| HoTT.Metatheory.ImpredicativeTruncation | `theories/SyntheticHomotopy/ImpredicativeTruncation.v` | 101 | adapted |
| HoTT.Homotopy.InjectiveTypes.InjectiveTypes (lines 297–437: inj_alg_inj, inj_merely_alg_inj, inj_retract, merely_retract_inj_embedding, inj_arrow, merely_alg_inj_inj, alg_flab_pointed_lem, decidable_alg_flab_hprop, lem_pointed_types_alg_flab) | `theories/SyntheticHomotopy/InjectiveMerely.v` | 382 | adapted |
| HoTT.Homotopy.InjectiveTypes.InjectiveSigma | `theories/SyntheticHomotopy/InjectiveSigma.v` | 155 | adapted |
| HoTT.Homotopy.InjectiveTypes.InjectiveTypes (lines 1–133: IsInjectiveType, IsAlgebraicInjectiveType, alg_inj_contr, not_alg_inj_empty, alg_inj_Type_sigma, alg_inj_Type_forall, alg_inj_retract, alg_inj_forall, retract_alg_inj_embedding, retract_power_universe_alg_usuinj) | `theories/SyntheticHomotopy/InjectiveTypes.v` | 382 | adapted |
| HoTT.HIT.Interval | `theories/SyntheticHomotopy/Interval.v` | 37 | adapted |
| HoTT.Homotopy.Join.JoinAssoc (lines 149–175, 217–311: trijoin_id_sym, join_assoc, join_join_power, the naturality of trijoin_id_sym and join_assoc, join_associator, join_trianglelaw) | `theories/SyntheticHomotopy/JoinAssoc.v` | 106 | adapted |
| HoTT.Homotopy.Join.Core (lines 1–173: Join, joinl, joinr, jglue, Join_ind and its variants, Join_rec, pjoin, zigzags) | `theories/SyntheticHomotopy/JoinCore.v` | 147 | adapted |
| HoTT.Homotopy.Join.Core (lines 901–998: sections JoinEmpty, JoinPower, Rec2) | `theories/SyntheticHomotopy/JoinEmpty.v` | 82 | adapted |
| HoTT.Homotopy.Join.Core (lines 574–676: section FunctorJoin, functor_join, its laws, equiv_functor_join, the bifunctor instances) | `theories/SyntheticHomotopy/JoinFunctor.v` | 91 | adapted |
| HoTT.Homotopy.Join.JoinAssoc (lines 312–435: trijoinrecdata_id_sym, trijoin_rec_id_sym, hexagon_join_twist_sym, square_join_sym_assoc_twist, hexagon_join_assoc_sym) | `theories/SyntheticHomotopy/JoinHexagon.v` | 118 | adapted |
| HoTT.Homotopy.Join.Core (lines 451–573: join_natsq and its squares, triangles, Diamond, diamond_twist) | `theories/SyntheticHomotopy/JoinPaths.v` | 99 | adapted |
| HoTT.Homotopy.Join.Core (lines 175–294: JoinRecData, join_rec, join_rec_inv, JoinRecPath, join_rec_beta, isinj_join_rec_inv, square_ind and its tactics) | `theories/SyntheticHomotopy/JoinRecData.v` | 96 | adapted |
| HoTT.Homotopy.Join.Core (lines 296–448: the 0-groupoid of JoinRecData, joinrecdata_0gpd_fun, join_rec_inv_natequiv, join_rec_natequiv, join_rec_nat, Join_rec_homotopic, Join_rec_nat) | `theories/SyntheticHomotopy/JoinRecGpd.v` | 134 | adapted |
| HoTT.Homotopy.Join.JoinSusp | `theories/SyntheticHomotopy/JoinSusp.v` | 78 | adapted |
| HoTT.Homotopy.Join.Core (lines 677–820: section JoinSym, joinrecdata_sym_natequiv, equiv_join_sym', join_sym, equiv_join_sym, join_sym_inv, join_sym_nat) | `theories/SyntheticHomotopy/JoinSym.v` | 124 | adapted |
| HoTT.Homotopy.Join.Core (lines 821–900: section JoinTrunc, contr_join, ishprop_join, equiv_into_hprop, equiv_join_hor, isconnected_join) | `theories/SyntheticHomotopy/JoinTrunc.v` | 72 | adapted |
| HoTT.Homotopy.Join.JoinAssoc (lines 1–148, 176–216: trijoinrecdata_twist and its natural equivalence, equiv_trijoin_twist', trijoin_twist, equiv_trijoin_twist, trijoin_rec_trijoin_twist, trijoin_twist_nat) | `theories/SyntheticHomotopy/JoinTwist.v` | 167 | adapted |
| HoTT.Modalities.Lex (lines 207–338) | `theories/SyntheticHomotopy/LexCharacterize.v` | 122 | mechanical |
| HoTT.Modalities.Lex (lines 1–206) | `theories/SyntheticHomotopy/LexModality.v` | 177 | mechanical |
| HoTT.Modalities.Lex (lines 339–445) | `theories/SyntheticHomotopy/LexReflective.v` | 100 | mechanical |
| HoTT.Limits.Limit | `theories/SyntheticHomotopy/Limit.v` | 150 | adapted |
| HoTT.Homotopy.ExactSequence (lines 619–689: LongExactSequence, trunc_les, les_pequiv, loops_carrier, loops_les, Pi_les_pset, classify_fiberseq) | `theories/SyntheticHomotopy/LongExactSequence.v` | 61 | adapted |
| HoTT.Pointed.pSusp (lines 198–end: loop_susp_triangle1, loop_susp_triangle2, loop_susp_adjoint, loop_susp_adjoint_nat_r, loop_susp_adjoint_nat_l, is1natural_loop_susp_adjoint_r, natequiv_loop_susp_adjoint_r) | `theories/SyntheticHomotopy/LoopSuspAdjoint.v` | 98 | adapted |
| HoTT.Pointed.Loops (is0functor_loops, is1functor_loops, is0functor_iterated_loops, is1functor_iterated_loops without its action on homotopies, unfold_iterated_loops', unfold_iterated_fmap_loops) | `theories/SyntheticHomotopy/LoopsFunctor.v` | 465 | reproved |
| HoTT.Modalities.Meet (lines 1–148) | `theories/SyntheticHomotopy/ModalityMeet.v` | 112 | mechanical |
| HoTT.Modalities.Meet (lines 149–341) | `theories/SyntheticHomotopy/ModalityMeetLex.v` | 177 | mechanical |
| HoTT.Modalities.Notnot | `theories/SyntheticHomotopy/NotNotModality.v` | 25 | mechanical |
| HoTT.Modalities.Nullification | `theories/SyntheticHomotopy/Nullification.v` | 73 | mechanical |
| HoTT.Modalities.Open | `theories/SyntheticHomotopy/OpenModality.v` | 75 | mechanical |
| HoTT.Homotopy.HomotopyGroup (Pi1, is0functor_pi1, is1functor_pi1 without the action of homotopies) | `theories/SyntheticHomotopy/Pi1.v` | 465 | reproved |
| HoTT.Homotopy.PiSpheres (section Pi1S1: pi1_circle, pi1_s1; from section Pi3S2: contr_pi_succ_succ_psphere_1) | `theories/SyntheticHomotopy/PiSpheres.v` | 143 | reproved |
| HoTT.Homotopy.Hopf (lines 79–101: isequiv_Pi_connected_hspace, grp_iso_Pi_connected_hspace) and HoTT.Homotopy.PiSpheres (sections Pi2S2 to Pi3S2, lines 50–143: pi2_s2, pin_sn, hopf_pr1, fiberseq_hopf, pequiv_hopf_total_s3, grp_iso_pi_s2_s3, pi3_s2) | `theories/SyntheticHomotopy/PiSpheresHopf.v` | 93 | reproved |
| HoTT.Pointed.pFiber (lines 20–58, 122–end: pfiber_fmap_loops, pr1_pfiber_fmap_loops, pfiber_fmap_iterated_loops, pfiber2_fmap_loops, pfiber2_loops_natural_functor, pfiber2_loops_natural) | `theories/SyntheticHomotopy/PointedFiberLoops.v` | 101 | adapted |
| HoTT.Pointed.pSect | `theories/SyntheticHomotopy/PointedSection.v` | 54 | adapted |
| HoTT.Pointed.pSusp (lines 1–197: ispointed_susp, ispointed_path_susp, ispointed_path_susp', psusp, is0functor_psusp, is1functor_psusp, Book_Loop_Susp_Adjunction.loop_susp_adjoint, loop_susp_unit, conn_map_loop_susp_unit, pequiv_ptr_loop_psusp, loop_susp_unit_natural, loop_susp_counit, loop_susp_counit_natural) | `theories/SyntheticHomotopy/PointedSusp.v` | 176 | adapted |
| HoTT.Pointed.pTrunc (lines 102–159: ptr_loops, ptr_iterated_loops, ptr_loops_eq, path_Tr_commutes, ptr_loops_commutes, pequiv_ptr_prod) | `theories/SyntheticHomotopy/PointedTruncLoops.v` | 53 | adapted |
| HoTT.Idempotents (lines 134–249: retract_idem, Splitting, IsPreIdempotent, PreIdempotent, split_preidem_set, split_preidem_wconst, split_preidem_splitsupp, splitsupp_split_isemb) | `theories/SyntheticHomotopy/PreIdempotent.v` | 852 | adapted |
| HoTT.Metatheory.PropTrunc | `theories/SyntheticHomotopy/PropTruncColimit.v` | 52 | adapted |
| HoTT.Idempotents (lines 251–349: IsQuasiIdempotent, isqidem_homotopic, QuasiIdempotent, qidem_retract, isqidem_split) | `theories/SyntheticHomotopy/QuasiIdempotent.v` | 852 | adapted |
| HoTT.Colimits.Quotient.Choice (lines 1–168: HasQuotientChoice, equiv_has_tr0_choice_has_quotient_choice) | `theories/SyntheticHomotopy/QuotientChoice.v` | 145 | adapted |
| HoTT.Colimits.Quotient.Choice (lines 170–325: choose_quotient_ind, choose_quotient_rec and their computation rules) | `theories/SyntheticHomotopy/QuotientChoiceInd.v` | 137 | adapted |
| HoTT.Equiv.Relational | `theories/SyntheticHomotopy/RelEquiv.v` | 64 | adapted |
| HoTT.Idempotents (lines 1–132: RetractOf, retractof_equiv, retractof_hfiber, PathRetractOf, equiv_path_retractof) | `theories/SyntheticHomotopy/Retract.v` | 852 | adapted |
| HoTT.Modalities.Separated (lines 150–213) | `theories/SyntheticHomotopy/SeparatedReflection.v` | 57 | mechanical |
| HoTT.Modalities.Separated (lines 1–149) | `theories/SyntheticHomotopy/SeparatedTypes.v` | 127 | mechanical |
| HoTT.Colimits.Sequential (lines 1–123, 247–264: equiv_colim_seq_rec, contr_colim_seq_into_prop, shifts of points, seq_colimit_uniq, contr_colim_contr_seq) | `theories/SyntheticHomotopy/SequentialColimit.v` | 124 | adapted |
| HoTT.Colimits.Sequential (lines 579–631: path_seq, equiv_path_colim_zero, equiv_path_colim, trunc_seq_colim) | `theories/SyntheticHomotopy/SequentialPaths.v` | 49 | adapted |
| HoTT.Colimits.Sequential (lines 125–245: succ_seq, shift_seq, their colimits' equivalences) | `theories/SyntheticHomotopy/SequentialShift.v` | 107 | adapted |
| HoTT.Colimits.Sequential (lines 371–578: seq_colim_sum_ind, seq_colim_sum_rec, seq_colimit_sum_uniq, equiv_seq_colim_sum_to_sum_seq_colim) | `theories/SyntheticHomotopy/SequentialSigma.v` | 179 | adapted |
| HoTT.HIT.SetCone | `theories/SyntheticHomotopy/SetCone.v` | 10 | mechanical |
| HoTT.HIT.epi | `theories/SyntheticHomotopy/SetEpi.v` | 174 | mechanical |
| HoTT.HIT.iso | `theories/SyntheticHomotopy/SetIso.v` | 35 | mechanical |
| HoTT.Homotopy.Smash (lines 1–218: Smash, its glue paths, Smash_ind, Smash_rec and their computation rules) | `theories/SyntheticHomotopy/Smash.v` | 184 | adapted |
| HoTT.Homotopy.Smash (lines 220–372: Smash_ind_FlFr, Smash_ind_FFlr, functor_smash and its laws, is0bifunctor_smash, is1bifunctor_smash) | `theories/SyntheticHomotopy/SmashFunctor.v` | 143 | adapted |
| HoTT.Homotopy.Smash (lines 373–439: pswap, pswap_pswap, pequiv_pswap, pswap_natural) | `theories/SyntheticHomotopy/SmashSym.v` | 63 | adapted |
| HoTT.Spectra.Spectrum | `theories/SyntheticHomotopy/Spectrum.v` | 28 | mechanical |
| HoTT.Spaces.Spheres (lines 63–73, 294–end: pmap_from_bool, pmap_from_psphere_iterated_loops) | `theories/SyntheticHomotopy/SphereLoops.v` | 20 | mechanical |
| HoTT.Spaces.Spheres (lines 120–244: S2_to_TwoSphere, TwoSphere_to_S2, issect_TwoSphere_to_S2, issect_S2_to_TwoSphere, equiv_S2_TwoSphere) | `theories/SyntheticHomotopy/SphereTwo.v` | 114 | mechanical |
| HoTT.Spaces.Spheres (lines 1–62, 74–119, 245–293: Sphere, psphere, S0_to_Bool, Bool_to_S0, equiv_S0_Bool, ispointed_bool, pBool, pequiv_S0_Bool, S1_to_Circle, Circle_to_S1, equiv_S1_Circle, pequiv_S1_Circle, istrunc_s0, istrunc_s1, isconnected_sn, allnullhomot_trunc, istrunc_allnullhomot) | `theories/SyntheticHomotopy/Spheres.v` | 128 | mechanical |
| HoTT.Idempotents (lines 351–514: split_idem, path_split_idem, split_idem_issect, split_idem_retract, split_idem_split, split_idem_preidem) | `theories/SyntheticHomotopy/SplitIdempotent.v` | 852 | adapted |
| HoTT.Idempotents (lines 516–666: equiv_split_idem_retract and its laws on the retraction, section, retract homotopy and splitting) | `theories/SyntheticHomotopy/SplitRetract.v` | 852 | adapted |
| HoTT.Homotopy.SuccessorStructure (lines 1–110: SuccStr, NatSucc, BinIntSucc, StratifiedType, stratified_succ, Stratified, ss_add, ss_add_succ, ss_add_sum, ssFam, ssForall, ssfam_const, ssfam_sshomotopy, ssHomotopy) | `theories/SyntheticHomotopy/SuccessorStructure.v` | 79 | mechanical |
| HoTT.Homotopy.SuccessorStructure (lines 111–end: isgraph_ss, isgraph_ssforall, is2graph_ssforall, is2graph_ss, is3graph_ss, is01cat_ss, is01cat_ssforall, is0gpd_ssforall, is1cat_ss; the Ltac sselim) | `theories/SyntheticHomotopy/SuccessorWild.v` | 137 | adapted |
| HoTT.Homotopy.Suspension (lines 451–539: extension_iff_functor_susp, extendable_iff_functor_susp, ooextendable_iff_functor_susp) | `theories/SyntheticHomotopy/SuspensionExtendable.v` | 83 | adapted |
| HoTT.Homotopy.Suspension (lines 192–270, 540–588: functor_susp, functor_susp_beta_merid, functor_susp_compose, functor_susp_idmap, functor2_susp, equiv_Susp_rec, nullhomot_susp_from_paths, nullhomot_paths_from_susp, contr_susp, isconnected_susp; not is0functor_susp, is1functor_susp) | `theories/SyntheticHomotopy/SuspensionFunctor.v` | 106 | mechanical |
| HoTT.Homotopy.Suspension (lines 589–end: susp_neg, susp_neg_inv, isequiv_susp_neg, equiv_susp_neg, susp_neg_stable, susp_neg_natural) | `theories/SyntheticHomotopy/SuspensionNeg.v` | 65 | mechanical |
| HoTT.Homotopy.Suspension (lines 271–336: section UnivProp, Susp_ind_type, Susp_ind_data', Susp_ind_data, Susp_ind_inv, its 0-functor, issurjinj_Susp_ind_inv; equiv_0gpd_Susp_ind new) | `theories/SyntheticHomotopy/SuspensionUnivProp.v` | 57 | adapted |
| HoTT.Homotopy.Suspension (lines 337–450: section UnivPropNat to Susp_ind_inv_nat, Susp_ind_data'', functor_Susp_ind_data'', equiv_Susp_ind_data', functor_Susp_ind_data', functor_Susp_ind_data, functor_Susp_ind_type, their 0-functors) | `theories/SyntheticHomotopy/SuspensionUnivPropNat.v` | 98 | mechanical |
| HoTT.Homotopy.Syllepsis (lines 442–528: eh_V_gen, eh_V) | `theories/SyntheticHomotopy/Syllepsis.v` | 83 | adapted |
| HoTT.Homotopy.Syllepsis (lines 726–1026: generalize_goal, equiv_helper, equiv_path_ind_moveL_Mp, eh_V_p_pp_gen, eh_V_p_pp; with concat_pp_p_p_pp, lines 201–205) | `theories/SyntheticHomotopy/SyllepsisConcat.v` | 261 | adapted |
| HoTT.Homotopy.Syllepsis (lines 529–724: Ehrnat_p1_pp, ehrnat_p1_pp, Wlrnat_V_p_pp, wlrnat_V_p_pp) | `theories/SyntheticHomotopy/SyllepsisNatConcat.v` | 192 | adapted |
| HoTT.Modalities.Topological | `theories/SyntheticHomotopy/TopologicalModality.v` | 129 | mechanical |
| HoTT.Spaces.Torus.TorusEquivCircles | `theories/SyntheticHomotopy/TorusCircles.v` | 165 | mechanical |
| HoTT.Spaces.Torus.TorusHomotopy | `theories/SyntheticHomotopy/TorusHomotopy.v` | 53 | adapted |
| HoTT.Homotopy.Join.TriJoin (lines 717–834: trijoinrecdata_tricomp, functor_trijoin, its laws, equiv_functor_trijoin) | `theories/SyntheticHomotopy/TriJoinFunctor.v` | 104 | adapted |
| HoTT.Homotopy.Join.TriJoin (lines 835–889: functor_join_join_rec, functor_trijoin_as_functor_join) | `theories/SyntheticHomotopy/TriJoinFunctorJoin.v` | 51 | adapted |
| HoTT.Homotopy.Join.TriJoin (lines 1–146: TriJoin and its constructors, ap_triangle, ap_trijoin and its transport and inverse forms, trijoin_ind) | `theories/SyntheticHomotopy/TriJoinInd.v` | 128 | adapted |
| HoTT.Homotopy.Join.TriJoin (lines 395–533: triangle_ind, isinj_trijoin_rec_inv, prism_ind and the tactics) | `theories/SyntheticHomotopy/TriJoinPrism.v` | 126 | adapted |
| HoTT.Homotopy.Join.TriJoin (lines 147–257: TriJoinRecData, trijoin_rec and its beta rules, trijoinrecdata_fun, trijoinrecdata_trijoin, trijoin_rec_inv) | `theories/SyntheticHomotopy/TriJoinRec.v` | 98 | adapted |
| HoTT.Homotopy.Join.TriJoin (lines 534–650: the 0-groupoid of TriJoinRecData, its 1-functor to 0-groupoids, trijoinrecdata_0gpd_fun) | `theories/SyntheticHomotopy/TriJoinRecGpd.v` | 106 | adapted |
| HoTT.Homotopy.Join.TriJoin (lines 651–716: trijoin_rec_inv_natequiv, trijoin_rec_natequiv, trijoin_rec_nat, issect_trijoin_rec_inv, moveR_trijoin_rec) | `theories/SyntheticHomotopy/TriJoinRecNat.v` | 57 | adapted |
| HoTT.Homotopy.Join.TriJoin (lines 258–394: prism, prism_id, TriJoinRecPath, TriJoinRecData', TriJoinRecPath', bundling, trijoin_rec_beta) | `theories/SyntheticHomotopy/TriJoinRecPath.v` | 119 | adapted |
| HoTT.Homotopy.InjectiveTypes.TypeFamKanExt (lines 1–141: LeftKanFam, RightKanFam, isext_leftkanfam, isext_rightkanfam, equiv_leftkanfam, equiv_rightkanfam, MapFam, units and counits) | `theories/SyntheticHomotopy/TypeFamKanExt.v` | 281 | adapted |
| HoTT.Homotopy.InjectiveTypes.TypeFamKanExt (lines 241–326: sections EmbedProofLeft, EmbedProofRight, isembed_leftkanfam_ext, isembed_rightkanfam_ext) | `theories/SyntheticHomotopy/TypeFamKanExtEmbed.v` | 281 | adapted |
| HoTT.Homotopy.InjectiveTypes.TypeFamKanExt (lines 143–239: univ_property_leftkanfam, univ_property_rightkanfam and their contractibility, leftadjoint_leftkanfam, rightadjoint_rightkanfam) | `theories/SyntheticHomotopy/TypeFamKanExtUniv.v` | 281 | adapted |
| HoTT.Metatheory.UnivalenceImpliesFunext | `theories/SyntheticHomotopy/UnivalenceImpliesFunext.v` | 85 | adapted |
| HoTT.Metatheory.UnivalenceVarieties | `theories/SyntheticHomotopy/UnivalenceVarieties.v` | 79 | adapted |
| HoTT.Homotopy.Wedge (lines 1–201: Wedge, wedge_rec, wedge_ind and its variants, wedge_incl, wedge_up, the binary coproduct of pType, the projections) | `theories/SyntheticHomotopy/Wedge.v` | 173 | adapted |
| HoTT.Homotopy.Wedge (lines 389–454: extension_wedge_incl, conn_map_wedge_incl, isconnected_wedge) | `theories/SyntheticHomotopy/WedgeConnected.v` | 63 | adapted |
| HoTT.Homotopy.Wedge (lines 277–387: psusp_pinch, psusp_pinch_beta_merid, wedge_pr1_psusp_pinch, wedge_pr2_psusp_pinch) | `theories/SyntheticHomotopy/WedgePinch.v` | 104 | adapted |
| HoTT.Homotopy.WhiteheadsPrinciple (isequiv_issurj_tr0_isequiv_ap, isequiv_isbij_tr0_isequiv_loops, isequiv_is0connected_isequiv_loops, whiteheads_principle) | `theories/SyntheticHomotopy/WhiteheadsPrinciple.v` | 114 | reproved |
| HoTT.Algebra.AbGroups.TensorProduct | `theories/Tensor/TensorAssoc.v` | 857 | reproved |
| HoTT.Algebra.AbGroups.TensorProduct | `theories/Tensor/TensorFunctor.v` | 857 | reproved |
| HoTT.Algebra.AbGroups.TensorProduct (`ab_tensor_swap_natural`, `ab_tensor_prod_twist_natural`, `rightunitor_ab_tensor_prod` to `pentagon_ab_tensor_prod`) | `theories/Tensor/TensorNatural.v` | 77 | reproved |
| HoTT.Algebra.AbGroups.TensorProduct | `theories/Tensor/TensorProduct.v` | 857 | reproved |
| HoTT.Algebra.AbGroups.TensorProduct | `theories/Tensor/TensorRec.v` | 857 | reproved |
| HoTT.Algebra.AbGroups.TensorProduct | `theories/Tensor/TensorUnit.v` | 857 | reproved |
| HoTT.Algebra.AbGroups.TensorProduct (`IsBiadditive` to `equiv_ab_tensor_prod_rec`) | `theories/Tensor/TensorUniversal.v` | 69 | reproved |
| HoTT.Misc.BarInduction (IsBar to decidablebarinduction_hpropdecidablebarinduction) | `theories/Topology/BarInduction.v` | 328 | adapted |
| HoTT.Misc.BarInduction (decidablebarinduction'_monotone_bar_induction' to decidable_bar_induction_monotone_bar_induction) | `theories/Topology/BarInductionPrefix.v` | 328 | adapted |
| HoTT.Misc.BarInduction (barinduction_empty to LPO_barinduction) | `theories/Topology/BarInductionTypes.v` | 328 | mechanical |
| HoTT.Misc.FanTheorem | `theories/Topology/FanTheorem.v` | 95 | mechanical |
| HoTT.Misc.UStructures; HoTT.Spaces.NatSeq.UStructure (84 lines) | `theories/Topology/UStructure.v` | 80 | adapted |
| HoTT.Misc.CompactTypes (section Uniform_Search) | `theories/Topology/UniformSearch.v` | 434 | adapted |
