# UniMath

- Upstream: <https://github.com/UniMath/UniMath>
- License: the UniMath license (MIT-style: free use and redistribution
  with the notice kept), `LICENSE.md` in the repository, read 2026-10-16;
  kept verbatim in `docs/sources/licenses/UniMath.md`.
- Commit the ports read from: `5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94`
  (the commit the earlier experiment pinned).
- Route: translated by hand from UniMath's Coq into Coq-HoTT vocabulary;
  the header of each file names the UniMath module and author.

| UniMath module | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
| UniMath.Algebra.Free_Monoids_and_Groups (Floris van Doorn) | `theories/Algebra/FreeMonoid.v` | 773 | reproved |
| UniMath.Algebra.GroupAction | `theories/Algebra/GroupAction.v` | 750 | reproved |
| UniMath.CategoryTheory.Abelian | `theories/Categories/Abelian.v` | 1492 | reproved |
| UniMath.CategoryTheory.Abelian | `theories/Categories/AbelianKernel.v` | 1492 | reproved |
| UniMath.CategoryTheory.AbelianPushoutPullback, PseudoElements | `theories/Categories/AbelianPullback.v` | 995 | reproved |
| UniMath.CategoryTheory.Chains.Adamek | `theories/Categories/Adamek.v` | 212 | reproved |
| UniMath.CategoryTheory.Additive, Limits.BinDirectSums | `theories/Categories/Additive.v` | 1518 | reproved |
| UniMath.CategoryTheory.Adjunctions.Core (unit, counit, triangle identities) | `theories/Categories/Adjunction.v` | 1008 | reproved |
| UniMath.CategoryTheory.Limits.BinProducts, BinCoproducts, Categories.HSET.Limits, Colimits (products and sums of sets) | `theories/Categories/BinProduct.v` | 4324 | reproved |
| UniMath.CategoryTheory.Categories.HSET.Structures | `theories/Categories/CartesianClosed.v` | 636 | reproved |
| UniMath.CategoryTheory.Exponentials | `theories/Categories/CartesianClosed.v` | 1207 | reproved |
| UniMath.CategoryTheory.Monoidal.Examples.CartesianMonoidal | `theories/Categories/CartesianMonoidal.v` | 635 | reproved |
| UniMath.CategoryTheory.DisplayedCats.StreetFibration (is_cartesian_sfib, cartesian_factorization_sfib, z_iso_is_cartesian_sfib, comp_is_cartesian_sfib, lift_unique_sfib) | `theories/Categories/CartesianMorphism.v` | 840 | reproved |
| UniMath.CategoryTheory.Core.Categories, opp_precat, Categories.HSET.Core, Core.PosetCat, Core.TransportMorphisms (induced_precategory, added 2026-10-21) | `theories/Categories/Category.v` | 1474 | reproved |
| UniMath.CategoryTheory.CategoryEquality, catiso | `theories/Categories/CategoryEquality.v` | 966 | reproved |
| UniMath.CategoryTheory.catiso, Equivalences.Core | `theories/Categories/CategoryIso.v` | 1540 | reproved |
| UniMath.CategoryTheory.Chains.Chains (nat_graph, initChain, is_omega_cocont); Limits.Graphs.Diagrams (mapdiagram); Limits.Graphs.Colimits (mapcocone) | `theories/Categories/Chain.v` | 150 | adapted |
| UniMath.CategoryTheory.DisplayedCats.Codomain (cartesian_iff_isPullback, disp_codomain_cleaving) | `theories/Categories/CodomainFibration.v` | 561 | reproved |
| UniMath.CategoryTheory.Limits.Coequalizers (isCoequalizer, CoequalizerOut, CoequalizerCommutes, CoequalizerOutsEq) | `theories/Categories/Coequalizer.v` | 605 | reproved |
| UniMath.CategoryTheory.Limits.Cokernels | `theories/Categories/Cokernel.v` | 555 | reproved |
| UniMath.CategoryTheory.CommaCategories | `theories/Categories/Comma.v` | 647 | reproved |
| UniMath.CategoryTheory.Adjunctions.Coreflections | `theories/Categories/Coreflection.v` | 689 | reproved |
| UniMath.CategoryTheory.coslicecat | `theories/Categories/Coslice.v` | 225 | reproved |
| UniMath.CategoryTheory.Limits.Graphs.Diagrams, Graphs.Limits, Graphs.Colimits | `theories/Categories/Diagram.v` | 2260 | reproved |
| UniMath.CategoryTheory.Limits.BinDirectSums | `theories/Categories/DirectSum.v` | 902 | reproved |
| UniMath.CategoryTheory.Elements | `theories/Categories/Elements.v` | 706 | reproved |
| UniMath.CategoryTheory.DisplayedCats.Fibrations (disc_fib_from_preshv, is_split_fibration_from_discrete_fibration) | `theories/Categories/ElementsDiscrete.v` | 3053 | reproved |
| UniMath.CategoryTheory.DisplayedCats.Fibrations (is_discrete_fibration, fibration_from_discrete_fibration, disc_fib_from_preshv; for the construction, unique lifts not stated) | `theories/Categories/ElementsFibration.v` | 3053 | reproved |
| UniMath.CategoryTheory.Limits.Equalizers, Limits.Pullbacks | `theories/Categories/Equalizer.v` | 2716 | reproved |
| UniMath.CategoryTheory.Equivalences.Core, Equivalences.FullyFaithful | `theories/Categories/Equivalence.v` | 1025 | reproved |
| UniMath.CategoryTheory.Equivalences.Core | `theories/Categories/EquivalenceFromFF.v` | 832 | reproved |
| UniMath.CategoryTheory.ShortExactSequences, PseudoElements | `theories/Categories/Exact.v` | 1678 | reproved |
| UniMath.CategoryTheory.Exponentials | `theories/Categories/Exponential.v` | 1207 | reproved |
| UniMath.CategoryTheory.DisplayedCats.Fibrations (cartesian_lift, cleaving, is_cleaving, cartesian_lifts_iso), StreetFibration (street_fib, fibration_is_street_fib) | `theories/Categories/Fibration.v` | 3893 | reproved |
| UniMath.CategoryTheory.FiveLemma | `theories/Categories/FiveLemma.v` | 639 | reproved |
| UniMath.CategoryTheory.FiveLemma | `theories/Categories/FourLemma.v` | 639 | adapted |
| UniMath.CategoryTheory.Core.Functors | `theories/Categories/FullyFaithful.v` | 1399 | reproved |
| UniMath.CategoryTheory.Core.Functors (identity, composite), opp_precat | `theories/Categories/Functor.v` | 2000 | reproved |
| UniMath.CategoryTheory.FunctorAlgebras (Algebra_Definition, Lambeks_lemma; section Nats in sets) | `theories/Categories/FunctorAlgebra.v` | 813 | adapted |
| UniMath.CategoryTheory.FunctorCategory | `theories/Categories/FunctorCategory.v` | 626 | reproved |
| UniMath.CategoryTheory.Core.Isos (z_iso: identity, composite, inverse), opp_precat (opp_z_iso), Core.Univalence (idtoiso) | `theories/Categories/Iso.v` | 1917 | reproved |
| UniMath.CategoryTheory.LeftKanExtension | `theories/Categories/KanExtension.v` | 668 | reproved |
| UniMath.CategoryTheory.RightKanExtension | `theories/Categories/KanExtension.v` | 226 | reproved |
| UniMath.CategoryTheory.Limits.Kernels | `theories/Categories/Kernel.v` | 579 | reproved |
| UniMath.CategoryTheory.Monads.KleisliCategory | `theories/Categories/Kleisli.v` | 441 | reproved |
| UniMath.CategoryTheory.LeftKanExtension | `theories/Categories/LanSets.v` | 668 | reproved |
| UniMath.CategoryTheory.Monads.Monads | `theories/Categories/Monad.v` | 664 | reproved |
| UniMath.CategoryTheory.Monads.MonadAlgebras | `theories/Categories/MonadAlgebra.v` | 416 | reproved |
| UniMath.CategoryTheory.Monics, Epis, Categories.HSET.MonoEpiIso | `theories/Categories/MonicEpi.v` | 694 | reproved |
| UniMath.CategoryTheory.Monoidal.Categories, with Monoidal.WhiskeredBifunctors | `theories/Categories/Monoidal.v` | 2796 | reproved |
| UniMath.CategoryTheory.Monoidal.Categories, sections 1, 3, 4 and 6 | `theories/Categories/MonoidalCoherence.v` | 2048 | reproved |
| UniMath.CategoryTheory.Monoidal.Functors | `theories/Categories/MonoidalFunctor.v` | 1959 | reproved |
| UniMath.CategoryTheory.Monoidal.Functors | `theories/Categories/MonoidalNat.v` | 1959 | reproved |
| UniMath.CategoryTheory.Core.NaturalTransformations, whiskering | `theories/Categories/NaturalTransformation.v` | 1016 | reproved |
| UniMath.CategoryTheory.PrecategoriesWithAbgrops, PreAdditive | `theories/Categories/Preadditive.v` | 1355 | reproved |
| UniMath.CategoryTheory.PreAdditive, Additive (the monics and epis sections) | `theories/Categories/PreadditiveKernel.v` | 1716 | reproved |
| UniMath.CategoryTheory.Presheaf, with UniMath.CategoryTheory.FunctorCategory | `theories/Categories/Presheaf.v` | 1055 | reproved |
| UniMath.CategoryTheory.ProductCategory (product_precategory, power_category, family_functor, pr_functor) | `theories/Categories/ProductCategory.v` | 207 | adapted |
| UniMath.CategoryTheory.Limits.Pullbacks (section `pb_criteria`: `Pullback_from_Equalizer_BinProduct_eq`, `Pullback_from_Equalizer_BinProduct_isPullback`) | `theories/Categories/PullbackEqualizer.v` | 2041 | adapted |
| UniMath.CategoryTheory.RightKanExtension | `theories/Categories/RanSets.v` | 226 | reproved |
| UniMath.CategoryTheory.Adjunctions.Reflections | `theories/Categories/Reflection.v` | 689 | reproved |
| UniMath.CategoryTheory.Adjunctions.Core (are_relative_adjoints) | `theories/Categories/RelativeAdjunction.v` | 1008 | adapted |
| UniMath.CategoryTheory.Monads.RelativeMonads (Kleisli_precat; the functors of rKleisli_functors_are_relative_adjoints) | `theories/Categories/RelativeKleisli.v` | 1178 | adapted |
| UniMath.CategoryTheory.Monads.RelativeMonads (rKleisli_functors_are_relative_adjoints) | `theories/Categories/RelativeKleisliAdjunction.v` | 1178 | adapted |
| UniMath.CategoryTheory.Monads.RelativeModules | `theories/Categories/RelativeModule.v` | 370 | adapted |
| UniMath.CategoryTheory.Monads.RelativeMonads (RelMonad, r_lift, R_functor, r_eta_nat_trans, r_lift_r_bind, r_bind_r_lift, RelMonad_eq) | `theories/Categories/RelativeMonad.v` | 1178 | adapted |
| UniMath.CategoryTheory.Monads.RelativeMonads (RelMonadMor, is_nat_trans_RelMonadMor, RelMonad_identity, RelMonad_composition, the precategory) | `theories/Categories/RelativeMonadMor.v` | 1178 | adapted |
| UniMath.CategoryTheory.RepresentableFunctors.Representation | `theories/Categories/Representable.v` | 1064 | reproved |
| UniMath.CategoryTheory.ShortExactSequences | `theories/Categories/ShortExact.v` | 1056 | reproved |
| UniMath.CategoryTheory.SkewMonoidal.CategoriesOfMonoids | `theories/Categories/SkewMonoid.v` | 161 | adapted |
| UniMath.CategoryTheory.SkewMonoidal.SkewMonoidalCategories | `theories/Categories/SkewMonoidal.v` | 147 | adapted |
| UniMath.CategoryTheory.slicecat | `theories/Categories/Slice.v` | 1012 | reproved |
| UniMath.CategoryTheory.DisplayedCats.Fibrations (is_split_id, is_split_comp, is_split, is_discrete_fibration, unique_lift) | `theories/Categories/SplitFibration.v` | 3053 | reproved |
| UniMath.CategoryTheory.Limits.Terminal, Initial | `theories/Categories/Terminal.v` | 540 | reproved |
| UniMath.CategoryTheory.Core.Univalence, Core.PosetCat, Categories.HSET.Univalence | `theories/Categories/Univalent.v` | 680 | reproved |
| UniMath.CategoryTheory.yoneda | `theories/Categories/Yoneda.v` | 411 | reproved |
| UniMath.CategoryTheory.Limits.Zero | `theories/Categories/ZeroObject.v` | 200 | reproved |
| UniMath.Combinatorics.BoundedSearch | `theories/Combinatorics/BoundedSearch.v` | 124 | adapted |
| UniMath.Combinatorics.DecSet | `theories/Combinatorics/DecSet.v` | 18 | adapted |
| UniMath.Combinatorics.Equivalence_Relations | `theories/Combinatorics/EquivRelClosure.v` | 35 | reproved |
| UniMath.Combinatorics.Graph | `theories/Combinatorics/Graph.v` | 143 | adapted |
| UniMath.Combinatorics.GraphPaths | `theories/Combinatorics/GraphPaths.v` | 79 | reproved |
| UniMath.Combinatorics.KFiniteTypes (kfinstruct_dec_finstruct, iskfinite_dec_to_isfinite) | `theories/Combinatorics/KFiniteDecidable.v` | 331 | reproved |
| UniMath.Combinatorics.KFiniteSubtypes | `theories/Combinatorics/KFiniteSubtypes.v` | 206 | adapted |
| UniMath.Combinatorics.KFiniteTypes (kfinstruct, iskfinite and their closure) | `theories/Combinatorics/KFiniteTypes.v` | 331 | adapted |
| UniMath.Combinatorics.Maybe | `theories/Combinatorics/Maybe.v` | 43 | mechanical |
| UniMath.Combinatorics.MetricTree (Tree, tree_deceq, tree_isaset, tree_induction) | `theories/Combinatorics/MetricTree.v` | 102 | adapted |
| UniMath.OrderTheory.Lattice.Boolean | `theories/Hierarchy/BooleanAlgebra.v` | 83 | reproved |
| UniMath.OrderTheory.Lattice.Bounded | `theories/Hierarchy/BoundedLattice.v` | 55 | reproved |
| UniMath.OrderTheory.Lattice.Complement | `theories/Hierarchy/Complement.v` | 35 | adapted |
| UniMath.OrderTheory.Lattice.CompleteHeyting (sections 1, 3 and 4: the lub and the glb, no exponential; top and bottom derived here) | `theories/Hierarchy/CompleteLattice.v` | 756 | reproved |
| UniMath.OrderTheory.Lattice.Distributive | `theories/Hierarchy/DistributiveLattice.v` | 109 | reproved |
| UniMath.OrderTheory.Lattice.Heyting (the exponential structure) | `theories/Hierarchy/Exponential.v` | 30 | adapted |
| UniMath.OrderTheory.Lattice.Lattice and Lattice.Bounded | `theories/Hierarchy/HPropLattice.v` | 55 | reproved |
| UniMath.OrderTheory.Lattice.Heyting (as a class) | `theories/Hierarchy/Heyting.v` | 30 | reproved |
| UniMath.OrderTheory.Lattice.Lattice (lattice axioms) | `theories/Hierarchy/Lattice.v` | 1612 | reproved |
| UniMath.OrderTheory.Lattice.Lattice (the `Lle` sections) | `theories/Hierarchy/LatticeOrder.v` | 1612 | reproved |
| UniMath.Algebra.GaussianElimination.Corollaries (BackSub) | `theories/LinearAlgebra/BackSubstitution.v` | 744 | reproved |
| UniMath.Algebra.GaussianElimination.Elimination (Echelon_Form) | `theories/LinearAlgebra/Echelon.v` | 1383 | adapted |
| UniMath.Algebra.GaussianElimination.Elimination | `theories/LinearAlgebra/Elimination.v` | 1383 | reproved |
| UniMath.Algebra.GaussianElimination.Corollaries (Inverse, Misc) | `theories/LinearAlgebra/Invertible.v` | 744 | reproved |
| UniMath.Algebra.GaussianElimination.RowOps (Add_Row, Mult_Row) | `theories/LinearAlgebra/RowOps.v` | 465 | adapted |
| UniMath.Algebra.GaussianElimination.RowOps (Switch_Row) | `theories/LinearAlgebra/RowSwitch.v` | 465 | adapted |
| UniMath.CategoryTheory.ElementaryTopos (lines 1-100: `Topos_Structure`, `make_Topos_Structure`, accessors) | `theories/Logic/ElementaryTopos.v` | 557 | adapted |
| UniMath.CategoryTheory.Categories.HSET.Structures (section "Subobject classifier") | `theories/Logic/HSetClassifier.v` | 214 | adapted |
| UniMath.CategoryTheory.RegularAndExact.RegularCategory (section 3) | `theories/Logic/KernelPair.v` | 520 | adapted |
| UniMath.CategoryTheory.RegularAndExact.RegularCategory (sections 1, 4) | `theories/Logic/KernelPairImage.v` | 520 | adapted |
| UniMath.CategoryTheory.SubobjectClassifier.Operations (section 2: `isMonic_subobject_classifier_conj_mor`, `subobject_classifier_conj`) | `theories/Logic/OmegaConjunction.v` | 166 | adapted |
| UniMath.CategoryTheory.SubobjectClassifier.Operations (section 4: `subobject_classifier_impl_ob`, `subobject_classifier_impl`) | `theories/Logic/OmegaImplication.v` | 166 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERs (sections 1, 2, 4 and `eq_per`: `per_axioms`, `per_sym`, `per_trans`, `partial_setoid`, `partial_setoid_refl_l`, `partial_setoid_refl_r`, `eq_per`, `prod_per`, `prod_partial_setoid`) | `theories/Logic/PartialSetoid.v` | 784 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERCategory (section 3: `precategory_ob_mor_of_partial_setoids`, `precategory_data_of_partial_setoids`, `precategory_of_partial_setoids_laws`) | `theories/Logic/PartialSetoidCategory.v` | 581 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier (section 4.2: `is_pullback_subobject_classifier_partial_setoid_map_form`, `is_pullback_subobject_classifier_partial_setoid_map_laws`, `is_pullback_subobject_classifier_partial_setoid_map`, `is_pullback_subobject_classifier_partial_setoid_map_pr1`, `is_pullback_subobject_classifier_partial_setoid_map_pr2`, `is_pullback_subobject_classifier_partial_setoid_unique`, `is_pullback_subobject_classifier_partial_setoid`) | `theories/Logic/PartialSetoidCharPullback.v` | 1420 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier (section 4.1: `subobject_classifier_partial_setoid_map_form`, `subobject_classifier_partial_setoid_map_laws`, `subobject_classifier_partial_setoid_map`, `subobject_classifier_partial_setoid_comm`) | `theories/Logic/PartialSetoidCharacteristic.v` | 1420 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier (sections 4.3 and 5: `subobject_classifier_partial_setoid_map_unique_lem`, `subobject_classifier_partial_setoid_map_unique`, `subobject_classifier_partial_setoid`) | `theories/Logic/PartialSetoidClassifier.v` | 1420 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERCategory (sections 1 and 2: `id_partial_setoid_morphism_form`, `id_partial_setoid_morphism_laws`, `id_partial_setoid_morphism`, `partial_setoid_comp_morphism_form`, `partial_setoid_comp_morphism_laws`, `partial_setoid_comp_morphism`) | `theories/Logic/PartialSetoidCompose.v` | 581 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERConstantObjects (all: `term_partial_setoid_morphism_form`, `term_partial_setoid_morphism_laws`, `term_partial_setoid_morphism`, `functor_to_partial_setoids_data`, `functor_to_partial_setoids_laws`, `functor_to_partial_setoids`), with PERTerminal section 4 (`preserves_terminal_functor_to_partial_setoids`) and PERBinProducts section 6 (the preservation of binary products) | `theories/Logic/PartialSetoidConstant.v` | 222 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PEREqualizers (sections 1 to 5: `equalizer_per_form`, `equalizer_per_axioms`, `equalizer_per`, `equalizer_partial_setoid`, `eq_in_equalizer_partial_setoid`, `from_eq_in_equalizer_partial_setoid`, `equalizer_partial_setoid_morphism_form`, `equalizer_partial_setoid_morphism_laws`, `equalizer_partial_setoid_morphism`, `equalizer_partial_setoid_morphism_eq`, `morphism_to_equalizer_partial_setoid_form`, `morphism_to_equalizer_partial_setoid_laws`, `morphism_to_equalizer_partial_setoid`, `morphism_to_equalizer_partial_setoid_eq`, `morphism_to_equalizer_partial_setoid_unique`, `equalizers_partial_setoid`) | `theories/Logic/PartialSetoidEqualizer.v` | 840 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialEqs (section 1: `partial_setoid_exp_comm`, `exp_comm_partial_setoid_1` to `_3`, `exp_comm_partial_setoid`, `exp_comm_partial_setoid_eq`, `to_exp_comm_partial_setoid`, `from_exp_comm_partial_setoid`, `from_exp_comm_partial_setoid_weaken`) | `theories/Logic/PartialSetoidExpComm.v` | 1027 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialEval (sections 1 to 3: `eval_partial_setoid_form`, `eval_partial_setoid_laws`, `eval_partial_setoid`) | `theories/Logic/PartialSetoidExpEval.v` | 221 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialPER (sections 3 to 5: `exp_partial_setoid_eq`, `from_exp_partial_setoid_eq`, `exp_partial_setoid_eq_refl`, `exp_partial_setoid_eq_sym`, `exp_partial_setoid_eq_trans`, `exp_partial_setoid_eq_is_function`, `exp_partial_setoid_per_form`, `exp_partial_setoid_per_axioms`, `exp_partial_setoid`, `eq_in_exp_partial_setoid`, `from_eq_in_exp_partial_setoid`) | `theories/Logic/PartialSetoidExpPer.v` | 804 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERExponentials (`exponentials_partial_setoid`) | `theories/Logic/PartialSetoidExponential.v` | 46 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERMonomorphisms (sections 1 and 2: `formula_to_per_form`, `formula_to_per_axioms`, `formula_to_partial_setoid`, `eq_in_formula_to_partial_setoid`, `formula_to_partial_setoid_incl_laws`, `formula_to_partial_setoid_incl`, `isMonic_formula_to_partial_setoid_incl`, `proof_to_partial_setoid_morphism_form`, `proof_to_partial_setoid_morphism_laws`, `proof_to_partial_setoid_morphism`, `proof_to_partial_setoid_morphism_eq`) | `theories/Logic/PartialSetoidFormula.v` | 1484 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialPER (sections 1 and 2: `exp_partial_setoid_dom_defined_law` to `exp_partial_setoid_im_exists_law`, `exp_partial_setoid_is_function`, `exp_partial_setoid_dom_defined` to `exp_partial_setoid_im_exists`) | `theories/Logic/PartialSetoidFunRel.v` | 804 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialLam (sections 1, 2 and 4: `lam_partial_setoid_is_def`, `lam_partial_setoid_eq`, `lam_partial_setoid_form`, `lam_partial_setoid_form_def_dom` to `lam_partial_setoid_eq_right`, `to_lam_partial_setoid_eq`, `lam_partial_setoid_eq_arg`, `lam_partial_setoid_laws`, `lam_partial_setoid`; and section 3's `lam_partial_setoid_eq_image_form`) | `theories/Logic/PartialSetoidLam.v` | 727 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialEqs (section 2: `lam_partial_setoid_comm`, its inclusion of the composite in `φ`) | `theories/Logic/PartialSetoidLamBeta.v` | 1027 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialEqs (section 3: `lam_partial_setoid_unique_left`, `lam_partial_setoid_unique`) | `theories/Logic/PartialSetoidLamEta.v` | 1027 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.ExponentialLam (section 3: `lam_image_form`, `lam_image_form_eq`, `is_function_lam_image_form`) | `theories/Logic/PartialSetoidLamImage.v` | 727 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERMonomorphisms (section 5: `partial_setoids_disp_functor_eso_form`, `partial_setoids_disp_functor_eso_mor_form`, `partial_setoids_disp_functor_eso_mor_laws`, `partial_setoids_disp_functor_eso_mor`, `partial_setoids_disp_functor_eso_mor_comm`, `partial_setoids_disp_functor_eso_inv_form`, `partial_setoids_disp_functor_eso_inv_laws`, `partial_setoids_disp_functor_eso_inv`, `partial_setoids_disp_functor_eso_inv_comm`, `partial_setoids_disp_functor_ess_split_surj`) | `theories/Logic/PartialSetoidMonoFormula.v` | 1484 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERMorphisms (sections 1 to 3: the five laws, `partial_setoid_morphism_laws`, `partial_setoid_morphism` and its accessors) | `theories/Logic/PartialSetoidMorphism.v` | 647 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier (sections 1 to 3: `omega_per_form`, `omega_per_axioms`, `omega_per`, `omega_partial_setoid`, `eq_in_omega_partial_setoid`, `from_eq_in_omega_partial_setoid`, `from_eq_in_omega_partial_setoid_left`, `from_eq_in_omega_partial_setoid_right`, `omega_partial_setoid_true_form`, `omega_partial_setoid_true_laws`, `omega_partial_setoid_true`) | `theories/Logic/PartialSetoidOmega.v` | 1420 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERMonomorphisms (sections 3, 4 and 6 and the section `MonicLemma` of 5: `partial_setoids_disp_functor_data`, `partial_setoids_disp_functor_ff`, `point_partial_setoid_morphism_laws`, `point_partial_setoid_morphism`, `partial_setoid_mono_eq_lem`, `partial_setoid_mono_eq`) | `theories/Logic/PartialSetoidPoint.v` | 1484 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERBinProducts (sections 1 to 5: `partial_setoid_pr1_form`, `partial_setoid_pr1_laws`, `partial_setoid_pr1`, `partial_setoid_pr2_form`, `partial_setoid_pr2_laws`, `partial_setoid_pr2`, `pair_partial_setoid_morphism_form`, `pair_partial_setoid_morphism_laws`, `pair_partial_setoid_morphism`, `pair_partial_setoid_morphism_pr1`, `pair_partial_setoid_morphism_pr2`, `pair_partial_setoid_morphism_unique`, `binproducts_partial_setoid`) | `theories/Logic/PartialSetoidProduct.v` | 1077 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.TriposToTopos (`tripos_to_topos`, its pullbacks only) | `theories/Logic/PartialSetoidPullback.v` | 102 | adapted |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERTerminal (sections 1 to 3: `partial_setoid_morphism_to_terminal_form`, `partial_setoid_morphism_to_terminal_laws`, `partial_setoid_morphism_to_terminal`, `parital_setoid_morphism_to_terminal_eq`, `terminal_partial_setoid`) | `theories/Logic/PartialSetoidTerminal.v` | 189 | adapted |
| UniMath.CategoryTheory.PowerObject (Definition, Accessors, transpose, functor, the natural isomorphisms) | `theories/Logic/PowerObject.v` | 370 | adapted |
| UniMath.CategoryTheory.RegularAndExact.RegularEpi (sections 1, 3, 5), RegularEpiFacts (section 3) | `theories/Logic/RegularEpi.v` | 1340 | adapted |
| UniMath.CategoryTheory.ElementaryTopos (lines 100-251: `KroneckerDelta`, `SingletonArrow`, `SingletonArrow_isMonic`, `SingletonPred`) | `theories/Logic/SingletonMap.v` | 557 | adapted |
| UniMath.CategoryTheory.Subobjects (sections 1, 2) | `theories/Logic/Subobject.v` | 391 | adapted |
| UniMath.CategoryTheory.SubobjectClassifier.SubobjectClassifier (Definition, Accessors, the natural isomorphism) | `theories/Logic/SubobjectClassifier.v` | 469 | adapted |
| UniMath.CategoryTheory.Subobjects (`PullbackSubobject`, section 3) | `theories/Logic/SubobjectPullback.v` | 391 | adapted |
| UniMath.CategoryTheory.ElementaryTopos (lines 252-557: `v`, `u`, `name_true`, `G0`, `ev`, `h`, `g`, `universality`, `Exponentials_from_Topos`) | `theories/Logic/ToposExponential.v` | 557 | adapted |
| UniMath.Combinatorics.MetricTree (nat_tree) | `theories/Numbers/NatTree.v` | 102 | reproved |
| UniMath.OrderTheory.DCPOs.Examples.IdealCompletion (sections 1-3) | `theories/OrderTheory/AbstractBasis.v` | 745 | adapted |
| UniMath.OrderTheory.DCPOs.Basis.Algebraic | `theories/OrderTheory/AlgebraicDCPO.v` | 250 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.BinarySums (sections 2-4) | `theories/OrderTheory/BinarySumDCPO.v` | 755 | reproved |
| UniMath.OrderTheory.DCPOs.Examples.BinarySums (section 1) | `theories/OrderTheory/BinarySumDirected.v` | 755 | reproved |
| UniMath.OrderTheory.DCPOs.Basis.CompactBasis | `theories/OrderTheory/CompactBasis.v` | 420 | adapted |
| UniMath.OrderTheory.DCPOs.Basis.Continuous (sections 1-4, 8) | `theories/OrderTheory/ContinuousDCPO.v` | 541 | adapted |
| UniMath.OrderTheory.DCPOs.Basis.Continuous (sections 5-7) | `theories/OrderTheory/ContinuousInterpolation.v` | 541 | mechanical |
| UniMath.OrderTheory.DCPOs.Core.CoordinateContinuity | `theories/OrderTheory/CoordinateContinuity.v` | 93 | reproved |
| UniMath.OrderTheory.DCPOs.Basis.Basis (sections 1-5) | `theories/OrderTheory/DCPOBasis.v` | 620 | adapted |
| UniMath.OrderTheory.DCPOs.Basis.Basis (sections 6-8) | `theories/OrderTheory/DCPOBasisMaps.v` | 620 | adapted |
| UniMath.OrderTheory.DCPOs.Core.Basics | `theories/OrderTheory/DCPOs.v` | 413 | reproved |
| UniMath.OrderTheory.DCPOs.Examples.Products | `theories/OrderTheory/DepProductDCPO.v` | 252 | adapted |
| UniMath.OrderTheory.DCPOs.Core.DirectedSets | `theories/OrderTheory/DirectedSets.v` | 310 | reproved |
| UniMath.OrderTheory.DCPOs.Examples.Discrete | `theories/OrderTheory/DiscreteDCPO.v` | 323 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.Equalizers | `theories/OrderTheory/EqualizerDCPO.v` | 216 | reproved |
| UniMath.OrderTheory.DCPOs.Examples.Exponentials | `theories/OrderTheory/ExponentialDCPO.v` | 356 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.Fixpoints | `theories/OrderTheory/FixpointDCPO.v` | 60 | mechanical |
| UniMath.OrderTheory.DCPOs.Core.FubiniTheorem | `theories/OrderTheory/Fubini.v` | 240 | reproved |
| UniMath.OrderTheory.DCPOs.Examples.Propositions | `theories/OrderTheory/HPropDCPO.v` | 82 | mechanical |
| UniMath.OrderTheory.DCPOs.Elements.Maximal (sections 2-4) | `theories/OrderTheory/HausdorffSeparated.v` | 467 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.IdealCompletion (section 4) | `theories/OrderTheory/IdealCompletion.v` | 745 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.IdealCompletion (sections 5, 6) | `theories/OrderTheory/IdealCompletionAlgebraic.v` | 745 | adapted |
| UniMath.OrderTheory.DCPOs.Core.IntrinsicApartness and ScottContinuous (section 9) | `theories/OrderTheory/IntrinsicApartness.v` | 254 | mechanical |
| UniMath.OrderTheory.DCPOs.FixpointTheorems.LeastFixpoint (sections 1-2) | `theories/OrderTheory/LeastFixpoint.v` | 251 | mechanical |
| UniMath.OrderTheory.DCPOs.FixpointTheorems.LeastFixpoint (section 3) | `theories/OrderTheory/LeastFixpointMap.v` | 251 | adapted |
| UniMath.OrderTheory.DCPOs.Core.Basics (upper and least upper bounds, `eq_lub`) | `theories/OrderTheory/LeastUpperBounds.v` | 413 | reproved |
| UniMath.OrderTheory.Posets.LiftPoset | `theories/OrderTheory/LiftPartialOrder.v` | 169 | mechanical |
| UniMath.OrderTheory.DCPOs.Elements.Maximal (sections 1, 5-10) | `theories/OrderTheory/MaximalElements.v` | 467 | mechanical |
| UniMath.OrderTheory.Posets.MonotoneFunctions (section 4) | `theories/OrderTheory/MonotoneMapOrder.v` | 355 | mechanical |
| UniMath.OrderTheory.Posets.MonotoneFunctions (sections 1-3) | `theories/OrderTheory/MonotoneMaps.v` | 355 | adapted |
| UniMath.OrderTheory.Posets.Basics | `theories/OrderTheory/PartialOrder.v` | 203 | adapted |
| UniMath.OrderTheory.DCPOs.FixpointTheorems.Pataraia | `theories/OrderTheory/Pataraia.v` | 295 | mechanical |
| UniMath.OrderTheory.Posets.PointedPosets (sections 1-5) | `theories/OrderTheory/PointedPartialOrder.v` | 529 | adapted |
| UniMath.OrderTheory.Posets.PointedPosets (sections 6-8) | `theories/OrderTheory/PointedPartialOrderMaps.v` | 529 | mechanical |
| UniMath.OrderTheory.Preorders | `theories/OrderTheory/Preorders.v` | 132 | reproved |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (sections 1-7) | `theories/OrderTheory/ProductDCPO.v` | 939 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (section 8) | `theories/OrderTheory/ProductDCPOBasis.v` | 939 | reproved |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (section 10) | `theories/OrderTheory/ProductMaximal.v` | 939 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (section 9) | `theories/OrderTheory/ProductScottOpen.v` | 939 | adapted |
| UniMath.OrderTheory.Posets.QuotientPoset (sections 1, 2, 4) | `theories/OrderTheory/QuotientPartialOrder.v` | 534 | reproved |
| UniMath.OrderTheory.DCPOs.Core.ScottContinuous (sections 1-3) | `theories/OrderTheory/ScottContinuous.v` | 619 | adapted |
| UniMath.OrderTheory.DCPOs.Core.ScottContinuous (sections 5-7) | `theories/OrderTheory/ScottContinuousMaps.v` | 619 | adapted |
| UniMath.OrderTheory.DCPOs.Core.ScottTopology (section 9) | `theories/OrderTheory/ScottOpenSets.v` | 491 | mechanical |
| UniMath.OrderTheory.DCPOs.Core.ScottTopology (sections 1-8) and ScottContinuous (section 8) | `theories/OrderTheory/ScottTopology.v` | 491 | adapted |
| UniMath.OrderTheory.DCPOs.Elements.Sharp | `theories/OrderTheory/SharpElements.v` | 227 | mechanical |
| UniMath.OrderTheory.Posets.QuotientPoset (section 3) | `theories/OrderTheory/SmashLowerSet.v` | 534 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.SubDCPO | `theories/OrderTheory/SubDCPO.v` | 132 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.Sums | `theories/OrderTheory/SumDCPO.v` | 442 | reproved |
| UniMath.OrderTheory.Posets.PosetSum | `theories/OrderTheory/SumPreorder.v` | 225 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.Unit | `theories/OrderTheory/UnitDCPO.v` | 149 | mechanical |
| UniMath.OrderTheory.DCPOs.Core.WayBelow | `theories/OrderTheory/WayBelow.v` | 194 | mechanical |
| UniMath.Topology.CategoryTop (`top_disp_cat_data`, `top_disp_cat_axioms`, `disp_top`) | `theories/Topology/CategoryTop.v` | 40 | reproved |
| UniMath.Topology.CategoryTop (the morphisms of `top_disp_cat_ob_mor`) and UniMath.Topology.Topology (`continuous_funcomp`, `isaprop_continuous`) | `theories/Topology/ContinuousMap.v` | 40 | reproved |
| UniMath.Topology.Filters (sections Filter_def to filterim and the filter version of limits) | `theories/Topology/Filter.v` | 1540 | adapted |
| UniMath.Topology.Filters (sections filterdirprod, filternat, filtertop, filterintersection) | `theories/Topology/FilterConstructions.v` | 1540 | adapted |
| UniMath.Topology.Topology (`locally`, `is_filter_lim`, `is_lim`, `continuous_at`, `continuous_comp`) | `theories/Topology/FilterLimit.v` | 1317 | reproved |
| UniMath.Topology.Topology (sections Open, Topology_pty, Neighborhood) | `theories/Topology/Space.v` | 1317 | reproved |
| UniMath.CategoryTheory.DisplayedCats.ComprehensionC (comprehension_cat_structure, comprehension) | `theories/TypeTheory/ComprehensionCat.v` | 239 | reproved |
