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
| HoTT.Classes.interfaces.canonical_names (operation classes) | `theories/Hierarchy/Operations.v` | 513 | reproved [1] |
| HoTT.Classes.interfaces.canonical_names (`mc_scope` notations) | `theories/Hierarchy/Notations.v` | 513 | adapted [2] |
| HoTT.Classes.interfaces.orders and canonical_names | `theories/Hierarchy/Orders.v` | 199 | reproved [3] |
| HoTT.Classes.interfaces.abstract_algebra | `theories/Hierarchy/Apartness.v` | 463 | reproved [4] |
| HoTT.Classes.interfaces.abstract_algebra (`IsSemiGroup` through `IsAbGroup`) | `theories/Hierarchy/Monoid.v` | 463 | reproved [5] |
| HoTT.Classes.theory.groups | `theories/Hierarchy/Group.v` | 233 | reproved [72] |
| HoTT.Classes.interfaces.abstract_algebra | `theories/Hierarchy/Ring.v` | 463 | reproved [6] |
| HoTT.Classes.interfaces.abstract_algebra | `theories/Hierarchy/Field.v` | 463 | reproved [7] |
| HoTT.Classes.theory.apartness, Classes.theory.fields; also UniMath Algebra.Apartness, Algebra.ConstructiveStructures | `theories/Hierarchy/ApartRing.v` | 548 | reproved [8] |
| HoTT.Classes.theory.fields; also UniMath Algebra.ConstructiveStructures | `theories/Hierarchy/ConstructiveField.v` | 318 | reproved [9] |
| HoTT.Classes.interfaces.orders, Classes.orders.orders | `theories/Hierarchy/PseudoOrder.v` | 762 | reproved [10] |
| HoTT.Classes.interfaces.orders, Classes.orders.rings, Classes.orders.semirings | `theories/Hierarchy/PseudoOrderedRing.v` | 1540 | reproved [11] |
| HoTT.Classes.interfaces.orders, Classes.orders.lattices | `theories/Hierarchy/LatticeOfOrder.v` | 855 | reproved [12] |
| HoTT.Classes.interfaces.orders, Classes.orders.fields; HoTT Book section 11.2 | `theories/Hierarchy/ConstructiveOrderedField.v` | 295 | reproved [13] |
| HoTT.Classes.orders.orders, Classes.orders.lattices | `theories/Hierarchy/DecidablePseudoOrder.v` | 1219 | reproved [14] |
| HoTT.Classes.interfaces.orders | `theories/Hierarchy/OrderedRing.v` | 199 | reproved [15] |
| HoTT.Classes.implementations.peano_naturals (semiring, order, distance) and Classes.theory.naturals (initiality) | `theories/Numbers/Nat.v` | 960 | reproved [16] |
| HoTT.Classes.implementations.natpair_integers (ring, integral domain) | `theories/Numbers/Int.v` | 1116 | reproved (on the kernel's `Spaces.Int`, not a quotient of pairs; the zero-product law by signs) |
| HoTT.Classes.implementations.natpair_integers (the semiring orders) | `theories/Numbers/IntOrder.v` | 1116 | reproved [17] |
| HoTT.Classes.implementations.field_of_fractions [18] | `theories/Numbers/Rationals.v` | 560 | reproved [19] |
| HoTT.Classes.implementations.field_of_fractions (module Frac ring laws, FracField `F_ring`) | `theories/Numbers/RationalsRing.v` | 560 | reproved (each law one `int_ring` call after quotient induction into an hProp; no Funext) |
| HoTT.Classes.implementations.field_of_fractions (FracField) | `theories/Numbers/RationalsField.v` | 560 | reproved [20] |
| HoTT.Sets.Ordinals (Accessible, WellFounded, irreflexive_ordinal_relation) | `theories/OrderTheory/WellFounded.v` | 840 | reproved [21] |
| HoTT.Sets.Ordinals [22] | `theories/OrderTheory/Ordinal.v` | 840 | reproved [23] |
| HoTT.Sets.Ordinals [24] | `theories/OrderTheory/Simulation.v` | 840 | reproved [25] |
| HoTT.Sets.Ordinals [26] | `theories/OrderTheory/InitialSegment.v` | 840 | reproved [27] |
| HoTT.Sets.Ordinals [28] | `theories/OrderTheory/OrdinalOfOrdinals.v` | 840 | reproved [29] |
| HoTT.Sets.Ordinals (successor, lt_successor) | `theories/OrderTheory/OrdinalSuccessor.v` | 840 | adapted (the order on `A + Unit` an instance; `PropResizing` dropped) |
| HoTT.Sets.Ordinals (Section Image, limit, le_on_Ordinal, limit_is_upper_bound) | `theories/OrderTheory/OrdinalLimit.v` | 840 | reproved [30] |
| HoTT.Algebra.Groups.Group | `theories/Algebra/GroupHom.v` | 1311 | reproved [31] |
| HoTT.Algebra.Groups.Subgroup, with HoTT.Algebra.AbGroups.AbelianGroup (`isabgroup_subgroup`) | `theories/Algebra/Subgroup.v` | 1382 | reproved (a class over a predicate with explicit operations; the group of a subgroup as Hierarchy's `Group` record, and of a subgroup of an abelian group as `AbGroup`, `subgroup_abgroup`) |
| HoTT.Algebra.Groups.Subgroup | `theories/Algebra/KernelImage.v` | 1382 | reproved [32] |
| HoTT.Algebra.Groups.Subgroup | `theories/Algebra/SubgroupGenerated.v` | 1382 | adapted (the words over explicit operations; the subgroup through the one-step criterion) |
| HoTT.Algebra.Groups.Subgroup | `theories/Algebra/NormalSubgroup.v` | 1382 | reproved [33] |
| HoTT.Algebra.Groups.QuotientGroup | `theories/Algebra/QuotientGroup.v` | 414 | reproved [34] |
| HoTT.Algebra.Groups.QuotientGroup, Classes.theory.ua_first_isomorphism | `theories/Algebra/FirstIsomorphism.v` | 687 | reproved (injectivity by gluing classes, Funext only; equivalences by surjective embedding) |
| HoTT.Classes.theory.ua_second_isomorphism, Algebra.Groups.Subgroup | `theories/Algebra/SecondIsomorphism.v` | 1610 | reproved [35] |
| HoTT.Classes.theory.ua_third_isomorphism | `theories/Algebra/ThirdIsomorphism.v` | 195 | reproved (the group form (G/N)/(M/N) ≃ G/M; M/N as the image predicate of a homomorphism into G/N) |
| HoTT.Algebra.AbGroups.TensorProduct | `theories/Tensor/TensorProduct.v` | 857 | reproved [36] |
| HoTT.Algebra.AbGroups.TensorProduct | `theories/Tensor/TensorRec.v` | 857 | reproved [37] |
| HoTT.Algebra.AbGroups.TensorProduct | `theories/Tensor/TensorFunctor.v` | 857 | reproved [38] |
| HoTT.Algebra.AbGroups.TensorProduct | `theories/Tensor/TensorUnit.v` | 857 | reproved [39] |
| HoTT.Algebra.AbGroups.TensorProduct | `theories/Tensor/TensorAssoc.v` | 857 | reproved [40] |
| HoTT.Algebra.Groups.QuotientGroup, Algebra.Groups.Subgroup | `theories/Algebra/LeftCoset.v` | 1796 | reproved [41] |
| HoTT.Algebra.Groups.Finite | `theories/Algebra/Lagrange.v` | 64 | reproved [42] |
| HoTT.Algebra.AbGroups.AbHom (the functoriality of `ab_hom`) | `theories/Algebra/AbHom.v` | 143 | reproved (homomorphisms as maps with an `IsGroupHom` instance; pointwise operations directly, not through biproducts) |
| HoTT.Algebra.AbGroups.Biproduct (injections, projections, its beta and eta laws) | `theories/Algebra/Biproduct.v` | 338 | reproved (a product of carriers with componentwise explicit operations; the action on homomorphisms, swap and twist are in `BiprodFunctor`, the bifunctor laws left out) |
| HoTT.Algebra.Groups.Group, Algebra.AbGroups.Z, Algebra.AbGroups.FiniteSum | `theories/Algebra/IntPower.v` | 1440 | reproved [43] |
| HoTT.Algebra.AbGroups.Cyclic, Algebra.AbGroups.Z | `theories/Algebra/Cyclic.v` | 69 | reproved [44] |
| HoTT.Algebra.Groups.FreeGroup | `theories/Algebra/FreeGroupWords.v` | 582 | reproved [45] |
| HoTT.Algebra.Groups.FreeGroup | `theories/Algebra/FreeGroup.v` | 582 | reproved [46] |
| HoTT.Algebra.Groups.Presentation, UniMath Algebra.Free_Monoids_and_Groups | `theories/Algebra/Presentation.v` | 165 | reproved [47] |
| HoTT.Algebra.Rings.Ring | `theories/Algebra/RingHom.v` | 913 | reproved [48] |
| HoTT.Algebra.Rings.Ideal | `theories/Algebra/Ideal.v` | 1253 | reproved [49] |
| HoTT.Algebra.Rings.Ideal | `theories/Algebra/IdealGenerated.v` | 1253 | reproved (over the words of `SubgroupGenerated`; principal ideals of a commutative ring as multiples added) |
| HoTT.Algebra.Rings.QuotientRing | `theories/Algebra/QuotientRing.v` | 184 | reproved [50] |
| HoTT.Algebra.Rings.QuotientRing | `theories/Algebra/RingFirstIsomorphism.v` | 184 | reproved (injectivity of the induced map and the surjective case, not the isomorphism onto the image subring) |
| HoTT.Algebra.Rings.Ring | `theories/Algebra/ProductRing.v` | 913 | reproved [51] |
| HoTT.Algebra.Rings.ChineseRemainder | `theories/Algebra/ChineseRemainder.v` | 153 | reproved [52] |
| HoTT.Algebra.Rings.Localization (the operation instances) | `theories/Algebra/Localization.v` | 548 | reproved [53] |
| HoTT.Algebra.Rings.Localization (with `rng_localization_ind`) | `theories/Algebra/LocalizationRing.v` | 548 | reproved (every ring law by `cring_paths` on representatives; invertibility as an explicit inverse `1 / s`) |
| HoTT.Algebra.Rings.Localization | `theories/Algebra/LocalizationRec.v` | 548 | reproved [54] |
| HoTT.Algebra.Rings.Module | `theories/Algebra/Module.v` | 718 | reproved [55] |
| HoTT.Algebra.Rings.Module | `theories/Algebra/ModuleHom.v` | 718 | reproved [56] |
| HoTT.Algebra.Rings.Module | `theories/Algebra/Submodule.v` | 718 | reproved (predicates with instances; the zero and whole submodules, intersections, sums and preimages added) |
| HoTT.Algebra.Rings.Module | `theories/Algebra/QuotientModule.v` | 718 | reproved [57] |
| HoTT.Algebra.Rings.Vector, Algebra.Rings.KroneckerDelta | `theories/Algebra/FreeModule.v` | 365 | reproved [58] |
| HoTT.Algebra.Rings.Matrix | `theories/Algebra/Matrix.v` | 1049 | reproved [59] |
| HoTT.Algebra.Rings.Matrix | `theories/Algebra/MatrixRing.v` | 1049 | reproved [60] |
| HoTT.Algebra.Rings.Matrix | `theories/Algebra/MatrixTranspose.v` | 1049 | reproved [61] |
| HoTT.Algebra.Universal.Algebra | `theories/Algebra/UAlgebra.v` | 153 | adapted [62] |
| HoTT.Algebra.Universal.Homomorphism, Classes.theory.ua_homomorphism | `theories/Algebra/UAHom.v` | 560 | adapted [63] |
| HoTT.Algebra.Universal.TermAlgebra | `theories/Algebra/UATerm.v` | 392 | adapted [64] |
| HoTT.Algebra.Universal.TermAlgebra | `theories/Algebra/UATermSet.v` | 392 | adapted (restated: finite arities) |
| HoTT.Algebra.Universal.TermAlgebra | `theories/Algebra/UATermRec.v` | 392 | adapted [65] |
| HoTT.Algebra.Universal.Congruence, Classes.theory.ua_first_isomorphism, Algebra.Universal.TermAlgebra | `theories/Algebra/UACongruence.v` | 748 | adapted [66] |
| HoTT.Classes.theory.ua_quotient_algebra | `theories/Algebra/UAQuotient.v` | 359 | reproved [67] |
| HoTT.Classes.theory.ua_subalgebra, ua_first_isomorphism, ua_homomorphism | `theories/Algebra/UASubalgebra.v` | 834 | reproved [68] |
| HoTT.Classes.theory.ua_first_isomorphism | `theories/Algebra/UAFirstIso.v` | 273 | reproved [69] |
| HoTT.Classes.theory.ua_second_isomorphism | `theories/Algebra/UASecondIso.v` | 228 | reproved [70] |
| HoTT.Classes.theory.ua_third_isomorphism | `theories/Algebra/UAThirdIso.v` | 195 | reproved [71] |
| HoTT.Algebra.Rings.Z | `theories/Algebra/IntInitial.v` | 87 | reproved [73] |
| HoTT.Classes.interfaces.integers, Classes.theory.integers | `theories/Algebra/Integers.v` | 220 | reproved [74] |
| HoTT.Classes.orders.integers, Classes.orders.nat_int, Classes.orders.naturals (the decomposition, the order, trichotomy and decidability) | `theories/Algebra/IntegersOrder.v` | 354 | reproved [75] |
| HoTT.Classes.orders.integers, Classes.orders.nat_int (`induction`, `Biinduction`, the order-preserving homomorphisms) | `theories/Algebra/IntegersInduction.v` | 354 | reproved [75] |
| HoTT.Classes.theory.int_abs (and `IntAbs` of Classes.interfaces.integers) | `theories/Algebra/IntegersAbs.v` | 151 | reproved [76] |
| HoTT.Classes.interfaces.rationals (`RationalsToField`), Classes.interfaces.canonical_names (`FieldCharacteristic`) | `theories/Algebra/RationalsToField.v` | 28 | reproved [77] |
| HoTT.Classes.interfaces.rationals | `theories/Algebra/RationalsInterface.v` | 28 | reproved [78] |
| HoTT.Classes.interfaces.round, Classes.theory.rationals (order, averages, density) | `theories/Algebra/RationalsInterfaceOrder.v` | 630 | reproved [79] |
| HoTT.Classes.implementations.binary_naturals (basics, binary_equiv, semiring_struct, decidable) | `theories/Numbers/BinNat.v` | 749 | reproved [80] |
| HoTT.Classes.implementations.binary_naturals (semiring_laws) | `theories/Numbers/BinNatSemiRing.v` | 749 | reproved [80] |
| HoTT.Classes.implementations.binary_naturals (the orders of naturals, other_laws, trichotomy) | `theories/Numbers/BinNatOrder.v` | 749 | reproved [81] |
| HoTT.Classes.implementations.binary_naturals (minus) | `theories/Numbers/BinNatSub.v` | 749 | reproved [81] |
| HoTT.Classes.implementations.binary_naturals (the map into semirings of naturals) | `theories/Algebra/BinNatInitial.v` | 749 | reproved [82] |
| HoTT.Classes.theory.rationals (`Q+`: `Qpos` through `Qpos_diff_pr`; `pos_unconjugate`, since 2026-10-22) | `theories/Numbers/QPos.v` | 617 | reproved [83] |
| HoTT.Classes.theory.premetric (the classes, approximations, limits, section cauchy) | `theories/Numbers/Premetric.v` | 1054 | reproved [84] |
| HoTT.Classes.theory.premetric (`Q_close` and the rationals' premetric instance) | `theories/Numbers/PremetricQ.v` | 1054 | reproved [85] |
| HoTT.Classes.theory.premetric (sections close_prod and close_arrow) | `theories/Numbers/PremetricProd.v` | 1054 | reproved [86] |
| HoTT.Classes.theory.premetric (`NonExpanding`, `Lipschitz`, `Uniform`, `Continuous`; sections closeness and compositions; section lipschitz_lim since 2026-10-22) | `theories/Numbers/PremetricMaps.v` | 1054 | reproved [87] |
| HoTT.Classes.theory.rationals (the absolute value: `Qabs_nonneg` through `Qabs_neg_flip`, `pos_of_Q`, `Q_abs_plus_1_bounds`, `Qabs_mult`) | `theories/Numbers/QAbs.v` | 617 | reproved [88] |
| HoTT.Classes.theory.premetric (sections currying, pair, prod_equiv, map2) | `theories/Numbers/PremetricPairs.v` | 1054 | reproved [89] |
| HoTT.Classes.theory.premetric (section interval) | `theories/Numbers/PremetricInterval.v` | 1054 | reproved [90] |
| HoTT.Classes.theory.premetric (section rationals: `Qclose_alt` and the operations), Classes.theory.rationals (`Qpos_upper`, `Qpos_upper_inject`) | `theories/Numbers/PremetricQOps.v` | 1054 | reproved [91] |
| HoTT.Algebra.Groups.Commutator (commutators of elements, sections through `issubgroup_precomp_commutator_r`) | `theories/Algebra/Commutator.v` | 490 | reproved [92] |
| HoTT.Algebra.Groups.Commutator (commutator subgroups, the derived subgroup; not `subgroup_eq_commutator_grp_op`) | `theories/Algebra/CommutatorSubgroup.v` | 490 | reproved [92] |
| HoTT.Algebra.Groups.Commutator (`three_subgroups_lemma`, `three_trivial_commutators`) | `theories/Algebra/ThreeSubgroups.v` | 490 | reproved [92] |
| HoTT.Algebra.AbGroups.Abelianization (`abel`, its recursor, functoriality), Algebra.Groups.Commutator (the derived quotient) | `theories/Algebra/Abelianization.v` | 433 | reproved [93] |
| HoTT.Algebra.AbGroups.Abelianization (`IsAbelianization`, uniqueness, surjectivity, `isabelianization_identity`) | `theories/Algebra/AbelianizationUnique.v` | 433 | reproved [93] |
| HoTT.Algebra.AbGroups.Centralizer | `theories/Algebra/Centralizer.v` | 138 | reproved [94] |
| HoTT.Algebra.Groups.Perfect, Algebra.Groups.Subgroup (`IsSimpleGroup`) | `theories/Algebra/Perfect.v` | 83 | reproved [95] |
| HoTT.Algebra.Groups.GrpPullback | `theories/Algebra/GroupPullback.v` | 262 | reproved [96] |
| HoTT.Algebra.Groups.GroupCoeq | `theories/Algebra/GroupCoeq.v` | 115 | reproved [97] |
| HoTT.Algebra.Groups.FreeProduct (the amalgamated free product) | `theories/Algebra/AmalgamatedFreeProduct.v` | 797 | reproved [98] |
| HoTT.Algebra.Groups.FreeProduct (`FreeProduct` and its recursor) | `theories/Algebra/FreeProduct.v` | 797 | reproved [98] |
| HoTT.Algebra.Groups.ShortExactSequence | `theories/Algebra/GroupExact.v` | 79 | reproved [99] |
| HoTT.Algebra.Groups.Group (`grp_prod`, `grp_prod_corec`: the direct product of groups, section 5) | `theories/Algebra/Biproduct.v` | 1311 | reproved (the biproduct's componentwise operations, which do not use commutativity, with a group instance) |
| HoTT.Algebra.AbGroups.AbPullback | `theories/Algebra/AbPullback.v` | 57 | reproved [100] |
| HoTT.Algebra.AbGroups.AbPushout (the pushout and its universal property) | `theories/Algebra/AbPushout.v` | 193 | reproved [101] |
| HoTT.Algebra.AbGroups.AbPushout (`ab_pushout_embedding_inl`, `ab_pushout_surjection_inr`, `functor_ab_pushout`) | `theories/Algebra/AbPushoutMaps.v` | 193 | reproved [101] |
| HoTT.Algebra.AbGroups.Coequalizer (`ab_coeq`, the cokernel of the difference) | `theories/Algebra/AbCoequalizer.v` | 125 | reproved [102] |
| HoTT.Algebra.AbGroups.Coequalizer (`functor_ab_coeq_id`, `functor_ab_coeq_compose`, `grp_iso_ab_coeq`, for any groups) | `theories/Algebra/GroupCoeq.v` | 125 | reproved [102] |
| HoTT.Algebra.AbGroups.FreeAbelianGroup | `theories/Algebra/FreeAbelianGroup.v` | 81 | reproved [103] |
| HoTT.Algebra.AbGroups.AbProjective | `theories/Algebra/AbProjective.v` | 40 | reproved [104] |
| HoTT.Algebra.AbGroups.AbelianGroup (`QuotientAbGroup`, section 5) | `theories/Algebra/QuotientGroup.v` | 333 | reproved (an instance on the quotient by any normal subgroup of an abelian group) |
| HoTT.Algebra.Rings.Ring (`rng_op`, `rng_op_op`) | `theories/Algebra/RingOpposite.v` | 913 | reproved [105] |
| HoTT.Algebra.Rings.Idempotent | `theories/Algebra/Idempotent.v` | 128 | reproved [106] |
| HoTT.Classes.isomorphisms.rings | `theories/Algebra/RingTransport.v` | 137 | reproved [107] |
| HoTT.Algebra.Universal.Operation | `theories/Algebra/UAOperation.v` | 219 | reproved [108] |
| HoTT.Classes.theory.ua_prod_algebra | `theories/Algebra/UAProduct.v` | 188 | reproved [109] |
| HoTT.Classes.theory.ua_isomorphic, Classes.theory.ua_homomorphism (`path_isomorphism`) | `theories/Algebra/UAIsomorphic.v` | 523 | reproved [110] |
| HoTT.Classes.categories.ua_category | `theories/Algebra/UACategory.v` | 82 | reproved [111] |
| HoTT.Algebra.ooGroup | `theories/Algebra/OoGroup.v` | 296 | reproved [112] |
| HoTT.Algebra.ooGroup (section `Subgroups`) | `theories/Algebra/OoGroupCoset.v` | 296 | adapted |
| HoTT.Algebra.ooAction, Algebra.Aut | `theories/Algebra/OoAction.v` | 27 | reproved [113] |
| HoTT.WildCat.Core (graphs through 1-functors) | `theories/Categories/WildCore.v` | 723 | reproved [114] |
| HoTT.WildCat.Core (strong 1-categories, morphism extensionality) | `theories/Categories/WildStrong.v` | 723 | reproved [114] |
| HoTT.WildCat.Core (initial and terminal objects) | `theories/Categories/WildInitialTerminal.v` | 723 | reproved [114] |
| HoTT.WildCat.Core (basepoint-preserving functors) | `theories/Categories/WildBasepointFunctor.v` | 723 | reproved [114] |
| HoTT.WildCat.Core (1-groupoids, epimorphisms, monomorphisms, sections, retractions) | `theories/Categories/WildGroupoid.v` | 723 | reproved [115] |
| HoTT.WildCat.Paths | `theories/Categories/WildPaths.v` | 126 | adapted [116] |
| HoTT.WildCat.Opposite, WildCat.Induced | `theories/Categories/WildOpposite.v` | 213 | adapted [117] |
| HoTT.WildCat.Universe | `theories/Categories/WildUniverse.v` | 170 | adapted [118] |
| HoTT.WildCat.EmptyCat, UnitCat, Sum | `theories/Categories/WildSum.v` | 144 | adapted |
| HoTT.WildCat.Prod | `theories/Categories/WildProd.v` | 287 | adapted [119] |
| HoTT.WildCat.Forall, Sigma | `theories/Categories/WildPiSigma.v` | 110 | adapted |
| HoTT.WildCat.Equiv (`HasEquivs`, inverses, identities and composites) | `theories/Categories/WildEquiv.v` | 719 | reproved [120] |
| HoTT.WildCat.Equiv (cancellation and movement) | `theories/Categories/WildEquivMove.v` | 719 | reproved [120] |
| HoTT.WildCat.Equiv (functors on equivalences, univalent wild 1-categories) | `theories/Categories/WildEquivFunctor.v` | 719 | reproved [120] |
| HoTT.WildCat.Equiv (the core, initial and terminal objects up to equivalence, bi-invertible morphisms) | `theories/Categories/WildEquivCore.v` | 719 | reproved [121] |
| HoTT.WildCat.Equiv, Universe, Prod, Induced (the `HasEquivs` instances) | `theories/Categories/WildEquivInstances.v` | 1267 | adapted [122] |
| HoTT.WildCat.Square | `theories/Categories/WildSquare.v` | 165 | reproved [123] |
| HoTT.WildCat.PointedCat | `theories/Categories/WildPointed.v` | 115 | adapted [124] |
| HoTT.WildCat.NatTrans (transformations, naturality, bundled natural transformations) | `theories/Categories/WildNatTrans.v` | 375 | reproved [125] |
| HoTT.WildCat.NatTrans (natural equivalences, pointed transformations) | `theories/Categories/WildNatEquiv.v` | 375 | reproved [126] |
| HoTT.WildCat.FunctorCat, Graph, Category | `theories/Categories/WildFunctorCat.v` | 272 | adapted [127] |
| HoTT.WildCat.Bifunctor (bifunctors, their actions and laws, equivalences and squares) | `theories/Categories/WildBifunctor.v` | 502 | reproved [128] |
| HoTT.WildCat.Bifunctor (flipping, composites, natural transformations, opposites) | `theories/Categories/WildBifunctorCompose.v` | 502 | reproved [129] |
| HoTT.WildCat.TwoOneCat, Paths (`is21cat_paths`), Universe (`is21cat_type`) | `theories/Categories/WildTwoOneCat.v` | 375 | reproved [130] |
| HoTT.WildCat.EquivGpd | `theories/Categories/WildEquivGpd.v` | 252 | reproved [131] |
| HoTT.WildCat.ZeroGroupoid (the wild category of 0-groupoids, its equivalences, induced 0-groupoids) | `theories/Categories/WildZeroGpd.v` | 333 | reproved [132] |
| HoTT.WildCat.ZeroGroupoid (products, the terminal 0-groupoid, pullbacks) | `theories/Categories/WildZeroGpdLimits.v` | 333 | adapted [133] |
| HoTT.WildCat.Yoneda (the hom-functor into types, `opyon`, `yon`) | `theories/Categories/WildYoneda.v` | 547 | adapted [134] |
| HoTT.WildCat.Yoneda (the hom-functor into 0-groupoids, `opyon_0gpd`, `yon_0gpd`) | `theories/Categories/WildYonedaZeroGpd.v` | 547 | adapted [135] |
| HoTT.WildCat.Adjoint (adjunctions, their natural equivalences, unit, counit, triangles) | `theories/Categories/WildAdjoint.v` | 408 | reproved [136] |
| HoTT.WildCat.Adjoint (adjunctions from a unit and counit, composites, natural equivalences, postcomposition) | `theories/Categories/WildAdjointBuild.v` | 408 | reproved [137] |
| HoTT.WildCat.Products (indexed products, uniqueness, the product functor, products in `Type` and `ZeroGpd`) | `theories/Categories/WildProducts.v` | 1069 | reproved [138] |
| HoTT.WildCat.Products (binary products, iterated products, the diagonal, binary products in `Type` and `ZeroGpd`) | `theories/Categories/WildBinProducts.v` | 1069 | reproved [139] |
| HoTT.WildCat.Products (the binary product bifunctor, its actions against projections and pairing) | `theories/Categories/WildBinProductsFunctor.v` | 1069 | reproved [140] |
| HoTT.WildCat.Products (the swap and the twist) | `theories/Categories/WildBinProductsSym.v` | 1069 | reproved [141] |
| HoTT.WildCat.Coproducts (indexed coproducts, the coproduct functor, coproducts in `Type`, coproducts to products) | `theories/Categories/WildCoproducts.v` | 454 | reproved [142] |
| HoTT.WildCat.Coproducts (binary coproducts, the bifunctor, duality, the swap, coproducts to products) | `theories/Categories/WildBinCoproducts.v` | 454 | reproved [143] |
| HoTT.WildCat.Pullbacks | `theories/Categories/WildPullbacks.v` | 244 | reproved [144] |
| HoTT.WildCat.EpiStable (epi-stable categories, lifts, mono-epi cancellation) | `theories/Categories/WildEpiStable.v` | 324 | reproved [145] |
| HoTT.WildCat.Monoidal (associators, unitors, triangle, pentagon, braidings, hexagons, monoidal and symmetric monoidal categories, naturality of the associator, opposites) | `theories/Categories/WildMonoidal.v` | 692 | reproved [146] |
| HoTT.WildCat.Monoidal (the braid as an equivalence, moving braids, naturality, the opposite braiding) | `theories/Categories/WildBraiding.v` | 692 | reproved [147] |
| HoTT.WildCat.Monoidal (the second hexagon, opposite monoidal and symmetric monoidal categories) | `theories/Categories/WildSymmetricMonoidal.v` | 692 | reproved [148] |
| HoTT.WildCat.Monoidal (Kelly's coherences, monoidal functors) | `theories/Categories/WildMonoidalCoherence.v` | 692 | reproved [149] |
| HoTT.WildCat.MonoidalTwistConstruction (the twist as an equivalence, its finer naturality, the move lemmas, the associator) | `theories/Categories/WildTwist.v` | 525 | adapted [150] |
| HoTT.WildCat.MonoidalTwistConstruction (the left unitor, triangle, pentagon, hexagon, monoidal and symmetric monoidal structures) | `theories/Categories/WildTwistMonoidal.v` | 525 | adapted [151] |
| HoTT.WildCat.MonoidalTwistConstruction (`twist_hex'`) | `theories/Categories/WildTwistHexagon.v` | 525 | adapted [151] |
| HoTT.WildCat.Products (the symmetric braiding, the associator, its projection laws, the right unitor and the triangle) | `theories/Categories/WildBinProductsAssoc.v` | 1069 | adapted [152] |
| HoTT.WildCat.Products (the pentagon, the hexagon, the cartesian monoidal and symmetric monoidal structures) | `theories/Categories/WildBinProductsMonoidal.v` | 1069 | reproved [153] |
| HoTT.WildCat.Monoidal (`ismonoidal_op'`, `issymmetricmonoidal_op'`) | `theories/Categories/WildMonoidalOp.v` | 692 | reproved [154] |
| HoTT.WildCat.Coproducts (the associator, copairing against it, the cocartesian monoidal and symmetric monoidal structures) | `theories/Categories/WildBinCoproductsMonoidal.v` | 454 | adapted [155] |
| HoTT.Algebra.Categorical.MonoidObject (monoid, commutative monoid, comonoid and cocommutative comonoid objects) | `theories/Categories/WildMonoidObject.v` | 317 | reproved [156] |
| HoTT.Algebra.Categorical.MonoidObject (`mo_co_op`, `cmo_coco_op`) | `theories/Categories/WildMonoidObjectOp.v` | 317 | reproved [157] |
| HoTT.Algebra.Categorical.MonoidObject (the monoid of maps into a monoid object, `mo_preserved`) | `theories/Categories/WildMonoidEnriched.v` | 317 | reproved [158] |
| HoTT.WildCat.Displayed (displayed graphs through displayed wild 1-categories, whiskering, `DMonic`, `DEpic`) | `theories/Categories/WildDisplayed.v` | 517 | reproved [159] |
| HoTT.WildCat.Displayed (the total category, `IsD1Cat_Strong`) | `theories/Categories/WildDisplayedTotal.v` | 517 | reproved [160] |
| HoTT.WildCat.Displayed (`IsD1Functor`, the total functor, identity, constant and composite displayed functors, products) | `theories/Categories/WildDisplayedFunctor.v` | 517 | reproved [161] |
| HoTT.WildCat.DisplayedEquiv (`DHasEquivs`, displayed inverses, `hasequivs_total`) | `theories/Categories/WildDisplayedEquiv.v` | 557 | reproved [162] |
| HoTT.WildCat.DisplayedEquiv (identities and composites of displayed equivalences) | `theories/Categories/WildDisplayedEquivCompose.v` | 557 | reproved [163] |
| HoTT.WildCat.DisplayedEquiv (cancellation, monic and epic displayed equivalences, movement, inverses) | `theories/Categories/WildDisplayedEquivLaws.v` | 557 | reproved [164] |
| HoTT.WildCat.DisplayedEquiv (`diemap` to `demap_inv`, displayed univalence, `isunivalent1cat_total`) | `theories/Categories/WildDisplayedEquivMaps.v` | 557 | reproved [165] |
| HoTT.WildCat.AbEnriched (`IsAbGroup_0gpd`, the operations as equivalences, cancellation and moves) | `theories/Categories/WildAbGroup0Gpd.v` | 344 | reproved [166] |
| HoTT.WildCat.AbEnriched (`IsGroupHom_0gpd`, `IsAbEnriched`, composition with sums, zero and negatives) | `theories/Categories/WildAbEnriched.v` | 344 | reproved [167] |
| HoTT.WildCat.EpiStable (`IsAbEpiStable`, `CatIsAbExact`, monos and epis as exact pairs with zero) | `theories/Categories/WildAbEpiStable.v` | 324 | reproved [168] |
| HoTT.WildCat.HomologicalAlgebra (the weak four lemmas, the two-by-three lemmas) | `theories/Categories/WildFourLemma.v` | 816 | reproved [169] |
| HoTT.WildCat.HomologicalAlgebra (the spider, incomplete snail and diamond lemmas) | `theories/Categories/WildDiagramLemmas.v` | 816 | reproved [170] |
| HoTT.WildCat.HomologicalAlgebra (the 3×3 lemmas) | `theories/Categories/WildThreeByThree.v` | 816 | reproved [171] |
| HoTT.WildCat.HomologicalAlgebra (the baby dragon lemmas) | `theories/Categories/WildBabyDragon.v` | 816 | reproved [172] |
| HoTT.Algebra.AbGroups.AbelianGroup (`equiv_path_abgroup`), with HoTT.Algebra.Groups.Group (`equiv_path_group'`) | `theories/Algebra/AbGroupPath.v` | 333 | reproved [173] |
| HoTT.Algebra.AbSES.Core (`AbSES'` to `iscomplex_abses`, `short_five_lemma`) | `theories/Algebra/AbSES.v` | 753 | reproved [174] |
| HoTT.Algebra.AbSES.Core (`abses_path_data_iso` to `path_abses`) | `theories/Algebra/AbSESPath.v` | 753 | reproved [175] |
| HoTT.Algebra.AbSES.Core (`isgraph_abses_path_data` to `hasmorext_abses`) | `theories/Algebra/AbSESWild.v` | 753 | reproved [176] |
| HoTT.Algebra.AbSES.Core (`equiv_path_abses_1` to `equiv_ptransformation_phomotopy`) | `theories/Algebra/AbSESPathData.v` | 753 | reproved [177] |
| HoTT.Algebra.AbSES.Core (`abses_endomorphism_trivial` to `hom_loops_data_abses`) | `theories/Algebra/AbSESLoops.v` | 753 | reproved [178] |
| HoTT.Algebra.AbSES.Core (`AbSESMorphism` to `absesmorphism_compose`) | `theories/Algebra/AbSESMorphism.v` | 753 | reproved [179] |
| HoTT.Algebra.AbSES.Core (`projection_split_iso` to `iff_abses_trivial_split`) | `theories/Algebra/AbSESSplit.v` | 753 | reproved [180] |
| HoTT.Algebra.AbSES.Core (`abses_from_inclusion` to the end), with HoTT.Algebra.AbGroups.AbelianGroup (`ab_kernel`, `ab_cokernel`) | `theories/Algebra/AbSESKernel.v` | 753 | reproved [181] |
| HoTT.Algebra.AbGroups.Biproduct (`functor_ab_biprod`, `functor_ab_biprod_embedding`, `functor_ab_biprod_surjection`, `direct_sum_swap`, `ab_biprod_twist`) | `theories/Algebra/BiprodFunctor.v` | 338 | reproved [182] |
| HoTT.Algebra.AbSES.DirectSum | `theories/Algebra/AbSESDirectSum.v` | 103 | reproved [183] |
| HoTT.Algebra.AbSES.Pullback (`abses_pullback` to `abses_path_pullback_projection_commsq`) | `theories/Algebra/AbSESPullback.v` | 501 | reproved [184] |
| HoTT.Algebra.AbSES.Pullback (`is0functor_abses_pullback` to `abses_pullback_pmap`) | `theories/Algebra/AbSESPullbackFunctor.v` | 501 | reproved [185] |
| HoTT.Algebra.AbSES.Pullback (`abses_pullback_id` to `abses_pullback_pconst`) | `theories/Algebra/AbSESPullbackLaws.v` | 501 | reproved [186] |
| HoTT.Algebra.AbSES.Pullback (`abses_pullback_projection_morphism` to `iscomplex_pullback_abses`) | `theories/Algebra/AbSESPullbackComplex.v` | 501 | reproved [187] |
| HoTT.Algebra.AbSES.Pullback (`equiv_hfiber_abses` to `equiv_hfiber_abses_pullback`) | `theories/Algebra/AbSESPullbackFiber.v` | 501 | reproved [188] |
| HoTT.Algebra.AbSES.Pushout (`abses_pushout` to `abses_path_pushout_inclusion_commsq`) | `theories/Algebra/AbSESPushout.v` | 453 | reproved [189] |
| HoTT.Algebra.AbSES.Pushout (`is0functor_abses_pushout` to `abses_pushout_pmap`) | `theories/Algebra/AbSESPushoutFunctor.v` | 453 | reproved [190] |
| HoTT.Algebra.AbSES.Pushout (`abses_pushout_trivial_morphism` to `abses_pushout_pcompose`) | `theories/Algebra/AbSESPushoutLaws.v` | 453 | reproved [191] |
| HoTT.Algebra.AbSES.BaerSum (`abses_baer_sum` to `baer_sum_distributive_pushouts`) | `theories/Algebra/AbSESBaerSum.v` | 279 | adapted [192] |
| HoTT.Algebra.AbSES.BaerSum (`abses_trinary_baer_sum` to `baer_sum_pullback`), with HoTT.Algebra.AbGroups.Biproduct (`ab_triagonal`, `ab_cotriagonal`) | `theories/Algebra/AbSESBaerAssoc.v` | 279 | adapted [193] |
| HoTT.Algebra.AbSES.Ext | `theories/Algebra/AbExt.v` | 177 | reproved [194] |
| HoTT.Algebra.AbSES.PullbackFiberSequence (`abses_pullback_inclusion_transpose_map` to `abses_pullback_inclusion0_map'`) | `theories/Algebra/AbSESPullbackPreimage.v` | 402 | reproved [195] |
| HoTT.Algebra.AbSES.PullbackFiberSequence (`cxfib'` to `equiv_path_hfiber_cxfib'`) | `theories/Algebra/AbSESPullbackFiberSeq.v` | 402 | adapted [196] |
| HoTT.Algebra.AbSES.PullbackFiberSequence (`hfiber_cxfib'_inhabited` to `isexact_abses_pullback`) | `theories/Algebra/AbSESPullbackExact.v` | 402 | reproved [197] |
| HoTT.Algebra.AbSES.SixTerm (`isexact_abses_sixterm_i` to `isexact_ext_contra_sixterm_iii`) | `theories/Algebra/AbSESSixTerm.v` | 248 | reproved [198] |
| HoTT.Algebra.AbSES.SixTerm (`isexact_ext_contra_sixterm_iv_mor` to `isexact_ext_contra_sixterm_v`) | `theories/Algebra/AbSESSixTermExt.v` | 248 | reproved [199] |
| HoTT.Spaces.FreeInt (`equiv_Z1_hom`, `Z1_mul_nat`, `ab_Z1_projective`), with HoTT.Algebra.AbGroups.AbelianGroup (`ab_mul`, `ab_mul_natural`) | `theories/Algebra/AbIntHom.v` | 71 | reproved [200] |
| HoTT.Algebra.AbSES.SixTerm (`cyclic'` to `ext_cyclic_ab`) | `theories/Algebra/AbExtCyclic.v` | 248 | reproved [201] |
| HoTT.Categories.Category.Sigma.Core, Sigma.OnObjects, Sigma.OnMorphisms, Subcategory.Full, Subcategory.Wide | `theories/Categories/SigmaCategory.v` | 422 | reproved [202] |
| HoTT.Categories.Category.Sigma.OnObjects (`sig_obj_as_sig` to `sig_obj_eq`) | `theories/Categories/SigmaCategoryIso.v` | 81 | reproved [207] |
| HoTT.Categories.Category.Sigma.Univalent | `theories/Categories/SigmaUnivalent.v` | 362 | reproved [203] |
| HoTT.Categories.Category.Sum, Functor.Sum, NaturalTransformation.Sum | `theories/Categories/SumCategory.v` | 189 | reproved [204] |
| HoTT.Categories.Category.Strict, DiscreteCategory, IndiscreteCategory | `theories/Categories/StrictCategory.v` | 103 | reproved [205] |
| HoTT.Categories.CategoryOfSections, CategoryOfSections.Core | `theories/Categories/SectionCategory.v` | 67 | reproved [206] |
| HoTT.Categories.Functor.Paths, Functor.Composition.Laws | `theories/Categories/FunctorPath.v` | 334 | reproved [208] |
| HoTT.Categories.Category.Prod, Functor.Prod.Core, Functor.Prod.Universal, NaturalTransformation.Prod | `theories/Categories/ProdCategory.v` | 347 | reproved [209] |
| HoTT.Categories.Cat.Core, Cat.Morphisms, InitialTerminalCategory.Core, .Functors, .NaturalTransformations, DualFunctor | `theories/Categories/CatPrecategory.v` | 394 | reproved [210] |
| HoTT.Categories.ProductLaws | `theories/Categories/ProductLaws.v` | 139 | reproved [211] |
| HoTT.Categories.ExponentialLaws.Law0, Law1.*, Law2.*, Law3.* | `theories/Categories/ExponentialLaws.v` | 399 | reproved [212] |
| HoTT.Categories.ExponentialLaws.Law4.Functors, Law4.Law, Tactics | `theories/Categories/ExponentialCurry.v` | 318 | reproved [213] |
| HoTT.Categories.Functor.Pointwise.Core, Pointwise.Properties, NaturalTransformation.Pointwise | `theories/Categories/FunctorPointwise.v` | 258 | reproved [214] |
| HoTT.Categories.Functor.Composition.Functorial.Core, .Attributes, Functor.Prod.Functorial, NaturalTransformation.Composition.Functorial, FunctorCategory.Functorial | `theories/Categories/FunctorComposeFunctor.v` | 242 | reproved [215] |
| HoTT.Categories.Adjoint.Paths | `theories/Categories/AdjunctionPath.v` | 80 | reproved [216] |
| HoTT.Categories.Adjoint.Composition.Core, Adjoint.Dual | `theories/Categories/AdjunctionCompose.v` | 121 | reproved [217] |
| HoTT.Categories.Adjoint.Composition.IdentityLaws, .AssociativityLaw, .LawsTactic | `theories/Categories/AdjunctionComposeLaws.v` | 149 | reproved [218] |
| HoTT.Categories.Adjoint.Hom, Adjoint.HomCoercions | `theories/Categories/AdjunctionHom.v` | 319 | reproved [219] |
| HoTT.Categories.Adjoint.Pointwise | `theories/Categories/AdjunctionPointwise.v` | 179 | reproved [220] |
| HoTT.Categories.Adjoint.Functorial.Parts, Functorial.Laws (`left_morphism_of`, `right_morphism_of`, `left_composition_of`, `right_composition_of`) | `theories/Categories/AdjunctionMate.v` | 319 | reproved [221] |
| HoTT.Categories.Adjoint.Functorial.Parts, Functorial.Laws (the `_nondep` forms, `left_identity_of`, `right_identity_of`) | `theories/Categories/AdjunctionConjugate.v` | 319 | reproved [221] |
| HoTT.Categories.Adjoint.Functorial.Core | `theories/Categories/AdjunctionFunctorial.v` | 60 | reproved [222] |
| HoTT.Categories.GroupoidCategory, GroupoidCategory.Core, .Morphisms, .Dual | `theories/Categories/GroupoidCategory.v` | 139 | reproved [223] |
| HoTT.Categories.CategoryOfGroupoids | `theories/Categories/GroupoidCat.v` | 24 | reproved [224] |
| HoTT.Categories.FundamentalPreGroupoidCategory, HomotopyPreCategory | `theories/Categories/FundamentalPregroupoid.v` | 152 | reproved [225] |
| HoTT.Categories.Structure.Core, Structure.IdentityPrinciple, Structure.Notations, Structure.Utf8 | `theories/Categories/Structure.v` | 391 | reproved [226] |
| HoTT.Categories.NaturalTransformation.Composition.Laws (`associator_1`, the `left_identity_natural_transformation`s and `right_identity_natural_transformation`s), NaturalTransformation.Isomorphisms (`iso_whisker_r`) | `theories/Categories/FunctorUnitors.v` | 198 | reproved [227] |
| HoTT.Categories.Pseudofunctor.Core, Pseudofunctor.RewriteLaws, InitialTerminalCategory.Pseudofunctors | `theories/Categories/Pseudofunctor.v` | 462 | reproved [227] |
| HoTT.Categories.Pseudofunctor.Identity, Pseudofunctor.FromFunctor | `theories/Categories/PseudofunctorCat.v` | 245 | reproved [228] |
| HoTT.Categories.PseudonaturalTransformation, PseudonaturalTransformation.Core | `theories/Categories/PseudonaturalTransformation.v` | 230 | reproved [229] |
| HoTT.Categories.LaxComma.CoreParts | `theories/Categories/LaxComma.v` | 261 | reproved [230] |
| HoTT.Categories.LaxComma, LaxComma.Core, LaxComma.CoreLaws, LaxComma.Notations, LaxComma.Utf8 | `theories/Categories/LaxCommaLaws.v` | 706 | reproved [231] |
| HoTT.Categories.Grothendieck.PseudofunctorToCat (`Pair`, its morphisms, `compose`, `identity`) | `theories/Categories/Grothendieck.v` | 46 | reproved [232] |
| HoTT.Categories.Grothendieck.PseudofunctorToCat (the helpers, `category`, `pr1`), Grothendieck.ToCat, DependentProduct | `theories/Categories/GrothendieckLaws.v` | 323 | reproved [233] |
| HoTT.Categories.Profunctor, Profunctor.Core, Profunctor.Identity, Profunctor.Representable, Profunctor.Notations, Profunctor.Utf8; HomFunctor (`hom_functor`, `contravariant_hom_functor`) | `theories/Categories/Profunctor.v` | 164 | reproved [234] |

Notes:

1. (the thirteen classes the map names and, since 2026-10-17, `Sup` for indexed suprema, of the module's operation, law and comparison classes; `Bot`, `Neg`, `Inv` after Mathlib; since 2026-10-21 `Recip`, curried over the apartness proof rather than on upstream's `ApartZero` subtype; no coercions between operation kinds)
2. (`hierarchy_scope`, never opened globally; chained inequalities, operator sections and the order hints dropped; since 2026-10-21 every numeral through a `Number Notation` and the operations' argument scopes, Quince's own)
3. (`IsEquivRel`, `IsPreOrder`, `IsPartialOrder`, `IsTotalOrder`, `IsStrictOrder` as propositions over `Le`/`Lt`; totality merely, where upstream's `TotalRelation` is a sum; set-ness of a partial order derived, not assumed; asymmetry of a strict order derived)
4. (`IsApart` and `IsTightApart` as propositions over `Apart`; set-ness derived under Funext; the tight apartness of decidable paths original)
5. (the operation, unit and inverse are explicit arguments, not the `SgOp`, `MonUnit`, `Inverse` classes; laws stated directly; cancellation and inverse lemmas from `Classes.theory.groups` in the form Ring.v needs)
6. (semiring and ring noncommutative with both distributive laws, after Mathlib; commutative ring a refinement of ring; zero-product law in Mathlib's positive form; left cancellation in an integral domain, from `Classes.theory.integral_domains`, added 2026-10-17 for the rationals; the two-element ring as example)
7. (the inverse is `Recip`, curried over the apartness proof, since 2026-10-21, the total `Inv` before; a decidable field passes to it through `recip_of_inv`; strong extensionality through the parent `IsApartRing` since 2026-10-18, stated directly before; a decidable field with decidable paths is a field and an integral domain, original; the two-element field as example)
8. (a property class `IsApartRing` over `IsRing` and `IsApart`, taking the two extensionality fields out of `IsField`; translation, negation and differences for any apartness ring rather than a field; the decidable case moved from `Field.v`)
9. (restated: `recip x a` with the apartness proof as an argument, not a point of upstream's subtype (since 2026-10-21; the total `Inv` with apartness hypotheses before); the reciprocal's independence of the proof (`field_recip_path`) and cancellation by an element apart from zero added)
10. (property classes over Quince's `IsTightApart`, `IsStrictOrder` and `IsPartialOrder`; mixed transitivity stated for pseudo-orders; an example on `Unit` added)
11. (restated: for rings over `IsApartRing`, so the partial subtraction field is dropped and strong extensionality of multiplication comes from the apartness ring)
12. (one class `IsLatticeOrder` on `IsPartialOrder`; the algebraic `IsLattice` through `islattice_of_absorb`, as a definition)
13. (restated: `Recip` curried over the apartness proof rather than on the subtype (since 2026-10-21; the total `Inv` before); halves as `cof_half`; over `IsField`, `IsPseudoOrderedRing` and `IsLatticeOrder`)
14. (restated: from Quince's `IsOrderedField` with decidable trichotomy rather than a decidable strict order; minimum and maximum by cases on the trichotomy)
15. (`IsOrderedRing`, `IsStrictOrderedRing`, `IsOrderedField`, `IsArchimedeanField` in the shape of Mathlib's `IsOrderedRing`, `IsStrictOrderedRing`, `LinearOrderedField`: a partial order and a strict order coupled by x < y iff x ≤ y and not y ≤ x, decidable trichotomy; the Archimedean property through `of_nat` original; the laws of `of_nat` into a semiring moved here from `Numbers/Nat` on 2026-10-17)
16. (instances on the kernel's `nat` proved by its `Spaces.Nat.Core` lemmas; initiality as preservation and uniqueness for `of_nat`, not a `NaturalsToSemiRing` class; distance as the sum of truncated differences with upstream's specification as a lemma)
17. (order by the sign of the difference, decidable by computation; `IsStrictOrderedRing`, `IsTotalOrder`, trichotomy, tight apartness)
18. (module Frac: the fraction record, its equivalence, the operations and their respect proofs)
19. (over `Numbers/Int` with a positive denominator, not an arbitrary integral domain with a nonzero one; `Q` the kernel's `Colimits.Quotient`, operations by `Quotient_rec2`; respect proofs one cancellation and `int_ring`)
20. (decidable paths by a Boolean test descended to the quotient, no univalence; the inverse by the sign of the numerator keeps the denominator positive; `IsDecField` with no axiom, `IsField` and `IsIntegralDomain` under Funext by Hierarchy/Field)
21. (`IsWellFounded R` over a relation like `IsEquivRel`; well-founded induction and recursion with its computation rule, asymmetry, pullback along a map, subrelations and the well-foundedness of `<` on `nat` original, with the statements of HoTT Book 10.3 and UniMath Combinatorics.WellFoundedRelations)
22. (Extensional, IsOrdinal, Ordinal, Isomorphism and its groupoid laws, equiv_path_Ordinal, path_Ordinal)
23. (`IsOrdinal A` over the operation class `Lt`, a strict order by Hierarchy/Orders; `OrderIso` over `Lt` instead of a sigma of types with relations; paths characterised first for variable carriers, then transported to the record; `Empty`, `Unit`, `nat` as examples)
24. (IsSimulation, isinjective_simulation, simulation_is_minimal, path_simulation, is_simulation_isomorphism, ishprop_Isomorphism, ishset_Ordinal, isordinal_simulation, resize_ordinal)
25. (identity and composition added; well-foundedness along a simulation by the pullback and subrelation lemmas of WellFounded.v, not a fresh induction; `isordinal_equiv` transports along an equivalence without resizing, the relation staying in its universe)
26. (initial_segment, in_, out, initial_segment_property, is_simulation_out, isinjective_initial_segment, equiv_initial_segment_simulation, path_initial_segment_simulation)
27. (no `PropResizing`: the segment's carrier lives in the join of the carrier's and the relation's universes; injectivity by transporting a simulation along a path of ordinals; the isomorphism stated from the segment at `a` to the one at `f a`)
28. (lt_Ordinal, is_mere_relation_lt_on_Ordinal, bound, bound_property, isembedding_initial_segment, Ordinal_is_ordinal, isomorphism_to_initial_segment, ordinal_initial)
29. (no `PropResizing`: the definition of `<` makes Rocq infer that an ordinal's relation shares its carrier's universe, `lt_Ordinal@{u u0} : Lt@{u u} Ordinal@{u0 u0}` with `u0 < u`; otherwise the upstream proofs)
30. (no `PropResizing`: the carrier is the kernel's `Colimits.Quotient` of the index type by "the two initial segments are order isomorphic", small and equal to the path relation under Univalence, in place of the resized image; the order stated with `OrderIso` for the same reason; `le_Ordinal` an instance, a proposition under Funext)
31. (a class over a map between carriers with explicit operations, after Hierarchy/Monoid, not a wild-category morphism of bundled groups)
32. (kernel and image as predicates with subgroup instances; injectivity iff trivial kernel as one equivalence of statements)
33. (normality a class over a subgroup predicate; the coset relation with relation instances; a normalising tactic for group words, original)
34. (the kernel's set quotient by the coset relation with explicit operations; the universal property as a map, a homomorphism instance and uniqueness; effectiveness under Univalence)
35. (the group form H/(H∩N) ≃ HN/N of the universal-algebra statement; products described explicitly; injectivity by effectiveness under Univalence)
36. (modules over a commutative ring in place of abelian groups, so two more relations move scalars across the tensor; the relations as the image of a homomorphism from the free module of `Tensor/FreeModuleOn` on them, rather than the subgroup a family generates; bilinearity from the relations)
37. (the induced homomorphism through `qm_rec` and `fm_rec`, vanishing on the relations by `fm_hom_ext`; induction over sums of pure tensors by induction on formal sums; uniqueness and extension of homomorphisms agreeing on pure tensors)
38. (`f ⊗ g` for module homomorphisms, identities and composites by uniqueness; the swap, its own inverse, as an equivalence; naturality of the swap as an example; `tensor_map_ext`, pointwise equal homomorphisms inducing equal maps, original, added 2026-10-19 for `Tensor/KroneckerProduct`)
39. (the ring and its scalar action in place of the integers: `R ⊗ M ≃ M` by `r ⊗ m ↦ r m` with inverse `m ↦ 1 ⊗ m`, and `M ⊗ R ≃ M` through the swap)
40. (the twist `A ⊗ (B ⊗ C) → B ⊗ (A ⊗ C)` from a family of induced homomorphisms, bilinear in the family by induction over pure tensors and its own inverse by uniqueness twice; the associator as swap, twist, swap)
41. (the coset space of a subgroup predicate over explicit operations; each class equivalent to the subgroup by left translation; finite under Univalence by the kernel's `finite_quotient`)
42. (`fcard_quotient` and `finadd_const` over the coset space; the order of a quotient group as the index, with the product form instead of division)
43. (powers by the kernel's `int_iter` of left multiplication; uniqueness of the homomorphism from the integers added; finite sums as `sum_fin`)
44. (the quotient by the principal ideal `multiples_of n` of `IdealGenerated`, not a cokernel; generation by the class of 1 and the maps out added)
45. (the kernel's `Quotient` of an inductive one-step reduction instead of a truncated coequalizer; the inverse of a word by recursion)
46. (the extension to words as the free-monoid fold; the free group on any type; generation, functoriality and `IsFreeGroup` left out)
47. (the quotient of the free group by the normal closure of the relators, not a coequalizer of groups; finite presentations left out)
48. (a class over the operation classes rather than a record of bundled rings; isomorphisms as equivalences with the class; `ringhom_npow` is original, from `Hierarchy/Power`'s `npow_map`)
49. (ideals as predicates with instances; preimages and the commutative case added; products, quotients of ideals and annihilators left out)
50. (over the quotient group with operation-class instances; the kernel of the projection under Univalence and the commutative case added)
51. (operation-class instances on the product type over the biproduct of the additive groups; the commutative case and uniqueness of the pairing added)
52. (coprime as one in the sum of the ideals; injectivity on the quotient by the intersection directly under Univalence, not through the first isomorphism theorem; `chinese_remainder_prod` left out)
53. (a class over the operation classes; well-definedness in both arguments at once by `cring_paths`; powers left out)
54. (inverses given as a function, made multiplicative by uniqueness of inverses; uniqueness of the induced map against any homomorphism agreeing on the ring)
55. (a class over the operation classes with a `Scalar` action class, not a record over bundled abelian groups; scalars over finite sums added; the pointwise module of functions from any type added, which `FreeModule`, `Matrix` and `Tensor/TensorArray` instantiate; right modules left out)
56. (a class on maps; scalar multiplication over a commutative ring as a homomorphism added; the wild category of modules left out)
57. (over the quotient group with operation-class instances; the kernel of the projection under Univalence and the universal property added; the first isomorphism theorem as injectivity and the surjective case)
58. (vectors as functions on `Fin n` under Funext rather than lists of length `n`; sums with one nonzero term over `sum_fin`; the decomposition in the basis added)
59. (matrices as functions on `Fin m` and `Fin n` under Funext rather than vectors of vectors; sums as `sum_fin`, associativity by `sum_fin_swap`)
60. (the ring of square matrices as an instance; the action on vectors, its laws, and the correspondence with homomorphisms of free modules over a commutative ring original, after Mathlib `Matrix.toLin'`, `LinearMap.toMatrix'`)
61. (most laws hold by `idpath` on functions; the trace of a product of rectangular matrices; triangular matrices and minors left out)
62. (restated: a symbol has a finite arity `n` with arguments indexed by `Fin n`, as in Coq-HoTT's `Classes.interfaces.ua_algebra`, rather than an arbitrary type of positions, so that quotient algebras exist without choice; the signature of pointed magmas and the algebra of natural numbers added as examples)
63. (restated: finite arities; the wild-category instances left out; the inverse of a homomorphism whose maps are equivalences proved by `equiv_inj`)
64. (restated: finite arities; the equivalence relation as Hierarchy's `IsEquivRel`, which includes being a family of propositions)
65. (restated: finite arities; agreement of homomorphisms on variables as a lemma and uniqueness of the extension added)
66. (restated: finite arities, uncurried; equivalence relations as Hierarchy's `IsEquivRel`; compatibility of the kernel by function extensionality rather than induction on curried arguments; equality as a congruence added)
67. (operations by `fin_quotient_rec` rather than recursion on a list of sorts; the isomorphism when related elements are equal by an explicit inverse, without Univalence; uniqueness of the descended homomorphism added)
68. (restated: finite arities, uncurried; closure of the image by `fin_merely_choice`; isomorphisms as a class bundling the homomorphism property; paths of subalgebras under Univalence left out)
69. (restated: isomorphisms as `IsUAIso` under Funext, the paths of algebras under Univalence left out; the homomorphism property on classes of representatives by `fin_quotient_ind_hprop`, so no step needs Univalence)
70. (restated: the classes meeting the subalgebra as the image of the homomorphism from the subalgebra to the quotient rather than through `in_class`; Univalence only for injectivity; stated as `IsUAIso`)
71. (restated: the congruence on the finer quotient as the kernel of the surjection, shown under Univalence to relate classes of related elements, so the theorem is the surjective first isomorphism theorem without transport along a path of algebras; stated as `IsUAIso`)
72. (moved out of Hierarchy/Monoid on 2026-10-21, defect S16-5; explicit operation, unit and inverse as there; `group_eq_of_op_inv` added, the one statement of "`x - y = 0` gives `x = y`")
73. (initiality as uniqueness of `of_int` among maps with `IsRingHom`, not an initial object of a wild category of bundled rings; integer multiples as IntPower's `pow` in the additive group; `ringhom_of_nat` added)
74. (classes `IntegersToRing` and `IsIntegers` over the operation classes, the targets all rings rather than commutative ones, the order `IsStrictOrderedRing` without an apartness; `Int` a model through `of_int`; lemmas that map a model into `Int` take it in `Set`, since `IsRing` is not cumulative; `from_int_stmt` not ported)
75. (by the decomposition of every element into `of_nat n` or `- of_nat n` through `Int`, not through a model of the naturals; `nat_int`'s statements for a model of the integers only; induction and biinduction as definitions, the order total, trichotomous and decidable)
76. (one definition through `Int`'s `int_abs`, not a class of choices; uniqueness of the natural in place of uniqueness of the choice)
77. (characteristic zero the property class `IsCharZero`, every `of_nat (S n)` nonzero; the targets decidable fields; the map is `LocalizationRec`'s `loc_rec` over `RationalsLocalization`'s localisation, not a class field)
78. (classes `RationalsToField` and `IsRationals` after `Algebra/Integers`, the order `IsOrderedField`; uniqueness, equivalence of models and the retract re-proved on the pattern of Classes.theory.integers, which upstream has for the integers only)
79. (the order through `of_Q` and `Numbers/OfQOrder`; `RoundUpStrict` stated for any ordered ring, a model's instance by bounded search over `Q_archimedean`; averages by `linarith`; the lemmas on `Q+` and the absolute value not ported here, left to inventory node 3)
80. (names Quince's: `binnat_of_nat`, `nat_of_binnat` for `binary`, `unary`; `nat_of_binnat` a function preserving the operations rather than the inverse of the equivalence; decidable paths proved by digits before the laws, so set-ness comes from them; the laws are `IsSemiRing`'s and the two commutative monoids')
81. (`IsTotalOrder` and `IsStrictOrder` with the compatibility laws as lemmas, for upstream's `FullPseudoSemiRingOrder`; the decidable apartness, as for `nat`; `binnat_sub` with its two laws for `CutMinus` and `CutMinusSpec`; multiplicative cancellation through trichotomy)
82. (targets all semirings; the map by addition alone, `1 + (f n + f n)`, so it is `of_nat` after `nat_of_binnat` with no rearranging and `f_suc` is not needed; initiality as uniqueness among maps preserving 0, 1 and +, as `Numbers/Nat` states it, with no `NaturalsToSemiRing` class)
83. (`Qpos` the subtype `{e : Q & 0 < e}` over `Numbers/Rationals`, moved from `Numbers/ConstructiveReals`, with no operation instances; halves, thirds and differences as functions, not division in `Q+`; the common part of two is half their minimum)
84. (the relation `within`, since `close` is `Numbers/ConstructiveReals`' for ordered fields; reflexivity and symmetry fields of `IsPreMetric` stated directly; no `Univalence`; `approx_limit_unique` for `limit_unique`)
85. (closeness `- e < q - r < e` as upstream; roundedness through `Q_max (q - r) (r - q)` for the absolute value; separation by trichotomy, with no apartness; inequalities by `linarith`)
86. (the relation `within`; a product's roundedness by a case split on the larger index, upstream taking the join and the meet of the remainders, and its converse through each factor's roundedness, so no mereness hypothesis; `arrow_lim` as `lim_pointwise`; only the function space's separation uses `Funext`; no `Univalence`)
87. (classes `IsNonExpanding`, `IsLipschitz`, `IsUniform`, `IsPremetricContinuous`, the last apart from `Topology/`'s `IsContinuous`; names conclusion first, so upstream's `nonexpanding_lipschitz` is `lipschitz_nonexpanding`; `continuous_compose` as `premetric_continuous_compose`, apart from `Topology/Space`'s; constants over a premetric space rather than a reflexive closeness; the diagonal unnamed, not `BinaryDup`; Lipschitz moduli through `qpos_div` of `Numbers/QPos`; `lipschitz_lim_lipschitz` as `lipschitz_lim`, over a rounded domain rather than a premetric space)
88. (`Q_abs q` defined as `Q_max (- q) q`, where upstream assumes an `Abs` operation characterised on each sign, so `Qabs_is_join` holds by definition; names subject first, `Qabs_le_raw` as `Q_le_abs`, `Q_triangle_le` as `Q_abs_triangle`, `pos_of_Q` as `qpos_of_Q`; `Q_abs_lt_iff` new; inequalities by `linarith`)
89. (`map2` is HoTT's `functor_prod`; the uncurried map written `fun p => f (fst p) (snd p)`; pairing over a premetric space rather than a reflexive closeness; names conclusion first; the larger and smaller indices `qpos_max` and `qpos_min`)
90. (closeness and the premetric space stated for the carrier of every subset of `Hierarchy/Subsets`, the interval `Interval a b` one instance; `Interval_restrict_pr` as `interval_restrict_in`)
91. (`Qclose_alt` as `within_Q_iff_abs`; meet and join `Q_min` and `Q_max`, their cases closed by `linarith`; `Qpos_upper e` as `QposUpper e`, a subset carrier; the inverse's constant `qpos_div qpos_one (qpos_mult e e)`, its proof bounding `|1/a - 1/b| * (a * b) = |b - a|` below by `|1/a - 1/b| * (e * e)`)
92. (`grp_commutator` as `commutator`, `subgroup_commutator` as `commutator_subgroup`, the generators `commutators_of`; inclusions and equalities of predicates as functions and pairs of them; products of subgroups Algebra/SecondIsomorphism's `products`, the second factor normal; `subgroup_eq_commutator_grp_op` not ported, Quince having no opposite group; identities by `group_paths`)
93. (the derived quotient is the abelianisation, upstream's higher inductive `abel` not built; `IsAbelianization` as existence and uniqueness of factorisations through homomorphisms into abelian groups, upstream's equivalence of precomposition unfolded; the comparison map an equivalence by adjointification; functor laws pointwise)
94. (the cyclic subgroup generated by `fun x => x = g`, not by fibres of a map from `Unit`; reflection by an injective homomorphism; the centraliser of a subset untruncated, a proposition under `Funext`)
95. (`IsPerfect` as every element of the abelianisation its unit; `IsSimpleGroup` with triviality and maximality stated inline; the simple non-abelian case without Univalence; `isperfect_abelian_trivial` new)
96. (the pullback is the subgroup of the direct product cut out by `f ∘ fst = g ∘ snd`, not the kernel's `Pullback` with a group structure; group isomorphisms are homomorphisms that are equivalences; `haspullbacks_group` left out)
97. (the quotient of `B` by the normal closure of the `f a · (g a)⁻¹`, not an amalgamated free product over `A * A`; the universal property without `Funext`)
98. (a presented group over generators `H + K`, not a higher inductive type built from coequalisers on lists; the unit relators left out as consequences; the word induction principles and the wild-category coproduct instance left out; the free product the amalgamation over the trivial group, as upstream)
99. (exactness for groups through KernelImage's kernel and image, upstream's `IsExact (Tr (-1))`; contractible pointed ends are the trivial group, embeddings injective maps; `equiv_grp_isexact_kernel` the iff with `injective_kernel_trivial`, without `Univalence`; the surjective end new)
100. (the pullback abelian as an instance on GroupPullback's; stability of epimorphisms stated for surjections, proved for groups, without `Univalence`; the wild-category instances left out)
101. (uniqueness for any homomorphism restricting to the two maps, in place of `ab_pushout_rec_beta`; embeddings injective maps; `path_ab_pushout` is QuotientGroup's `qclass_path_coset`)
102. (the abelian coequaliser is GroupCoeq's with an abelian instance, not a second quotient; upstream's cokernel of `-f + g` appears as the equality of the relators' normal closure with the image of `a ↦ f a - g a`; maps, induction and functoriality are GroupCoeq's, for any groups)
103. (the universal property over carriers with explicit operations, as `IsAbelianization`; the free abelian group the derived quotient of the free group, freeness proved directly, as Quince has no class of free groups; the functor instances left out)
104. (the class over carriers with explicit operations rather than bundled groups in one universe; `isabprojective_unit` new)
105. (an instance `mult_op` of `Mult` on the same carrier, with the opposite semiring, ring and commutative ring as instances of the predicates, rather than a bundled ring; `mult_op_comm` new)
106. (classes over the operation classes; orthogonality is the two equations alone, the elements' idempotence a hypothesis of each lemma rather than a parameter of the class; `npow_idempotent` for `npow e (S n)` in place of `1 <= n`; the two products of an idempotent with its complement as lemmas of their own)
107. (paths of `Hierarchy/AlgebraStructures`' bundled `SemiRing`, `Ring` and `CommutativeRing` in place of a Σ-type of operations; proved by `equiv_induction` rather than by computing transports; `iso_leibnitz` as `semiring_transport`, `ring_transport` and `cring_transport`; `path_cring` new)
108. (curried operations with any result type, the recursion peeling the last argument, which `Fin n.+1 = Fin n + Unit` gives, in place of `fshead`, `fstail` and `cons_dom`; `Build_UAlgebra_curried` new)
109. (the operations of the product defined at once on a family of arguments rather than by recursion on the symbol's type; `uahom_proj_prod_mapin` new)
110. (the transport of an operation along a family of equivalences computed once for its family of arguments; `UAIsomorphic` over `IsUAIso` of `UASubalgebra`; paths of isomorphisms by their maps alone, every carrier being a set)
111. (onto Quince's `PreCategory`, composition in diagrammatic order; `IsUnivalent` through `isequiv_homotopic` and the equivalence of `UAIsomorphic`)
112. (the action on loops written out as `loops_fun`, conjugated `ap`, with its laws proved once for pointed maps, rather than the wild-category functor `loops`; the wild-category instances and `group_to_oogroup` left out)
113. (the connectedness of `pBAut X` proved directly; the action of an element by transport, its laws, the trivial and tautological actions and `equiv_aut` added)
114. (`IsGraph` and `Is01Cat` are section 7's `Hom`, `CatId` and `CatComp`, composition in diagrammatic order with every law restated; `$==` a notation for the hom of the hom-type rather than the definition `GpdHom`, since `Hom` is a definitional class; `IsInitial`, `IsTerminal` and `path_hom` renamed `IsWildInitial`, `IsWildTerminal` and `path_mor`; `GpdHom_path` is `Hom_path`)
115. (statements mirrored into diagrammatic order and named after the kernel's path-groupoid lemmas, so Coq-HoTT's `gpd_V_hh` is `gpd_hh_V`; the movement lemmas are the kernel's twelve; `Epi` and `Mono` without the coercion to `Hom`)
116. (the path graph a definition with operations exported rather than global; `is21cat_paths` left for wild categories (b); `hasmorext_paths` and `hom_path_paths` added)
117. (`op` renamed `wild_op`, without the `^op` notation; the induced structures definitions rather than local instances; `hasequivs_induced` left for (b))
118. (`hasequivs_type`, `catie_isequiv`, `hasmorext_core_type` and `is21cat_type` left for wild categories (b); `isinitial_zero` and `isterminal_unit` renamed `isinitial_empty_type` and `isterminal_unit_type`)
119. (`hasequivs_prod` and `isequivs_prod` left for wild categories (b); `is1functor_prod_is1functor` proves its coherence with the diagrammatic bifunctor square)
120. (fields and laws in diagrammatic order; no coercion from equivalences to morphisms, `cate_fun` written out; `compose_cate f g` is f then g; the lemmas Coq-HoTT derives in the opposite category, `cate_isretr`, `cate_inverse_retr`, `compose_cate_assoc_opp`, `compose_cate_idr`, `cate_epic_equiv` and half the movement lemmas, proved directly; the cancellations named for the diagrammatic composite, so Coq-HoTT's `compose_V_hh` is `compose_hh_V`)
121. (the terminal statements proved directly rather than from the initial ones in the opposite; `hasmorext_core` takes its hypothesis as an explicit argument)
122. (the fields given as terms over Quince's classes; `catie_isequiv` a hint as upstream; the instances of `core Type` left out)
123. (a square is a 2-cell from top then right to left then bottom, so its statement is mirrored; `gpdhom_square` used wherever a square is passed as a 2-cell, since `Square` would otherwise be read as a graph; `hinverse` and `vinverse` take equivalences as explicit arguments and are stated outside the section)
124. (`zero_morphism` is the morphism to zero followed by the one out of it; `Build_IsPointedFunctor'` builds the equivalences explicitly where Coq-HoTT uses `rapply`)
125. (composition diagrammatic, so `trans_comp alpha gamma` is `alpha` then `gamma`; the naturality square stated as the diagrammatic 2-cell; `NatTrans`, `nattrans_id`, `nattrans_comp`, `nattrans_prewhisker`, `nattrans_postwhisker` and `nattrans_op` renamed `WildNatTrans` and `wild_nattrans_*`, since section 7 has `NatTrans`; no coercion from naturality proofs to their squares; `trans_prewhisker` for a non-dependent codomain)
126. (`natequiv_compose alpha beta` is `alpha` then `beta`; `nattrans_natequiv` renamed `wild_nattrans_natequiv`; `Build_NatEquiv'` names its instance argument; `natequiv_op` and `natequiv_inverse` built from projections rather than by destructing, so `hasequivs_fun01` computes; the notations `^*$` and `$@*` left out)
127. (`Graph` and `Category` renamed `WildGraph` and `WildCategory`; `is01cat_fun01` split into `catid_fun01` and `catcomp_fun01`; `fun01_compose F G` and `fun11_compose F G` are `F` then `G`)
128. (composition diagrammatic, so the two coherence fields are mirrored and swap names: Quince's `fmap11_is_fmap10_fmap01` is Coq-HoTT's `fmap11_is_fmap01_fmap10`; `fmap01_comp`, `fmap10_comp` and `fmap11_comp` take the morphisms in diagrammatic order; `Build_Is0Bifunctor''` passes `is0functor_prod_is0functor` explicitly)
129. (the instances built as terms with their functor instances explicit, where Coq-HoTT uses `change` and `exact _`; `is0bifunctor_op'` and `is1bifunctor_op'` definitions rather than instances, as `is0functor_op'` is; `nattrans_flip` renamed `wild_nattrans_flip`)
130. (every law mirrored into diagrammatic order, the unitor fields named for the Quince unit law they make natural; `is21cat_paths` by path induction, its whiskerings being `ap`, where Coq-HoTT cites `pentagon`, `triangulator` and the whiskering lemmas; `is21cat_type` proves the associator's naturality directly)

On 2026-10-17 the thirty-one files that imported `canonical_names` only
for its classes and notations (the `StatsBook/` directory, `Reals/Axioms`,
`Ring`, `Order`, `Experiments/SpecEquiv`) switched to these two files,
each gaining a `Local Open Scope hierarchy_scope` line; `Reals/Axioms`
states its eight ring laws as plain universal statements instead of
Coq-HoTT's law classes.
131. (the proofs written as terms where Coq-HoTT uses tactics; `issurjinj_idmap`, the identity an equivalence, added; `isesssurj_iff_commsq` and `issurjinj_iff_commsq` pass the transported instance by name where Coq-HoTT uses `srapply` and `exact _`)
132. (the record's fields renamed `zerogpd_carrier` and `*_zerogpd_carrier`, as `WildGraph`'s are; the graph, identities and composites given directly as `Fun01` and transformations rather than induced from `WildGraph`; 2-cells composed diagrammatically, `trans_comp p q`; `equiv_fun_0gpd` through `cate_fun`; `isequiv_0gpd_issurjinj` from `surjinj_inv` and its two transformations of `WildEquivGpd`)
133. (morphisms of 0-groupoids written `hom G H` and composites `cat_comp f g`, `f` then `g`; `cate_prod_0gpd` moves the transport along `ap ie` with `transport_compose` before destructing `eissect`; `is_terminal_unit_0gpd` an instance of `IsWildTerminal`)
134. (`opyon a` sends `f` to postcomposition `cat_comp g f`, the hom-functor's action `f1` then `g` then `f2`; `fun01_hom`, the bifunctor instances and `yoneda_isinj` pass the opposite's instances explicitly, which instance search does not find through `wild_op`; `opyon_equiv` proved directly with `isnat_natequiv` where Coq-HoTT goes through `GpdHom_path`)
135. (as 134; the 0-groupoid composites written with `gpd_comp (A := F a)`, since `$@` alone elaborates in the category; `natequiv_opyon_equiv_0gpd` gives its naturality as `is1natural_opyoneda_0gpd` by name)
136. (`Adjunction` renamed `WildAdjunction`, since section 7 has `Adjunction`; Coq-HoTT's `adjunction_counit`, the transformation `idmap $=> G o F`, is `wild_adjunction_unit`, and its `adjunction_unit` is `wild_adjunction_counit`; the triangle identities mirrored into diagrammatic order and ended with `Defined`, where Coq-HoTT uses `rewrite` and `Qed`; `is0functor_yon_compose` names the functor instance of `yon y o F` that Coq-HoTT passes inline; `fun01_profunctor` a definition)
137. (`Build_Adjunction_unit_counit`, `adjunction_postcomp`, `adjunction_compose`, `adjunction_natequiv_left` and `_right` renamed with `wild_`; the hom-equivalence `equiv_unit_counit` and its two naturality witnesses proved directly from the unit's naturality, where Coq-HoTT passes through `is1natural_yoneda` and `is1natural_opyoneda`; the composite and the transfers along natural equivalences built from the hom-equivalences, without `HasEquivs` on the middle category; the postcomposite's unit and counit natural by the pair's own naturality, where Coq-HoTT goes through paths of natural equivalences)
138. (composites diagrammatic, `cat_pr i $o f` as `cat_comp f (cat_pr i)`; `cat_prod_corec_inv` postcomposes through `opyon_0gpd z`, Coq-HoTT's `yon_0gpd prod z` by definition; `cat_prod_corec_eta` is `fmap` of the corecursor's 0-functor where Coq-HoTT uses `moveL_equiv_V_0gpd`; the helper functor `prod_0gpd_yon` is named and global; `is1functor_cat_prod` proved by explicit reassociation)
139. (as 138; `cat_binprod_eta_pr` and `cat_binprod_corec_eta` by `intros [|]` on `Bool`, `cat_binprod_eta` from `cat_binprod_eta_pr`; the iterated eta laws written as terms; `cat_prod_index_sum`'s beta passes the index to `cat_prod_beta`)
140. (as 138; the bifunctor instances name the codomain `Bool -> A` and the product functor's instances, which instance search does not find through `is0bifunctor_postcompose`; the pairing's 0-functor instances as terms; the actions against the pairing proved by naming the projection laws rather than `1-3: rapply`)
141. (as 138; the swap and twist without Coq-HoTT's `SymmetricBraiding` instance and associator, which need `WildCat.Monoidal` (Coq-HoTT inventory node 14); `cat_binprod_twist_nat` proved through `cat_binprod_eta_pr_x_xx`, one chain per projection, where Coq-HoTT uses `fmap11_comp` and `fmap22`)
142. (coproducts as products over `wild_op A`, each term naming the family `(x := x)`; `natequiv_cat_coprod_rec_inv` left for inference to type; the coproduct functor's laws proved from the recursor, since `is1functor_op'` meets the opposite of a function category where the function category of opposites is wanted)
143. (as 142; `cat_bincoprod_swap` copairs the injections directly, `cat_bincoprod_swap_rec` proved by the eta law; the copairing lemmas pass the four objects to the product lemmas explicitly; the associator, `cate_coprod_assoc`, `cat_bincoprod_rec_associator` and the monoidal instances wait on node 14; `hasbinarycoproducts_type` from coproducts of `Type` over `Bool`)
144. (composites diagrammatic; the glue of `cat_pb_corec_inv` by reassociation rather than `fmap_comp` and `fmap2`; `cat_pb_eta` added, and `compose_compare_cat_pb` proved through it where Coq-HoTT uses `isinj_equiv_0gpd`; pullbacks in an induced category name the induced structure, which Quince does not declare as instances; `haspullbacks_type` over `IsHSet C`)
145. (`elt` a local notation for `hom`, since a definition hid the hom-type from instance search; `monic_cancel_epic` and `epic_cancel_monic` proved by hand, with two lifts and the cancellations, where Coq-HoTT's `fix_lift` rewrites with `WildCat.SetoidRewrite`; `IsAbEpiStable`, `CatIsAbExact` and the tactics wait on `WildCat.AbEnriched`, Coq-HoTT inventory node 16)
146. (composites diagrammatic, bracket for bracket, Coq-HoTT's `(h $o g) $o f` as `cat_comp f (cat_comp g h)`; `associator` renamed `wild_associator`, with `wild_associator_nat` and its `_l`, `_m`, `_r` forms, since `Categories.Monoidal` has `associator`; the associator natural on `uncurry (uncurry _)` rather than a pattern-matching function; components applied through `cate_fun` written out, since the coercion leaves the composite's instances unsolved in a class field; `associator_op'` rebuilds the natural equivalence with `Build_NatEquiv'`, since the opposite of the opposite has `A`'s 1-category up to conversion but not its `HasEquivs`)
147. (the move lemmas proved fresh from two local cancellations of a section, where Coq-HoTT goes through `braide` and `cate_monic_equiv`; `symmetricbraiding_op` names `A`'s instances, which search would look for in the opposite)
148. (`cat_symm_tensor_hexagon_inv_assoc`, and the triangle, pentagon and hexagon of the opposites, proved fresh by inverting the identity `A` has: a 2-cell between morphisms with two-sided inverses gives one between the inverses; `ismonoidal_op'` and `issymmetricmonoidal_op'` wait on section 7's wild categories (e2b), where the cocartesian structure uses them, since the opposite of the opposite's equivalences are not `A`'s up to conversion)
149. (Kelly's three coherences proved fresh: tensoring with the unit on either side reflects 2-cells through the unitors' naturality, the associator and its tensors cancel, and the pentagon, triangles and associator naturality close each diagram; `right_unitor_associator` tensors with the unit on the right where Coq-HoTT stays on the left; the monoidal functor's transformation a `WildNatTrans`)
150. (composites diagrammatic, bracket for bracket, so Coq-HoTT's `(_ $@L p)` is `(p $@R _)`, `cat_idl` is `cat_idr` and `$@@` keeps its arguments; the twist's hypotheses section variables as in Coq-HoTT, the braiding an instance; the move lemmas through `WildBraiding`'s `moveL_sect` and `moveR_sect`, made public for them, where Coq-HoTT goes through `twiste` and `cate_monic_equiv`; `associator_twist` a definition, not an instance, as are the structures of 151)
151. (the hypotheses past the associator section variables of their own, so the triangle needs no hexagon; the pentagon and `twist_hex'` Coq-HoTT's step for step with the whiskerings mirrored, except in `twist_hex'`'s second rewrite, where the diagrammatic brackets put the braid to cancel on the other side; the left unitor and hexagon proved by hand, the hexagon by the braid's naturality on one side and two braids cancelling on the other)
152. (composites diagrammatic as in 150; the associator `associator_twist` of `WildTwist` over the swap and twist of `WildBinProductsSym`, the projection laws Coq-HoTT's step for step with the whiskerings mirrored; the right unitor built with `Build_NatEquiv'` from the projection, so its naturality is `cat_pr1_fmap10_binprod` with no `cate_buildequiv_fun`; `symmetricbraiding_binprod` a global instance where Coq-HoTT's is local, and the left unitor named, `left_unitor_binprod`, where Coq-HoTT uses `left_unitor_twist` as a local instance)
153. (the pentagon and hexagon, about a hundred lines of hand rewriting in Coq-HoTT, by a file-local tactic: after the eta law of iterated products, each component is bracketed to the right and the projection laws of the associator, the bifunctor's actions, the pairing and the braid applied where they match syntactically until both sides are one projection; Coq-HoTT's `hexagon_identity` is `hexagon_binprod`, and the pentagon and hexagon are definitions, not local instances)
154. (Coq-HoTT's converses are `ismonoidal_op (A:=A^op)`, since there `A^op^op` is `A` with its equivalences; here the opposite of the opposite has another `HasEquivs`, so the associator (`associator_op'`, already in `WildMonoidal`) and the new `left_unitor_op'` and `right_unitor_op'` rebuild each component with `Build_NatEquiv'`, and the triangle, pentagon and hexagon are those of `ismonoidal_op (A := wild_op A)` after `cate_buildequiv_fun` unfolds the rebuilt components)
155. (Coq-HoTT's `cate_coprod_assoc` not restated, being the component of `associator_cat_bincoprod`; `cat_bincoprod_rec_associator` through `cate_moveR_eV` as in Coq-HoTT, with the opposite's equivalence and 2-cell named at `A`'s types first, since unifying them in place does not finish)
156. (composites diagrammatic, so `mo_assoc` reads `assoc ; (m (x) 1 ; m) $== 1 (x) m ; m`; the opposite's associator and unitors named at `A`'s types as the inverses of `A`'s through `cate_buildequiv_fun`, in `associator_op_inv`, `left_unitor_op_inv` and `right_unitor_op_inv`, where Coq-HoTT works with the opposite's components directly; the comonoid laws proved through them with the move lemmas, each 2-cell cast to `A`'s types first)
157. (as 156; the comonoid's maps, the opposite's components and the laws posed at `A`'s types with the instance named, then moved with `cate_moveR_eM` and `cate_moveL_eM`, where Coq-HoTT applies the move lemmas to the opposite's components directly)
158. (Coq-HoTT's `sgop_hom` and `monunit_hom` are `mo_hom_mult` and `mo_hom_unit`, and its local operational-class instances one global `IsMonoid` and `IsCommutativeMonoid` of `Hierarchy.Monoid`, the laws as 2-cells `mo_hom_mult_assoc`, `mo_hom_mult_unit_l`, `mo_hom_mult_unit_r`, `mo_hom_mult_comm` turned into paths by `path_mor`; the unit laws through the left unitor `braid ; pr1` of (e2b) and the swap's law against pairing; `mo_preserved` written fresh as one chain per law, bracketed to the right by a file-local tactic, where Coq-HoTT reassociates by hand)
159. (composites diagrammatic, so `dcat_comp f' g'` lies over `cat_comp f g` where Coq-HoTT writes `g' $o' f'`, and the whiskering notations name the side as `WildCore`'s do; `IsGraph` and `Is01Cat` are section 7's `Hom`, `CatId` and `CatComp`, so `IsD01Cat` takes the two operation classes; Coq-HoTT's `DGpdHom` and `DGpdHom_path` are `DHom` and `DHom_path`, `$==` being a notation for `hom`; a displayed 2-cell's family `fun k => DHom k a' b'` is named in every statement, since `DHom` is a definitional class and unification otherwise solves its family from the wrong argument)
160. (as 159; `isgraph_total` and `is01cat_total` are `hom_total`, `catid_total` and `catcomp_total`, the pairs built with `exist` and their family named; the strong class's hom-type structures are fields, not instances, as `WildCore`'s `Is1Cat_Strong` has them, so `isd1cat_isd1cat_strong` names `isd01cat_hom_strong` in `DHom_path`)
161. (as 159; `pointwise_prod` a definition, local in Coq-HoTT; `Arguments` of `IsD1Functor`'s fields count nine instances per displayed category, one more than Coq-HoTT's, for `CatId` and `CatComp`)
162. (each displayed 2-cell lies over the 2-cell `WildEquiv` gives the same law, with the displayed form of that 2-cell's term, which brackets differently from Coq-HoTT's; composites of displayed 2-cells built from the last factor back by a file-local tactic `dref`, which refines and closes the hom-category instances left open, where Coq-HoTT refines forward with `1: exact isd0gpd_hom`; `hasequivs_total` takes the full inverse and `cate_issect`, as Coq-HoTT does)
163. (as 162; `dcompose_catie_isretr` and `dcompose_catie_issect` added for `WildEquiv`'s named cancellations of a composite; `dcompose_catie'` names its instances, which Coq-HoTT leaves to instance search, and `dcompose_cate` names the base's `compose_catie`)
164. (as 162; the cancellation lemmas over `WildEquiv`'s `compose_hh_V`, `compose_hV_h`, `compose_V_hh` and `compose_h_Vh`, named by their diagrammatic composites; the six movement lemmas Coq-HoTT has, over `WildEquiv`'s namesakes; `dcate_inv_compose'` and `dcate_inv_compose` over `WildEquiv`'s split)
165. (as 162; `diemap`'s first goal is the displayed functor instance `snrefine` leaves, closed by `exact _`; `isunivalent1cat_total` as Coq-HoTT's, the round trip `reflexivity` on `idpath`)
166. (the operations are Hierarchy's `Plus`, `Zero`, `Neg` for `SgOp`, `MonUnit`, `Inverse`, and the laws `unit_l_0gpd`, `unit_r_0gpd`, `neg_l_0gpd`, `neg_r_0gpd` for `mon_unit_l_0gpd` to `inverse_r_0gpd`; every 2-cell composed by hand where Coq-HoTT rewrites with `WildCat.SetoidRewrite`, whose `Proper` instances are not ported; the equivalences built with `cate_adjointify` in the wild category of 0-groupoids rather than as `Cat_IsBiInv` instances; `inv_0gpd` is `neg_op_0gpd`; `isabgroup_0gpd_paths`, a Hierarchy abelian group with paths, Quince's own)
167. (statements in diagrammatic order; `isabenriched_preadditive`, a preadditive precategory of section 7 with paths as 2-cells, Quince's own, where Coq-HoTT's example is `abenriched_abgroup` in `Algebra.AbGroups.AbHom`, which needs a wild-category structure on Quince's abelian groups)
168. (statements in diagrammatic order; `rewrite_with_assoc` and `rewrite_with_assoc_opp` are the 2-cells `assoc_rewrite_l` and `assoc_rewrite_r`; `fix_lift`, `elt_lift_epic` and `elt_lift_exact` are not ported, since they rewrite with `WildCat.SetoidRewrite`; `isabexact_nil_morphism_monic` gives its lift with `exists`)
169. (statements in diagrammatic order; each chase written as explicit 2-cell composites, every lift moved back along its epimorphism with `EpiStable`'s `lift_helper` where Coq-HoTT's `fix_lift` rewrites with `WildCat.SetoidRewrite`; `epic_zero` and `plus_minus_0gpd` are Quince's helpers for these chases)
170. (as 169; `diamond_chase`, the path from `H` round the square shared by the two diamond lemmas, Quince's own; the diamond's object `H` is `H'`, as `H` names the generalized hom instance)
171. (as 169; `middle_three_by_three_mono` cancels with the monic composite `f0i` then `fi1` where Coq-HoTT whiskers, and needs neither `sq2` nor `sq4`)
172. (as 169; the record's fields are `dragon_top`, `dragon_mid`, `dragon_bot`, `dragon_top_l` and so on, as `top` and `bot` name `Hierarchy.Operations`' lattice operations; `baby_dragon_aux_right` cancels with the induction's composite directly where Coq-HoTT passes through the square)
173. (over the record `AbGroup`; an isomorphism is an equivalence preserving the operation, as `GroupIsomorphism`; the identity system is contracted with `path_abgroup_structure`, Quince's own, and `abgroup_iso_ind`, induction on isomorphisms, is Quince's own)
174. (the five properties of the two maps are one field, the proposition `IsAbSES`; exactness is `GroupExact.IsGroupExact`, where Coq-HoTT's is `IsExact (Tr (-1))` of pointed maps; the split sequence is the definition `abses_split`; the short five lemma is `short_five_lemma_abses`, as `Categories/FiveLemma` has `short_five_lemma`; the record is the type, without Coq-HoTT's pointed `AbSES`)
175. (the identity system is contracted directly with `abgroup_iso_ind`, where Coq-HoTT goes through `issig_abses` and its transport lemmas)
176. (the 2-cells are stated as homotopies of the maps of middles, where Coq-HoTT induces them from the wild category of groups with `isgraph_induced`; composition is diagrammatic; `hasmorext_abses` is a composite of equivalences where Coq-HoTT uses `equiv_path_groupisomorphism`)
177. (the pointed type of sequences is `pabses B A`, as the record `AbSES` is a type here; `equiv_path_absesV_1` holds by `idpath`, and the beta laws close with `path_mor` where Coq-HoTT uses `gpd_strong_rev_1` and `equiv_path_groupisomorphism`)
178. (a homomorphism `B -> A` is a map with `IsGroupHom`; the endomorphism of the split sequence is `abses_split_endo`, `(a, b) |-> (a + f b, b)`, Quince's own, where Coq-HoTT builds it with `ab_biprod_rec` and `ab_biprod_corec`)
179. (the components are maps with `IsGroupHom` fields; `issig_AbSESMorphism` nests the two squares as a Σ-type where Coq-HoTT has a product; `path_absesmorphism`, equality from homotopies of the components, Quince's own, added 2026-10-22 for `AbSESPullback`)
180. (the isomorphism `E -> A * B` is the inverse of `(a, b) |-> i a + s b`, an equivalence by the short five lemma, where Coq-HoTT composes through the kernel of the projection; `projection_split_to_kernel`, `projection_split_to_kernel_beta` and `projection_split_iso1` are not ported; the section is a map with `IsGroupHom`)
181. (the kernel is `Subgroup.subgroup_abgroup` of `KernelImage.kernel` and the cokernel `QuotientGroup.quotient_abgroup` of the image; exactness is `GroupExact.IsGroupExact` at the middle only, and the kernel isomorphism is `GroupExact.grp_cxfib`)
182. (the action on homomorphisms is HoTT's `functor_prod` with the instance `isgrouphom_functor_prod`, at the biproduct `abgroup_biprod A B` of two records `AbGroup`; the swap and twist are `biprod_swap` and `biprod_twist`, maps of carriers with homomorphism instances)
183. (exactness of a biproduct of exact pairs is `isgroupexact_functor_prod`, of `GroupExact.IsGroupExact`, and needs no Funext; the direct sum's class is the instance `isabses_functor_prod`)
184. (the inclusion is `abses_pullback_inclusion`, `a ↦ (i a, 0)` with the constant homomorphism `abgroup_const`; exactness is proved directly where Coq-HoTT uses `hfiber_pullback_along_pointed`; `abses_pullback_morphism_corec_beta` closes with `AbSESMorphism.path_absesmorphism`, Quince's own; the map of `abses_path_pullback_projection_commsq` returns its homomorphism instance in a Σ-type)
185. (the action on path data is `abses_pullback_fmap`, through `GroupPullback.functor_grp_pullback`; `ap_abses_pullback_data` is `AbSESPathData.abses_ap_fmap` at the pullback, and `ap_abses_pullback` is derived from it; the isomorphism of the split sequence's pullback is `abses_pullback_point_map`, `((a, b), b') ↦ (a, b')`, written out where Coq-HoTT pairs `ab_biprod_corec` and `grp_pullback_corec`)
186. (the isomorphisms are written out on elements of the pullbacks, `abses_pullback_id'` as the first projection with an inverse of its own; pulling back along a composite is `GroupPullback.grp_pullback_compose_r`, whose homomorphism law is proved again at the pullback groups; the zero map is `fun _ => 0` with `AbSESPullback.abgroup_const` as a local instance; the pointed transformations are `PointedTransformation` of `basepointpreservingfunctor_compose`, which composes in diagrammatic order)
187. (a complex of homomorphisms is a pointwise path `g (f b) = 0`; `iscomplex_abses_pullback'` composes with `ptransformation_compose` and `ptransformation_inverse`, Coq-HoTT's `$@*` and `^*$`; pulling back along the projection is split by `biprod_rec` of the inclusion and the identity)
188. (the last step is `path_mor` as an equivalence, where Coq-HoTT uses `equiv_path_groupisomorphism`; `transport_path_data_hfiber_abses_pullback_l` closes with `path_mor` pointwise; the four functor instances on `AbGroup^op`, `is0functor_abses'10` to `is1functor_abses10`, are not ported, as Quince has no wild category of abelian groups)
189. (the middle is `AbPushout.ab_pushout` of `f` and the inclusion, with the second inclusion `abses_pushout_inr` named; exactness is proved on representatives through `ab_pushout_split` and `ab_pushout_commsq`, where Coq-HoTT moves terms across a coset, and surjectivity directly, where Coq-HoTT cancels a surjection; the projection's square in `abses_pushout_morphism_rec` is checked on representatives, where Coq-HoTT uses that the quotient map is an epimorphism; the map of `abses_path_pushout_inclusion_commsq` returns its homomorphism instance in a Σ-type)
190. (the action on path data is `abses_pushout_fmap`, through `AbPushout.functor_ab_pushout` and the short five lemma; `abses_pushout_path_data_1` is `fmap_id` through `path_mor`; `ap_abses_pushout_data` is `AbSESPathData.abses_ap_fmap` at the pushout, and `ap_abses_pushout` is derived from it, the reverse of Coq-HoTT's order; the isomorphism of the split sequence's pushout is `abses_pushout_point_map`, `[(a', (a, b))] ↦ (a' + f a, b)`)
191. (the maps of middles are `functor_ab_pushout` and `ab_pushout_rec`, named `abses_pushout_homotopic_map` and `abses_pushout_compose_map`; the zero map is `fun _ => 0` with `AbSESPullback.abgroup_const` as a local instance; the homomorphisms of `abses_pushout_abses` are `AbHom.ab_hom` pointed at zero; the pointed transformations are checked through `gpd_moveL_hV` on representatives, as Coq-HoTT's through `gpd_moveL_Vh`; the four functor instances on `AbGroup^op`, `is0functor_abses'01` to `is1functor_abses01`, are not ported, as Quince has no wild category of abelian groups)
192. (the sum of maps is `AbHom.isgrouphom_pointwise_op`, negation `AbHom.isgrouphom_abgroup_neg`, both added to `AbHom`; where Coq-HoTT uses that two composites are equal by definition, the instances proving them homomorphisms differ, and the step is `abses_pullback_homotopic` or `abses_pushout_homotopic` at a pointwise `idpath`; the bifunctor instances `is0bifunctor_abses'` and `is1bifunctor_abses'` on `AbGroup^op` are not ported, and `abses_reorder_pullback_pushout`, a copy of `abses_pushout_pullback_reorder`, is left out)
193. (`ishspace_abses` is not ported, since `IsHSpace` is stated with Coq-HoTT Classes' `SgOp` and `LeftIdentity`; nor are `is0bifunctor_abses` and `is1bifunctor_abses`; the twist's homotopy `(a + b) + c = (c + b) + a` is written out where Coq-HoTT has `ab_cotriagonal_twist`)
194. (restated: `Ext B A` is the carrier `abext` of one `AbGroup`, not a pointed type, with no separate `Group`; the functor and bifunctor instances on `AbGroup^op` are stated as the homomorphisms `ab_ext_pushout` and `ab_ext_pullback` with their identity, composition and interchange laws; `Ext'` is left out; `abses_pushout_ext` is a homomorphism from `AbHom.ab_hom`)
195. (the map `B -> F` is an embedding because its projection to `E` is `E`'s inclusion, and the new inclusion `A -> F / B` is one by the same projection, where Coq-HoTT composes embeddings through the pullback and lifts the coset relation to `A × B`; exactness is `GroupExact.IsGroupExact` on representatives; `abses_pullback_trivial_preimage_class` is new, the class of `pr1 (p⁻¹ (a, b))`)
196. (the path data of `cxfib'` is the component of `AbSESPullbackComplex.iscomplex_abses_pullback'`, so `pr2_cxfib'` is not needed and `eq_cxfib_cxfib'` is `concat_p1` and `concat_1p`; the last step of `equiv_path_hfiber_cxfib'` is `path_mor`, as in `AbSESPullbackFiber`)
197. (the 2-cells are checked at `p⁻¹ y` and `Q⁻¹ f`, moving every inverse onto a point with `moveR_equiv_V`, where Coq-HoTT uses `gpd_moveR_Vh`, `gpd_moveL_hM` and `equiv_ab_biprod_ind_homotopy`; `hfiber_cxfib'_pr1` replaces `fmap_hfiber_abses_lemma` and `induced_map_eq`, read off the fibre point's own 2-cell; `abses_pullback_splits_induced_map'` is not needed)
198. (exactness is `GroupExact.IsGroupExact` of homomorphisms, so the first spot is injectivity of `AbHom.hom_precompose` along a surjection; the factorisation at `Hom(E, G)` is `abses_hom_descend`, out of `AbSESKernel.abses_cokernel_iso`; `abses_pushout_trivial_factors_inclusion` checks the extension on the first coordinate of `A' × B` alone, through the pushout morphism's left square, where Coq-HoTT embeds into the biproduct)
199. (the morphism `abses_sixterm_iv_mor` is built from a section of the pullback's projection, given by `AbExt.iff_ab_ext_trivial_split`, where Coq-HoTT reads it off a path to the split sequence; the pullback of a pushout along the projection splits by the section `abses_pullback_pushout_section`, `e ↦ (inr e, e)`, where Coq-HoTT reorders pushout and pullback; the last spot truncates `AbSESPullbackExact.isexact_abses_pullback` with `isexact_preimage`)
200. (the integers are the kernel's `Int` with `Numbers/Int`'s group, not the free group on `Unit`, and their universal property is `IntPower.pow_unique`; `ab_int` is universe polymorphic, for which `Numbers/Int.isabgroup_plus_int` is now stated in every universe; the endomorphism of `Z` is multiplication by an integer `n`, with injectivity for `n ≠ 0` proved by `Ring.intdom_mult_cancel_l`, where Coq-HoTT takes `n : nat` and assumes an embedding; the line count is FreeInt's)
201. (`ab_cyclic n` is the cokernel of `k ↦ n k`, Cyclic's `cyclic n` by the image instead of the multiples `k n`, the subgroups agreeing by `image_int_mul_by_iff`; exactness of `A -> A -> Ext(Z/n, A)` is moved across `Hom(Z, A) ≅ A` at each element with `pow_unique` and `Cyclic.pow_mul`, where Coq-HoTT uses `moveL_isexact_equiv` and `isexact_equiv_fiber`; surjectivity is exactness at `Ext(B, G)` with `Ext(Z, A)` contractible; no universe is named)
202. (the Σ-precategory over both families is `wide_precategory` over `full_subcategory`, itself `Category.induced_precategory` along `pr1`, where Coq-HoTT defines `sig'`, `sig_obj` and `sig_mor'` separately; `sig_mor_eq` holds by conversion; `core_precategory`, the wide subcategory of isomorphisms, and `induced_functor` added)
203. (the lifts compare the types of isomorphisms, `induced_iso_equiv` and `wide_iso_equiv`; the full subcategory over a family of propositions is univalent as a precategory induced along an embedding, `isunivalent_induced`; for both families the hypothesis is that paths between extra data on an object are its isomorphisms over the identity of the base, `sigma_idtoiso_over`, where Coq-HoTT states it on the extra data with two equations (`Pidtoiso`), and the proof contracts the based isomorphisms of the base (`contr_sigma_based_iso`) where Coq-HoTT decomposes isomorphisms by hand)
204. (composition in diagrammatic order; the involution of `swap` stated on objects, on morphisms by conversion, and as the isomorphism of precategories `sum_swap_catiso`, where Coq-HoTT proves a path of functors)
205. (`IsStrictCategory` a notation as upstream; the discrete precategory the groupoid precategory of a set, as upstream, since 2026-10-22 (built on paths directly before `GroupoidCategory` landed); the isomorphisms of an indiscrete precategory contractible, `contr_iso_indiscrete`, from which univalence over a proposition follows)
206. (the precategory of sections is `SigmaCategory.full_subcategory` of `FunctorCategory.functor_precategory`, and a section a dependent pair, where Coq-HoTT builds the precategory again and declares a record; `issig_functor` and `ishset_functor`, functors into a strict category a set, added for the strictness instance)
207. (`sig_obj_eq` is the isomorphism of precategories `full_as_sigma_catiso` instead of two paths of functors)
208. (the morphism part of a path of functors is a square of `idtomor`s, where Coq-HoTT transports the morphism action; `path_functor` is the first projection of a pair whose second, `ap_fobj_path_functor`, gives its object part, so `idtomor_path_functor` reads off the components of `idtomor` along it in a functor precategory; the tactics `path_functor_by` and `path_functor_refl`)
209. (binary products of precategories, which `ProductCategory`'s indexed products did not give by conversion; the universal property as paths of functors; `idtomor_path_prod`; the induced functors and natural transformations named `functor_fix_fst`, `functor_fix_snd`, `nattrans_fix_fst`, `nattrans_fix_snd`)
210. (the initial and terminal precategories are `empty_precategory` and `unit_precategory`, not any precategory with the property; the opposite's involution is the path `opposite_opposite` of precategories and `functor_opp_opp_fmor` by conversion, where Coq-HoTT, whose opposite is involutive by conversion, proves a path of functors; `Cat.Morphisms`'s transport lemmas are replaced by `FunctorPath.idtomor_functor_component`)
211. (each law a pair of paths of functors, built by `FunctorPath.path_functor`)
212. (each law a pair of paths of functors, where the object paths between functors are themselves `path_functor`, so the outer squares reduce by `idtomor_path_functor` instead of Coq-HoTT's tactic `exp_laws_t`; `law00` is `exp_empty_law` at the empty precategory)
213. (curried in the order `A`, then `B`; the uncurried action on `(f, g)` is `F a g` then `F f` at the target; currying is `ProdCategory.functor_fix_fst`)
214. (`whiskerL` and `whiskerR` are `functor_postcompose` and `functor_precompose`; `pointwise_l` is covariant in the transformation's direction; the identity and composition laws as paths of functors between functor precategories)
215. (`Functor.Prod.Functorial`'s functor is `ExponentialLaws.exp_prod_inv`; the uncurried composition functor acts by the horizontal composite `nattrans_hcomp`, and the curried one is `ExponentialCurry.exp_curry_ob` of it; faithfulness of precomposition is injectivity of `pre_whisker`, proved by the HoTT Book's argument (first edition, Lemma 9.9.1, p. 332); the functor of functor precategories on `Catᵒᵖ × Cat` takes the family's closure under functor precategories as a hypothesis)
216. (`path_adjunction` from the components of the units and counits, Coq-HoTT's `path_adjunction`, with `path_adjunction'` its use of `path_nattrans`; `AdjunctionWithFunctors` and `path_adjunction_over`, adjunctions equal over paths of their functors through the `idtomor`s of the object paths, added for the laws of composition)
217. (composition diagrammatic, `adjunction_compose A A' : F ; F' ⊣ G' ; G`; `opposite_involutive` left out, since `Cᵒᵖᵒᵖ` is only equal to `C` here, by `CatPrecategory.opposite_opposite`, where Coq-HoTT's opposite is involutive by conversion)
218. (the laws by `path_adjunction_over` over functor paths with identity object paths, where Coq-HoTT's `law_t` simplifies transports)
219. (naturality elementwise, `adjhom_natural`, where Coq-HoTT asks for a natural isomorphism of hom functors into sets; the hom-set form goes straight to the unit-counit `Adjunction`, the unit the image of the identity and the counit the preimage of the identity, where Coq-HoTT goes through the unit with its universal property; `equiv_adjunction_hom` is Coq-HoTT's `equiv_hom_set_adjunction`)
220. (`pointwise_l` is `adjunction_postcompose` and `pointwise_r` `adjunction_precompose`, over `FunctorPointwise.functor_postcompose` and `functor_precompose`; the units and counits written by their components, where Coq-HoTT transports along `Functor.Pointwise.Properties.identity_of` and `composition_of`, so the triangle identities are those of the given adjunction at a component and no rewriting database is needed)
221. (`left_morphism_of` is `mate_left`, `right_morphism_of` `mate_right`, both the hom-set equivalence `adj_left`, `adj_right` at a component, the right mate defined directly where Coq-HoTT dualises; the `_nondep` forms are `conjugate_left` and `conjugate_right`, the mates along identity functors with the components unchanged; the composition laws as `mate_left_paste` and `mate_right_paste` over the pasting `square_paste` and `square_paste'`, where Coq-HoTT pastes with associators; `left_identity_of` is `conjugate_left_id` up to conversion and not stated apart; the naturality of `adj_left` and `adj_right`, and the mate and conjugate equivalences `equiv_mate`, `equiv_conjugate`, added)
222. (`left_functor_nondep` is `left_adjoint_functor` and `right_functor_nondep` `right_adjoint_functor`, over `SigmaCategory.full_subcategory` for Coq-HoTT's `sig_obj`)
223. (`groupoid_category` is `groupoid_precategory`, `iscategory_groupoid_category` `isunivalent_groupoid`; `path_groupoid_dual` through the isomorphism of precategories `groupoid_opposite_catiso`, which inverts paths, and `CategoryEquality.equiv_catiso_path`, where Coq-HoTT uses univalence on each component; `StrictCategory.discrete_precategory` refounded on it, as upstream's `discrete_category`)
224. (`sub_pre_cat` is `CatPrecategory.cat_precategory`; the functor of a map of 1-types, `functor_groupoid_map`, and the objects and morphisms of sets, added)
225. (composition diagrammatic, by `Trunc_rec` twice; that the fundamental pregroupoid is a groupoid, and isomorphic to the groupoid precategory of a 1-type (`catiso_groupoid_fundamental`), added; the HoTT Book's examples 9.1.17 and 9.1.18 checked against the first edition's online build, pp. 312-313)
226. (the precategory of structures is `SigmaCategory.subcategory` over the homomorphism propositions, where Coq-HoTT builds it with a record of morphisms; the principle, `isunivalent_structures`, is `SigmaUnivalent.isunivalent_sigma`, its hypothesis an equivalence of two propositions, the paths between two structures and the isomorphisms over the identity, where Coq-HoTT transports along `isotoid` (`sip_isotoid`, `sip_helper`); `preorder_is_structure_homomorphism` is the lemmas `structure_le_refl` and `structure_le_trans`, and the notations the definition `structure_le`; the trivial notion and pointed sets, `isunivalent_pointed_set`, added as examples)
227. (composition diagrammatic, so Coq-HoTT's `p_left_identity_of_coherent` and `p_right_identity_of_coherent` are `pf_id_right_coh` and `pf_id_left_coh`; the laws use `idtomor` of the image of a path of the base where Coq-HoTT takes the morphism of its `idtoiso`; the unitors `nattrans_id_left`, `nattrans_id_right`, their inverses and `nattrans_assoc`, Coq-HoTT's `NaturalTransformation.Composition.Laws`, defined in `FunctorUnitors` with identity components, read diagrammatically, so Coq-HoTT's left identity transformations are `nattrans_id_right` and its inverse; the rewrite laws `pf_idtomor_assoc`, `pf_idtomor_id_right`, `pf_idtomor_id_left` are the `_iso_for_rewrite` lemmas on morphisms, and the `_inverse_for_rewrite` forms are left out; `from_terminal` and `from_initial` are `pseudofunctor_const_unit` and `pseudofunctor_empty`, on `CatPrecategory`'s unit and empty precategories rather than any terminal or initial one; the component-chasing lemmas of section 4, `comp_cancel`, `comp_swap`, `fmor_cancel`, `iso_retr_at`, `iso_sect_at` and the tactic `pf_normalise`, added 2026-10-22 for the lax comma and Grothendieck laws)
228. (`sub_pre_cat` is `CatPrecategory.cat_precategory`; each coherence law is proved by rewriting both sides to `idtomor` of one path, with `pre_whisker_idtomor`, `post_whisker_idtomor` and the unitors and associator as `idtomor`s of `FunctorPath`'s paths, then `path_ishprop` in the set of functors, where Coq-HoTT's `pseudofunctor_t` moves isomorphisms; `FunctorToCat`, a name for a functor into `Cat`, is left out)
229. (composition diagrammatic; Coq-HoTT's laws `p_commutes_respects_identity` and `p_commutes_respects_composition` carry the inverses of the source's unit and composition isomorphisms and the unitors' inverses on one side, and are stated here as `pt_id_coh` and `pt_comp_coh` with those moved to the other side; the identity pseudonatural transformation, `pseudonatural_identity`, added)
230. (Coq-HoTT's transformation `T h o f -> f' o S g` is `f ; T h => S g ; f'`; `path_morphism'` is `path_laxcommamor`, with `idtomor` of the image of a path for the morphism of `idtoiso`, and `path_morphism` the case `path_laxcommamor_p` over the same morphisms of the bases; `path_object` is `path_laxcommaob` with transports for the match; the hypothesis that the functors `S a -> T b` form sets is dropped; `ap_a_path_object`, `ap_b_path_object` and the uncurried forms are left out)
231. (each law is a chain of component cancellations, `comp_cancel`, `fmor_cancel`, `iso_retr_at`, and naturality squares, `comp_swap`, after `pf_idtomor_assoc`, `pf_idtomor_id_left` and `pf_idtomor_id_right`, where Coq-HoTT generalises over every functor and isomorphism and moves isomorphisms by tactic; the sets-of-functors hypothesis is kept only for strictness; the slices take `Pseudofunctor.pseudofunctor_const_unit` for Coq-HoTT's `!a`, and the `_over` and arrow forms `PseudofunctorCat.pseudofunctor_identity` over `cat_precategory`; the typeclass-chosen notations `//` and `\\` are left out)
232. (the morphisms a dependent pair as in Coq-HoTT, composition diagrammatic, `F`'s comparison first; the path lemma `path_grothmor`, with `idtomor` of the image of the path of the base, added)
233. (each law is a chain of cancellations and one naturality square in the fibre after `pf_idtomor_assoc` and the unit forms, with `Pseudofunctor`'s section 4, where Coq-HoTT generalises over every functor and isomorphism; the functor-into-`Cat` case goes through `PseudofunctorCat.pseudofunctor_of_functor`, and the dependent product is `SectionCategory.section_precategory` of the projection; strictness of the construction added; the notation `Pi` left out)
234. (a profunctor `C ⇸ D` a functor `Dᵒᵖ × C → Set` as in Coq-HoTT; the hom profunctor written out with composition diagrammatic, `(f, g)` acting by `h ↦ f ; h ; g`, where Coq-HoTT's `hom_functor` is `g ∘ h ∘ f`; representable and corepresentable profunctors through `profunctor_restrict`, the restriction along a functor on each side, with its identity and composition laws as paths; the agreement of the hom profunctor with `Yoneda.yoneda_obj`, the paths `representable_identity` and `corepresentable_identity`, and `representable_nattrans` and `corepresentable_nattrans` added; the notations not kept)
