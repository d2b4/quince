# Original: algebra, linear algebra, tensors and topology

Rows for the original files (no upstream proof) under `theories/Algebra/`, `theories/LinearAlgebra/`, `theories/Tensor/`, `theories/Topology/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Note |
| --- | --- |
| `theories/Algebra/OrbitStabiliser.v` | original [1] |
| `theories/Algebra/SymmetricGroup.v` | original [2] |
| `theories/Algebra/Transpositions.v` | original (transpositions generate, by the kernel's `fin_equiv_hfiber`; shape from Mathlib `Equiv.Perm.closure_isSwap`) |
| `theories/Algebra/PairSums.v` | original (Boolean order on `nat`, `Fin` bounds, sums in the two-element group) |
| `theories/Algebra/Sign.v` | original [3] |
| `theories/Algebra/NormalClosure.v` | original [4] |
| `theories/Algebra/CRingNormal.v` | original [5] |
| `theories/Algebra/CRingTactic.v` | original [6] |
| `theories/Algebra/FreeModuleRec.v` | original [7] |
| `theories/Algebra/PolyList.v` | original [8] |
| `theories/Algebra/PolyCongruence.v` | original [9] |
| `theories/Algebra/Polynomial.v` | original [10] |
| `theories/Algebra/PolyRing.v` | original [11] |
| `theories/Algebra/PolyEval.v` | original [12] |
| `theories/Algebra/PolyDegree.v` | original [13] |
| `theories/Algebra/PolyDivision.v` | original [14] |
| `theories/Algebra/FinQuotient.v` | original [15] |
| `theories/Algebra/Divisibility.v` | original [16] |
| `theories/Algebra/FiniteAbelianPower.v` | original [17] |
| `theories/Algebra/InversePairs.v` | original [18] |
| `theories/Algebra/WilsonField.v` | original [100] |
| `theories/LinearAlgebra/VectorSpace.v` | original over section 9's `FreeModuleRec` [19] |
| `theories/LinearAlgebra/LinearMap.v` | original over section 9's `MatrixRing` [20] |
| `theories/LinearAlgebra/ClearColumn.v` | original over section 11's `LinearMap` [21] |
| `theories/LinearAlgebra/Solutions.v` | original over section 11's `LinearMap` and `RowSwitch` [22] |
| `theories/LinearAlgebra/LinearSystem.v` | original over section 11's `Echelon` and `Elimination` [23] |
| `theories/LinearAlgebra/PermSum.v` | original over section 9's `Sign` and section 4's `FiniteSumTypes`; statement shapes from Mathlib [24] |
| `theories/LinearAlgebra/Determinant.v` | original, the Leibniz formula as an `fsum` over the kernel's `finite_aut`; statement shapes from [25] |
| `theories/LinearAlgebra/FunSum.v` | original over section 4's `FiniteSumTypes`; statement shape from Mathlib [26] |
| `theories/LinearAlgebra/DetMult.v` | original; statement shapes from Mathlib `Matrix.det_permute`, `Matrix.det_mul`; over any commutative ring |
| `theories/LinearAlgebra/DetInvertible.v` | original over section 11's `Determinant`, `DetMult` and `Invertible`; statement shapes from Mathlib [27] |
| `theories/LinearAlgebra/DotProduct.v` | original over section 9's `FreeModule`, `MatrixRing` and `MatrixTranspose`; statement shapes from [28] |
| `theories/LinearAlgebra/EuclideanNorm.v` | original over section 11's `DotProduct` and `InnerProduct`; statement shapes from Mathlib [29] |
| `theories/LinearAlgebra/GramSchmidt.v` | original over section 11's `DotProduct` and `EuclideanNorm`; statement shapes from Mathlib [30] |
| `theories/LinearAlgebra/OrthogonalProjection.v` | original over section 11's `VectorSpace` and `GramSchmidt`; statement shapes from Mathlib [31] |
| `theories/LinearAlgebra/LeastSquares.v` | original over section 11's `OrthogonalProjection` and `LinearSystem`; textbook statements, shapes [32] |
| `theories/LinearAlgebra/Symmetric.v` | original over section 9's `MatrixTranspose` and section 11's `LinearMap` [33] |
| `theories/LinearAlgebra/Semidefinite.v` | original over section 11's `Symmetric` and `DotProduct` [34] |
| `theories/Topology/Base.v` | original over `Topology/Space` [35] |
| `theories/Topology/OrderTopology.v` | original over `Topology/Base` [36] |
| `theories/Topology/Metric.v` | original over `Topology/Base` and `FilterLimit` [37] |
| `theories/Topology/MetricLimit.v` | original over `Topology/Metric` [38] |
| `theories/Topology/RealMetric.v` | original over `Topology/MetricLimit` and section 5's `Sequences` and `Continuity` [39] |
| `theories/Topology/Compact.v` | original over `Topology/Space` [40] |
| `theories/Topology/MetricCompact.v` | original over `Topology/Metric` and `Compact` [41] |
| `theories/Topology/CompactInterval.v` | original over `Topology/Compact`, `MetricCompact`, `RealMetric` and `Analysis/IntervalCover` [42] |
| `theories/Topology/CompleteMetric.v` | original over `Topology/Metric`, `MetricLimit` and `RealMetric` [43] |
| `theories/Topology/Contraction.v` | original over `Topology/CompleteMetric` [44] |
| `theories/Topology/TopAdjunction.v` | original over `Topology/CategoryTop` and Categories/Adjunction [45] |
| `theories/Topology/TopUnivalent.v` | original over `Topology/CategoryTop` and Categories/Univalent [46] |
| `theories/Topology/Interior.v` | original over `Topology/Space` and `FilterLimit`, with Coq-HoTT's `PropResizing` as a hypothesis [47] |
| `theories/Topology/Hausdorff.v` | original over `Topology/Interior`, `Compact` and `ContinuousMap`, with Coq-HoTT's `PropResizing` as a hypothesis [48] |
| `theories/LinearAlgebra/InnerProduct.v` | original over section 9's `Algebra/Module` [49] |
| `theories/LinearAlgebra/InnerProductNorm.v` | original over section 11's `InnerProduct` [104] |
| `theories/Topology/InnerNorm.v` | original over section 11's `LinearAlgebra/InnerProduct`, `InnerProductNorm`, `Metric` and section 5's `sqrt` [50] |
| `theories/Topology/Parallelogram.v` | original over section 11's `LinearAlgebra/InnerProduct` and section 9's `Algebra/Convex` [51] |
| `theories/Topology/NearestPoint.v` | original over `Topology/InnerNorm` and `Parallelogram` [52] |
| `theories/Topology/ClosedLimit.v` | original over `Topology/MetricLimit`, `Compact` and `CompleteMetric` [101] |
| `theories/Topology/NearestExists.v` | original over `Topology/Hilbert`, `NearestPoint` and `ClosedLimit` [53] |
| `theories/Topology/OrthoProjection.v` | original over `Topology/NearestPoint` [54] |
| `theories/Topology/LinearFunctional.v` | original over `Topology/InnerNorm`, `MetricLimit` and `Parallelogram` and section 9's `ModuleHom` and `KernelImage` [55] |
| `theories/Topology/Riesz.v` | original over `Topology/OrthoProjection` and `LinearFunctional` [56] |
| `theories/Topology/BilinearForm.v` | original over `Topology/LinearFunctional` and `Algebra/Bilinear` [57] |
| `theories/Topology/LaxMilgram.v` | original over `Topology/Riesz`, `BilinearForm` and `Contraction` [58] |
| `theories/Topology/SupMetric.v` | original over `Analysis/FiniteMax` and `Topology/CompleteMetric` [59] |
| `theories/Algebra/Bilinear.v` | original over `Algebra/ModuleHom` [60] |
| `theories/Algebra/AlgebraOver.v` | original over `Algebra/Module`, `RingHom` and `Ideal` [61] |
| `theories/Tensor/FormalSum.v` | original [62] |
| `theories/Tensor/FreeModuleOn.v` | original over `Tensor/FormalSum` and `Algebra/Module` [63] |
| `theories/Tensor/FreeModuleOnRec.v` | original over `Tensor/FreeModuleOn` and `Algebra/FreeModuleRec` [64] |
| `theories/Tensor/Multilinear.v` | original over `Algebra/ModuleHom` [65] |
| `theories/Tensor/TensorFree.v` | original over `Tensor/TensorRec`, `Algebra/FreeModuleRec` and `Combinatorics/FinArith` [66] |
| `theories/Tensor/KroneckerProduct.v` | original over `Tensor/TensorFree`, `TensorFunctor` and `Algebra/MatrixRing` [67] |
| `theories/Tensor/Shape.v` | original over `Combinatorics/FinArith` [68] |
| `theories/Tensor/TensorArray.v` | original over `Tensor/Shape` and `Algebra/Matrix` [69] |
| `theories/Tensor/Contraction.v` | original over `Tensor/TensorArray`, `TensorFree` and `KroneckerProduct` [70] |
| `theories/Tensor/FreeAlgebra.v` | original over `Tensor/FreeModuleOnRec` and `Algebra/AlgebraOver` [71] |
| `theories/Tensor/TensorAlgebra.v` | original over `Tensor/FreeAlgebra`, `Algebra/QuotientRing`, `QuotientAlgebra` and `IdealGenerated` [72] |
| `theories/Tensor/TensorAlgebraRec.v` | original over `Tensor/TensorAlgebra` and `FreeAlgebra` [73] |
| `theories/Topology/RealContinuous.v` | original over `Topology/MetricLimit`, `RealMetric` and `MetricCompact` [74] |
| `theories/Topology/FunctionAlgebra.v` | original over `Analysis/PolyFun` [75] |
| `theories/Topology/CompactProduct.v` | original over `Topology/Metric`, `Compact` and `MetricCompact` [102] |
| `theories/Topology/CompactBox.v` | original over `Topology/CompactProduct`, `CompactInterval` and `SupMetric` [103] |
| `theories/Topology/EuclideanCompact.v` | original over `Topology/CompactBox` and `Hilbert` [103] |
| `theories/Algebra/RationalsLocalization.v` | original over `Algebra/LocalizationRec` and `Numbers/OfQ` [76] |
| `theories/Algebra/RingUnits.v` | original [77] |
| `theories/Algebra/Convex.v` | original over `Algebra/Submodule` [78] |
| `theories/Algebra/QuotientAlgebra.v` | original over `Algebra/QuotientRing`, `QuotientModule` and `AlgebraOver` [79] |
| `theories/Algebra/OrbitCount.v` | original (the orbit relation of a finite group action decided; fixed points as the solitary points; a finite set as its fixed points and its orbits of more than one point; orbit sizes dividing the order; shapes from Mathlib `MulAction.card_eq_sum_card_group_div_card_stabilizer`, read at `56a00585`) |
| `theories/Algebra/ClassEquation.v` | original (conjugation as an action, the centre a subgroup and the points it fixes, the class equation; shapes from Mathlib `GroupTheory.ClassEquation` (`Group.nat_card_center_add_sum_card_noncenter_eq_card`), read at `56a00585`) |
| `theories/Algebra/PGroup.v` | original (a divisor of `pⁿ` is `1` or a multiple of `p`; finite `p`-groups by their order, restated from Mathlib's elementwise `IsPGroup` through `IsPGroup.iff_card`; the fixed points of a `p`-group action congruent to the set modulo `p`; a non-trivial `p`-group has a non-trivial centre; shapes from Mathlib `GroupTheory.PGroup`, read at `56a00585`) |
| `theories/Algebra/CauchyTuples.v` | original (`(a mod p + b) mod p`; products of a sequence; `p`-tuples on the kernel's `FinNat p`, their rotations, `\|A\|^(p-1)` tuples of product `e` by multiplying the first entry; shapes from Mathlib `vectorsProdEqOne` in `GroupTheory.Perm.Cycle.Type`, read at `56a00585`) |
| `theories/Algebra/CauchyRotation.v` | original (the rotation relation on the tuples of product `e`, decided; a fixed tuple solitary, any other with `p` rotations, by Bézout; shapes from Mathlib `card_fixedPoints_modEq` in `GroupTheory.Perm.Cycle.Type`, read at `56a00585`) |
| `theories/Algebra/Cauchy.v` | original (Cauchy's theorem by McKay's argument: the tuples rotation fixes are the `p`-th roots of `e`; shape from Mathlib `exists_prime_orderOf_dvd_card`, read at `56a00585`) |
| `theories/Algebra/PrimeCyclic.v` | original (the powers of `c` with `cᵖ = e` a subgroup, `cⁱ = c^(i mod p)`; for `p` prime and `c ≠ e` the `p` powers distinct, by Bézout; shapes from Mathlib `Subgroup.zpowers`, `orderOf_eq_prime` and `Nat.card_zpowers` in `GroupTheory.OrderOfElement`, read at `56a00585`) |
| `theories/Algebra/SubgroupLift.v` | original (a subgroup of a subgroup as a subgroup, with the same elements; the elements over a decidable subset `S` of `G/N` number `\|S\| · \|N\|`; shapes from Mathlib `Subgroup.map` along `Subgroup.subtype` and `QuotientGroup.preimageMkEquivSubgroupProdSet`, read at `56a00585`) |
| `theories/Algebra/Normaliser.v` | original (the normaliser of a subgroup, a subgroup over which the subgroup is normal; for finite `H`, `g⁻¹Hg ⊆ H` puts `g` in it, by counting; shapes from Mathlib `Subgroup.normalizer`, `le_normalizer`, `normal_in_normalizer` and `mem_normalizer_fintype`, read at `56a00585`) |
| `theories/Algebra/SylowExtend.v` | original (`H` acting on `G/H` fixes exactly `N(H)/H`; for `\|H\| = pⁿ` and `pⁿ⁺¹ \| \|G\|`, `p` divides `\|N(H)/H\|`, and Cauchy's theorem there gives a subgroup of order `pⁿ⁺¹` containing `H`; statement and proof plan from Mathlib `Sylow.exists_subgroup_card_pow_succ` in `GroupTheory.Sylow`, read at `56a00585`) |
| `theories/Algebra/Sylow.v` | original (the largest power of `p` dividing a positive number; subgroups of every prime-power order dividing `\|G\|`, each above a given one of smaller order; Sylow subgroups by their order, their existence, their index prime to `p`; shapes from Mathlib `Sylow.exists_subgroup_card_pow_prime_le` and `exists_subgroup_card_pow_prime` in `GroupTheory.Sylow`, read at `56a00585`) |
| `theories/Tensor/SymmetricAlgebra.v` | original over `Tensor/TensorAlgebra`, `FreeModuleOnRec` and `Algebra/QuotientAlgebra` [80] |
| `theories/Tensor/SymmetricAlgebraRec.v` | original over `Tensor/SymmetricAlgebra` and `TensorAlgebraRec` [81] |
| `theories/Tensor/ExteriorAlgebra.v` | original over `Tensor/TensorAlgebra` and `Algebra/QuotientAlgebra` [82] |
| `theories/Tensor/ExteriorAlgebraRec.v` | original over `Tensor/ExteriorAlgebra` and `TensorAlgebraRec` [83] |
| `theories/Tensor/Alternating.v` | original over `Tensor/Multilinear`, `Algebra/Transpositions` and `LinearAlgebra/Determinant` [84] |
| `theories/Tensor/MultilinearExpand.v` | original over `Tensor/Multilinear`, `Algebra/FreeModuleRec` and `LinearAlgebra/FunSum` [85] |
| `theories/Tensor/AlternatingDet.v` | original over `Tensor/MultilinearExpand`, `Alternating` and `LinearAlgebra/FunSum` [86] |
| `theories/Tensor/ExteriorWedge.v` | original over `Tensor/ExteriorAlgebra`, `AlternatingDet` and `MultilinearExpand` [87] |
| `theories/Tensor/ExteriorWords.v` | original over `Tensor/MultilinearExpand` and `Alternating` [88] |
| `theories/Tensor/ExteriorLift.v` | original over `Tensor/ExteriorWords`, `ExteriorWedge` and `ExteriorAlgebra` [88] |
| `theories/Tensor/ExteriorPower.v` | original over `Tensor/ExteriorWedge` and `ExteriorAlgebraRec` [89] |
| `theories/Tensor/ExteriorTop.v` | original over `Tensor/ExteriorLift`, `ExteriorPower` and `ExteriorWedge` [89] |
| `theories/Tensor/JacobianArray.v` | original over `Tensor/Contraction` and `Analysis/VecChainRule` [90] |
| `theories/Tensor/HessianArray.v` | original over `Tensor/JacobianArray`, `Analysis/SecondPartials` and `Taylor2` [91] |
| `theories/Tensor/IteratedPartials.v` | original over `Analysis/SecondPartials` and `Tensor/Shape` [92] |
| `theories/Tensor/ArrayForm.v` | original over `Tensor/MultilinearExpand` and `Tensor/Shape` [93] |
| `theories/Tensor/HigherDerivative.v` | original over `Tensor/ArrayForm` and `Tensor/IteratedPartials` [94] |
| `theories/Tensor/IteratedDirectional.v` | original over `Tensor/HigherDerivative` and `Analysis/ContinuousPartials` [95] |
| `theories/Tensor/Backprop.v` | original over `Analysis/GradientProduct` and `Gradient` [96] |
| `theories/Tensor/Tape.v` | original over `Tensor/Backprop`, `MultilinearExpand` and `Analysis/GradientProduct` [97] |
| `theories/Tensor/VectorBackprop.v` | original over `Tensor/Backprop` and `JacobianArray` [98] |
| `theories/Tensor/VectorJacobian.v` | original over `Tensor/VectorBackprop`, `JacobianArray` and `Analysis/GradientProduct` [98] |
| `theories/Tensor/VectorCompose.v` | original over `Tensor/VectorJacobian` [98] |
| `theories/Tensor/ArrayGradient.v` | original over `Tensor/JacobianArray` and `Shape` [99] |
| `theories/Tensor/AffineLayer.v` | original over `Tensor/ArrayGradient` and `VectorJacobian` [99] |

Notes:

1. (orbits an equivalence relation, the stabiliser a subgroup, the orbit-stabiliser equivalence and its count by Lagrange; shapes from Mathlib `MulAction.orbitEquivQuotientStabilizer`, `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`)
2. (the symmetric group under Funext; transpositions on a type with decidable paths; shapes from Mathlib `Equiv.Perm`, `Equiv.swap`)
3. (the sign as the parity of inversions, a group homomorphism; shapes from Mathlib `Equiv.Perm.sign`, `sign_mul`, `sign_swap`)
4. (the normal closure as the subgroup generated by an inductive family of conjugates, with its universal property; shapes from Mathlib `Subgroup.normalClosure`, `Subgroup.normalClosure_normal`, `Subgroup.normalClosure_le_normal`)
5. (commutative ring expressions normalised by sorting signed monomials and cancelling opposite neighbours; the shape of Rocq Stdlib `ring`'s Ring_polynom, nothing copied; the monomials' comparison and sorting in `Numbers/Monomial` since 2026-10-22)
6. (the reflective `cring_paths` tactic proving ring identities without a decidable or Prop-valued equality; the method of Rocq Stdlib `ring`, nothing copied; a monomial's product is `Numbers/Monomial`'s since 2026-10-22)
7. (the homomorphism from the free module of rank `n` given by `n` elements, unique; shapes from Mathlib `Basis.constr`, `Basis.constr_basis`, `Basis.ext`)
8. (operations on coefficient lists with the Horner product, and their coefficients; shapes from Mathlib `Polynomial.coeff_add`, `coeff_neg`, `coeff_smul`)
9. (`peq` equality of coefficients, a congruence for sums, negatives, scalars, shifts and Horner products in each argument; shape from Mathlib `Polynomial.ext_iff`)
10. (polynomials as the set quotient of coefficient lists, a module with the Horner identity; shapes from Mathlib `Polynomial`, `Polynomial.C`, `Polynomial.X`)
11. (the commutative ring by induction on lists through the Horner identity; shapes from Mathlib `Polynomial.commRing`, `Polynomial.C_mul'`, `Polynomial.X_mul`)
12. (evaluation by Horner's rule along a ring homomorphism, unique; shapes from Mathlib `Polynomial.eval₂`, `Polynomial.eval₂RingHom`, `Polynomial.ringHom_ext`)
13. (degree bounds as vanishing coefficients, and the top coefficient of a product by a monic; shapes from Mathlib `Polynomial.degree_lt_iff_coeff_zero`, `Polynomial.Monic`, `Polynomial.coeff_mul_degree_add_degree`)
14. (division by a monic polynomial, unique; shapes from Mathlib `Polynomial.divByMonic`, `Polynomial.modByMonic`, `Polynomial.div_modByMonic_unique`)
15. (families of classes on `Fin n` by induction on `n`, without choice or Univalence, with `fin_quotient_rec` and `fin_merely_choice`; the shape of Coq-HoTT `Classes.theory.ua_quotient_algebra` `quotient_ind_prop_family_prod` and `Spaces.Finite.Finite` `finite_choice`)
16. (divisibility as the principal-ideal predicate `multiples_of` of `IdealGenerated`, no second definition; statement list from Stdlib `Znumtheory`, generalised to a commutative ring)
17. (in a finite abelian group `x ^ |G| = e`, by comparing the product of an enumeration with the product of its translates; statement from Mathlib `pow_card_eq_one`)
18. (a list without repetition closed under a fixed-point-free involutive inverse has product one; Gauss, Disquisitiones art. 77)
19. (span, linear independence, the standard basis, the columns of a matrix; statement list from Mathlib `Submodule.span`, `LinearIndependent`, `Pi.basisFun`, `Matrix.mulVec`)
20. (matrices equivalent to module maps, the inverse matrix, invertible iff the action is an equivalence; statement list from Mathlib `LinearMap.toMatrix'`, `Matrix.toLin'_mul`, `LinearMap.ker_eq_bot`)
21. (clearing a column by one matrix, invertible when the pivot row's own multiple is zero; the clearing step of UniMath `gauss_clear_column`)
22. (solutions as a translate of the kernel, unique when the matrix is invertible, unchanged by an invertible left factor; statement shapes from Mathlib `Matrix.mulVec`, `LinearMap.ker`)
23. (solvability decided from the pivoted form by induction on columns peeling the last, computing, checked over the two-element field; the search over `Fin m` moved to `Combinatorics/FinSearch` on 2026-10-20)
24. `Finset.prod_equiv`, `Equiv.Perm.sign_mul`; the sums over a finite type moved to `Combinatorics/FiniteSumTypes` on 2026-10-20
25. Mathlib `Matrix.det_apply`, `det_one`, `det_transpose`, `det_updateRow_add`, `det_zero_of_row_eq`, `det_permute`
26. `Finset.prod_univ_sum`; the sums over sums and products moved to `Combinatorics/FiniteSumTypes` on 2026-10-20
27. `Matrix.det_of_upperTriangular`, `Matrix.det_of_lowerTriangular`, `Matrix.isUnit_iff_isUnit_det`, `Matrix.det_nonsing_inv`; the decision computes
28. Mathlib `Matrix.dotProduct`, `Matrix.dotProduct_mulVec`; over any commutative ring
29. `real_inner_mul_inner_self_le`, `real_inner_le_norm`, `norm_add_le`; over any ordered field, the square root a section hypothesis
30. `InnerProductSpace.gramSchmidt`, `gramSchmidt_orthogonal`; the definitions compute, checked over the two-element field
31. `orthogonalProjection`, `eq_orthogonalProjection_of_mem_of_inner_eq_zero`, `span_gramSchmidt`
32. from Mathlib `orthogonalProjection_minimal`, `norm_sub_sq_eq_norm_sq_add_norm_sq`; the solution computes, checked over the two-element field
33. (symmetric matrices, the Gram matrix, the inverse of a symmetric matrix; shapes from Mathlib `Matrix.IsSymm`, `Matrix.isSymm_transpose_mul_self`); `gram` and `matrix_inverse_symmetric` moved here from `Statistics/LinearRegression` the same day
34. (positive semidefinite matrices, the Gram matrix and `Bᵀ W B`, the covariance matrix `Dᵀ diag(w) D` of weighted points; textbook statements, shapes from Mathlib `Matrix.PosSemidef`, `Matrix.posSemidef_conjTranspose_mul_self`); the covariance computes, checked over the two-element field
35. (bases, the generated topology, its leastness, continuity into it; Munkres, *Topology*, section 13; UniMath `TopologyGenerated` read for the shapes)
36. (the order topology generated by the boxes of finitely many ray bounds, over any mere relation; rays and intervals open, continuity into it; Munkres, *Topology*, section 14)
37. (the property class `IsMetric` over an explicit distance into `R`; the metric topology generated by the balls, open sets and neighbourhoods by centred balls, a neighbourhood of each of its points open without resizing, metric spaces Hausdorff; Munkres, *Topology*, section 20; Mathlib `Topology.MetricSpace.Pseudo.Defs` for the shapes)
38. (limits along filters and continuity at a point by epsilons, continuity from continuity at every point; Munkres, sections 18 and 21; Mathlib `Metric.tendsto_nhds`, `Metric.continuousAt_iff`, `continuous_iff_continuousAt` for the shapes)
39. (`Rdist` a metric; `Un_cv`, `continuity_pt` and continuity everywhere agree with the topological notions; Munkres, section 21)
40. (`IsCompact` by finite subcovers given as lists of indices of type-indexed open covers; the empty subset, points, binary joins, continuous images, closed subsets as open complements, closed parts of compact subsets under `ExcludedMiddle`; Munkres, *Topology*, section 26; Mathlib `Topology.Compactness.Compact` for the shapes)
41. (compact subsets of a metric space lie in a ball around any point and are closed, by covers indexed by small types; Munkres, sections 26 and 27; Mathlib `IsCompact.isBounded`, `IsCompact.isClosed` for the shapes)
42. (Heine-Borel for `[a, b]` under `ExcludedMiddle` by the supremum argument; closed intervals closed; continuous functions bounded on `[a, b]` again, from compactness; Munkres, section 27; Mathlib `isCompact_Icc` for the shape)
43. (the carrier of a metric a set; `IsCauchy`, convergent sequences Cauchy, limits unique; `IsComplete`; `R` complete from section 5's `R_complete`, whose `Cauchy_crit` is `IsCauchy Rdist` by definition; Munkres, *Topology*, section 43; Mathlib `Metric.cauchySeq_iff`, `CompleteSpace` for the shapes)
44. (`IsContraction`; the iterates Cauchy by the tail bound `(1 - k) d(xₘ, xₚ₊ₘ) ≤ kᵐ (1 - kᵖ) d(x, f x)`; fixed points unique; the Banach fixed-point theorem for a merely inhabited complete space, the iterates from any point tending to the fixed point; `x / 2 + 1` on `R` fixes `2`; Munkres, section 43 and exercise 7 of section 45; Mathlib `Topology.MetricSpace.Contracting` for the shapes)
45. (the discrete and indiscrete functors from sets; discrete ⊣ forgetful, and forgetful ⊣ indiscrete under Univalence, units and counits identities; Munkres, *Topology*, section 13; Mac Lane, *Categories for the Working Mathematician*, section IV.1)
46. (under Univalence a homeomorphism gives a path of spaces on sets along which transport is the homeomorphism, so isomorphisms out of a space are a retract of based paths and `top_precategory` is univalent; paths are homeomorphisms; the structure identity principle of the HoTT Book, section 9.8)
47. (subsets resized into a lower universe, so the opens inside a subset form a family in its own universe, and the propositions' universe lies above `Set`; Univalence for the extensionality of opens; the interior open and greatest, a neighbourhood of each of its points open, continuity from continuity at every point (the metric cases, proved directly in `Metric` and `MetricLimit`, were recovered here until 2026-10-20); UniMath `Topology.Topology` `neighborhood_isOpen` at commit `5ed6c6b7` and Munkres, *Topology*, sections 13, 17 and 18, for the statements)
48. (opens with a property indexed by resized subsets; compact subsets and points of a Hausdorff space closed (`MetricCompact`'s `compact_closed` was recovered here until 2026-10-20); under `ExcludedMiddle` a continuous bijection from a compact space onto a Hausdorff space a homeomorphism; Munkres, *Topology*, sections 17 and 26, for the statements)
49. (the property class `IsInnerProduct` over an explicit inner product with values in an ordered field, a refinement of `IsLeftModule`; linearity on the right, Cauchy-Schwarz in squared form, any ordered field over itself by multiplication; until 2026-10-20 `Topology/InnerProduct`, over the reals only, when it moved to section 11 and `EuclideanNorm`'s `cauchy_schwarz` became its instance at the dot product; Kreyszig, *Introductory Functional Analysis with Applications*, sections 3.1 and 3.2, for the statements; FormalML `CertRL/LM/hilbert` not used, being LGPL-3)
50. (the norm, its homogeneity, `|ip u v| ≤ ‖u‖ ‖v‖`, the triangle inequality and finite sums, the induced metric `IsMetric`, `Rdist` on the reals; Kreyszig, section 3.1, for the statements)
51. (midpoints, in a convex subset since 2026-10-20, when `IsConvex` and `subspace_convex` (now `submodule_convex`) moved to `Algebra/Convex`; the parallelogram law and its midpoint form; the tactic `inner_expand`; Kreyszig, *Introductory Functional Analysis with Applications*, sections 3.1 and 3.3, for the statements)
52. (`IsNearest`; nearest points of a convex subset unique, by the midpoint identity, and characterised by `ip (x - y) (z - y) ≤ 0`; Kreyszig, section 3.3, theorem 3.3-1 and lemma 3.3-2; Mathlib `norm_eq_iInf_iff_real_inner_le_zero` for the shape)
53. (propositions resized to the lowest universe under `ExcludedMiddle`; points of a convex subset near the infimum of the distances near each other, and a sequence of them Cauchy; the nearest point of a closed convex inhabited subset of a Hilbert space under `ExcludedMiddle` and the kernel's `HasTrChoice 0 nat`, the limit of a minimising sequence; Kreyszig, section 3.3, theorem 3.3-1; FormalML `ProbTheory/OrthoProject` `ortho_projection_hilbert` read for the shape at commit `8ee433dc802fca35f6bceb6dacb69d3c1315e886`, its proof being in the LGPL-3 `CertRL/LM/hilbert`, not used)
54. (the orthogonal complement, a subspace; nearest points of a subspace as orthogonal residues; orthogonal decompositions unique; the projection onto a closed subspace of a Hilbert space, its uniqueness, the decomposition, idempotence, linearity, Pythagoras and `‖P x‖ ≤ ‖x‖`; Kreyszig, sections 3.3 and 3.4, theorem 3.3-4; Mathlib `orthogonalProjection` for the shapes)
55. (`IsLinearFunctional` over a module, its kernel a subspace; `IsBounded`; bounded functionals continuous and continuous ones bounded; the kernel of a bounded functional closed; `ip z` bounded; `inner_ext`; Kreyszig, *Introductory Functional Analysis with Applications*, sections 2.7 and 2.8, for the statements)
56. (representing vectors unique; the Riesz representation theorem under `ExcludedMiddle` and `HasTrChoice 0 nat`, by projecting onto the kernel; the representing vector attains the bound; Kreyszig, section 3.8, theorem 3.8-1; FormalML `CertRL/LM/continuous_linear_map` LGPL-3, not used)
57. (`IsBilinear` of `Algebra/Bilinear` since 2026-10-19, in place of its own class, `IsBoundedForm`, `IsCoercive`; the inner product bounded and coercive; solutions of `a u = f` unique for a coercive form; Evans, *Partial Differential Equations*, section 6.2.1, for the definitions)
58. (the operator `form_op` of a bounded form by Riesz, respecting differences and bounded by `m`; the Lax-Milgram theorem under `ExcludedMiddle` and `HasTrChoice 0 nat`, as the fixed point of the contraction `u - ρ (A u - z)`; Evans, section 6.2.1, theorem 1; Brezis, corollary 5.8, for the proof; FormalML `CertRL/LM/lax_milgram` LGPL-3, not used)
59. (the sup distance on `X -> R` for finite `X`; a metric under `Funext`, complete through coordinate limits; FormalML CertRL/mdp's `Rmax_norm` and `Rfct_CompleteSpace` build the same space, none of their proofs used)
60. (`IsBilinear` for maps `M -> N -> P` of left modules; homomorphisms in each argument, zero and negatives; composites with homomorphisms; multiplication and the scalar action over a commutative ring; Mathlib `LinearMap.BilinMap` for the statement shapes)
61. (`IsAlgebra R A`, a ring and a left module with the action commuting with multiplication on both sides; the structure map `r ↦ r 1` a ring homomorphism; multiplication by a fixed element linear on either side; two-sided ideals submodules; a commutative ring over itself; Mathlib `Algebra`, `Algebra.ofModule` for the statement shapes)
62. (formal sums, lists of coefficient-generator pairs on any type; scaling; the steps that swap, merge and drop terms, compatible with concatenation; Mathlib `LinearAlgebra.Finsupp` for the statement shapes)
63. (the free module on a type as the set quotient of formal sums by the steps; terms moving past sums; the left module laws; the generators)
64. (evaluation of formal sums; the induced homomorphism, sending each generator to its image, and its uniqueness; the free module on `Fin n` isomorphic to `fvec n`; Mathlib `Finsupp.linearCombination` for the statement shapes)
65. (updating one coordinate of a dependent function on `Fin n`; `IsMultilinear` for a family of modules; a homomorphism in each coordinate, zero when a coordinate is, composites with homomorphisms; on `Fin 2`, `IsBilinear f` iff the uncurried map is multilinear; Mathlib `LinearAlgebra.Multilinear.Basic` for the statement shapes)
66. (homomorphisms out of `Rᵐ ⊗ Rⁿ` determined on pure tensors of basis vectors; the Kronecker delta on pairs; `Rᵐ ⊗ Rⁿ ≃ Rᵐⁿ` as modules through `equiv_fin_mul`, basis to basis, the coordinates of `u ⊗ w` the products `u i * w j`; Mathlib `Basis.tensorProduct` for the statement shapes)
67. (the Kronecker product of matrices, its entries at pairs of indices; it represents `f_A ⊗ f_B` through `Tensor/TensorFree`'s isomorphisms; the mixed product law from functoriality and the faithfulness of the matrix action, with no sum reindexed; the Kronecker product of identities the identity; transposition distributing over it by computation; Mathlib `Matrix.kroneckerMap`, `Matrix.mul_kronecker_mul` for the statement shapes)
68. (shapes as lists of dimensions; index tuples; the size of a shape; `idx (s ++ t) ≃ idx s × idx t`; `idx s ≃ Fin (size s)`, lexicographic through `equiv_fin_mul`; exchanging two adjacent coordinates at a position, an involution, commuting with splitting the index before it; inserting a repeated coordinate at a position; the shape `[n, ..., n]` of `k` equal dimensions and the word of an index into it; numpy's `ndarray.shape` and `ravel_multi_index` for the statement shapes)
69. (arrays of a shape as a left module; pulling back along a map of indices, linear; reshaping between shapes of equal size, its identity and composition laws, an equivalence; transposing adjacent indices at a position, an involution, the matrix transpose on `[m; n]` by computation; vectors and matrices as arrays; the outer product, bilinear; numpy's `reshape`, `transpose`, `outer` for the statement shapes)
70. (contracting adjacent indices at a position, linear; the matrix product, the action on vectors and the trace as contractions of outer products, Einstein summation, all by computation; `Rᵐ ⊗ Rⁿ ≃` arrays of shape `[m; n]` as modules, `u ⊗ w` to the outer product; Kronecker entries as outer-product entries; numpy's `einsum`, `tensordot` for the statement shapes)
71. (the free module on words with concatenation extended bilinearly: linear on each side, associative and unital by reduction to words, an `R`-algebra; the homomorphism to an algebra sending a word to the product of its letters' images, a ring and module homomorphism, and its uniqueness; Mathlib `FreeAlgebra`, `FreeAlgebra.lift` for the statement shapes)
72. (the multilinearity relations in each letter of a word; the two-sided ideal they generate; `T(M)` the quotient ring, an `R`-algebra by `Algebra/QuotientAlgebra` since 2026-10-20; classes of words multilinear, multiplicative under concatenation; `ι : M -> T(M)` linear; Mathlib `TensorAlgebra` for the statement shapes)
73. (the relations vanish under the free algebra's homomorphism, so the generated ideal lies in its kernel; the induced algebra homomorphism `T(M) -> A` extending a linear `f`, a ring and module homomorphism with `talg_rec ∘ ι = f`; its uniqueness and the extensionality of algebra homomorphisms out of `T(M)`; Mathlib `TensorAlgebra.lift`, `lift_unique` for the statement shapes)
74. (real functions on a metric space continuous exactly in the epsilon-delta sense; constants, sums, negations, differences, constant multiples, absolute values, maxima and minima continuous; the set where one lies below another open; bounded on a compact space; Rudin, *Principles of Mathematical Analysis*, 4.9 and 4.15, for the statements)
75. (`IsFunctionAlgebra`, predicates on `X -> R` with the constants, closed under pointwise sums and products; closed under polynomial functions; the pointwise uniform closure, closed under sums and multiples and closed; separating points, and under `ExcludedMiddle` two-point interpolation; the polynomial functions an example; Rudin, 7.28 to 7.31)
76. (the positive integers are multiplicative; `of_int` is the only ring map out of `Int`; `Q` and the localisation of `Int` at the positive integers are ring-equivalent, mutually inverse on classes by definition; any two ring maps out of `Q` agree, by `loc_rec_unique`, so `of_Q` is the only ring map to an ordered field; statement shapes from Coq-HoTT `Classes.interfaces.rationals` at `fd312335d7949eb2b29aa33ad8552d5f49018a32` and Mathlib `eq_intCast`, `RingHom.ext_rat`; known defect 1 of the section 9 review)
77. (the units of a commutative ring: `ring_unit`, uniqueness of inverses, a proposition; closed under one and products; the abelian group of units, its powers computed in the ring; shapes from Mathlib `IsUnit`, `Units` and `Units.instCommGroup`. Replaces the `zmod n`-only units of `NumberTheory/IntModFinite` and `Euler`, known defect 1 of the section 10 review)
78. (`IsConvex K C` over a module over `K`, defined once on 2026-10-20 in place of `Topology/Parallelogram`'s `IsConvex`, `Optimization/ConvexSet`'s `IsConvexSet` and `Optimization/ConvexVec`'s `IsConvexSetVec`; the whole module, intersections and submodules convex; Boyd and Vandenberghe, *Convex Optimization*, section 2.1, for the definition; Mathlib `Convex` for the shape)
79. (the quotient of an `R`-algebra by a two-sided ideal: its scalar action, module and algebra structure on the quotient ring's own group, the projection linear, the induced map linear; definitions, not global instances, which each quotient declares with its algebra given, since instance search through them does not end on a quotient of a quotient; Mathlib `Ideal.Quotient.algebra`, `Ideal.Quotient.liftₐ` for the statement shapes)
80. (the ideal of `T(M)` generated by the commutators `ι u ι v - ι v ι u`; `S(M)` the quotient, an `R`-algebra; letters commute, so classes of words commute, and every two elements commute by linearity in each factor over the free algebra; a commutative ring; its operations opaque to instance search; Mathlib `SymmetricAlgebra` for the statement shapes)
81. (the commutators vanish under `talg_rec f` into an algebra whose multiplication commutes; the induced ring and module homomorphism `S(M) -> A` with `salg_rec ∘ ι = f`, its uniqueness and the extensionality of algebra homomorphisms out of `S(M)`; Mathlib `SymmetricAlgebra.lift`, `algHom_ext` for the statement shapes)
82. (the ideal of `T(M)` generated by the squares `ι u ι u`; `Λ(M)` the quotient, an `R`-algebra; `ι u ι u = 0`, and anticommutation `ι u ι v = - (ι v ι u)` from the square of `ι (u + v)`; a word with a repeated letter vanishes; Mathlib `ExteriorAlgebra`, `ι_sq_zero`, `ι_mul_ι_comm` for the statement shapes)
83. (the squares vanish under `talg_rec f` when `f u * f u = 0`; the induced ring and module homomorphism `Λ(M) -> A` with `ealg_rec ∘ ι = f`, its uniqueness and the extensionality of algebra homomorphisms out of `Λ(M)`; Mathlib `ExteriorAlgebra.lift`, `hom_ext` for the statement shapes)
84. (`IsAlternating f` for a map on `Fin n`-indexed families, zero on a family with two equal entries; for a multilinear alternating `f`, exchanging two entries negates the value, the two entries' bilinear map vanishing on the diagonal; the permutations acting by `sign_ring` a subgroup containing the transpositions, so all of them, by `transpositions_generate`; the Leibniz determinant multilinear and alternating in its rows; Mathlib `AlternatingMap.map_swap`, `map_perm` for the statement shapes. `PermSum`'s `sign_ring_sq` added with it)
85. (`fsum` forms of the scalar sum laws in a module; `fjoin`, `k` entries of any type and one more, a multilinear map linear in the last and multilinear in the others, over any module since top exterior power (c2); a multilinear map of `k` vectors of `Rᵐ` the sum over index maps `Fin k -> Fin m` of coordinate products times its values at basis families, by induction on `k` through `equiv_fun_succ`, `fsum_prod` and `fsum_swap`; Mathlib `MultilinearMap.map_sum`, `Basis.ext_multilinear` for the statement shapes. `FunSum`'s `fsum_injective` generalised with it to any commutative monoid)
86. (an alternating multilinear map of `n` vectors of `Rⁿ` is `det v` times its value at the basis: in the expansion the non-injective terms vanish, by `fsum_injective`, and a permutation contributes its sign, by `alternating_perm`; two such maps agreeing at the basis agree; the determinant the only one with value `1` there; Mathlib `AlternatingMap.eq_smul_basis_det`, `Basis.det_unique` for the statement shapes)
87. (the ordered product `ι (v 0) ⋯ ι (v (n-1))` in `Λ(M)`, by recursion on `n` with the last letter on the right; multilinear through `fjoin`, `ι` linear and the multiplication bilinear; a letter already in the product, multiplied on the right, gives zero, by anticommutation and `ι u ι u = 0`, so the product is alternating; in `Λ(Rⁿ)` it is `det v` times the product of the basis vectors, by `alternating_det`, and permuting the letters multiplies it by the sign; Mathlib `ExteriorAlgebra.ιMulti` for the statement shape)
88. (an alternating `n`-linear map `g` on `M` induces a linear map `Λ(M) -> N` taking `ι (v 0) ⋯ ι (v (n-1))` to `g v`: on the free algebra a word of `n` letters goes to `g` of them, read from its last letter through `fjoin`, any other word to `0`; a linear map out of the free algebra vanishes on a generated ideal once it vanishes on each relation between two words, so multilinearity of `g` passes it through the tensor algebra and `g` alternating through the exterior algebra; Mathlib `ExteriorAlgebra.liftAlternating` for the statement shape)
89. (`Λⁿ(M)` as the image of the free module on `n`-tuples, the span of the `n`-fold products; `Λ(f)` for a linear `f`, taking products of letters to products of images and `Λⁿ` into `Λⁿ`, a functor; for `M = Rⁿ` the lift of `det` a coordinate taking `ι e₀ ⋯ ι eₙ₋₁` to `1`, so the top power is spanned by and free on it, `R ≃ Λⁿ(Rⁿ)` as modules; `Λ(f)` multiplies it by `det (f e)`, so the determinant of a composite is the product; Mathlib `exteriorPower`, `ExteriorAlgebra.map` for the statement shapes)
90. (the Jacobian array of a linear map, its entries the partial derivatives of a map it is the derivative of, and any array of partials equal to it; the Jacobian-vector product the derivative applied, the vector-Jacobian product the transpose applied, with `w · (J v) = (wᵀ J) · v`; the chain rule `J_{M ∘ L} = J_M J_L` as the contraction of the middle indices of `J_M ⊗ J_L`, from `matrix_of_hom_compose`; vector-Jacobian products composing in reverse order; the gradient of `h ∘ f` the vector-Jacobian product of `h`'s gradient with `f`'s Jacobian; Spivak, *Calculus on Manifolds*, chapter 2, for the statements)
91. (the pairing of two arrays of shape `[n]` and the quadratic form `hᵢ Aᵢⱼ hⱼ` as contractions, by computation; the Hessian the Jacobian array of the gradient field's derivative; its array fixed by the transposition of its indices, from `hessian_symmetric`; `taylor2` restated with every product a contraction; Spivak, *Calculus on Manifolds*, chapter 2, for the statements)
92. (iterated partials named by words of coordinates, the last letter taken first, over all of `Rⁿ`; with continuous partials, exchanging two adjacent letters keeps the partial: at the front by `hessian_symmetric`, under a prefix by uniqueness of the derivative of two equal maps; the partials of order `k` as an array of shape `[n, ..., n]`, fixed by the transposition of any two adjacent indices through `equiv_idx_app_swap`; Spivak, *Calculus on Manifolds*, chapter 2, for the statements)
93. (the `k`-linear form of an array of shape `[n, ..., n]`, by recursion peeling the first index against the last vector, as `fjoin` adds vectors; multilinear, each case reduced to a join `fjoin w z` by `fjoin_eta`; its value at the basis vectors of an index the entry, by `sum_fin_single`, so the form determines the array; for an array read off words, unchanged by exchanging the vectors at positions `p` and `p + 1` when the words are unchanged by exchanging those letters; Mathlib `MultilinearMap` for the shapes)
94. (the derivative form of order `k` as the form of the array of partials; multilinear; at basis vectors the partial they name; of order one the directional derivative `g · v`, the gradient's entries the first partials by uniqueness of derivatives; symmetric under adjacent exchanges by `partials_swap`; Spivak, *Calculus on Manifolds*, chapter 2, for the statements)
95. (the derivative form of order `k + 1` as the directional derivative of the form of order `k`, for continuous partials: each partial of order below `K` has its next partials as gradient by `continuous_partials_gradient`, and the form is linear in its array; along a line `t ↦ y + t v`, the derivative of the form of order `k` on `v, ..., v` is the form of order `k + 1`; Spivak, *Calculus on Manifolds*, chapter 2, for the statements)
96. (scalar expressions over `Rⁿ` from coordinates, constants, sums, products and primitives carrying their derivatives; evaluation; the backward pass propagating the adjoint of the value to the inputs, linear in its seed by induction; at seed `1` the gradient, by induction with `grad_coord`, `grad_plus`, `grad_mult` and `grad_compose`; the forward tangent, with `⟨backward e x a, v⟩ = a · tangent e x v`; substitution of expressions for variables, evaluated by evaluating the substitutes; 2026-10-20; Certigrad (Selsam, Liang and Dill, ICML 2017, PMLR 70), section 4.2, equation (3), page 5, for the statement's shape)
97. (a tape as steps that are expressions of `Tensor/Backprop` over the inputs and earlier slots, then an output slot; evaluation extending the slots by `fjoin`; the reverse sweep passing each slot's adjoint back through its step and adding it to the earlier slots'; linear in its seed by induction; the gradient through `y ↦ F (fjoin y (φ y))` by the chain rule, the extension split as `fjoin y 0` plus `φ` in the last slot so no coordinatewise criterion is needed; inlining by substitution, with the same value, so the same gradient by `grad_unique`; 2026-10-20; Certigrad (Selsam, Liang and Dill, ICML 2017, PMLR 70), section 4.2, equation (3), page 5, for the statement's shape)
98. (vector expressions over `Rⁿ` from the input, constants, products by constant matrices, sums, elementwise products and primitives, and the sum over the index; the backward pass composing vector-Jacobian products; each coordinate a scalar expression of `Tensor/Backprop`, the backward pass the seed weighing the coordinates' gradients by induction with `sexpr_backward_seed`, so the vector-Jacobian product with their array; its entries the partials by `grad_partial`, so the Jacobian array of any derivative by `jacobian_array_unique`; the gradient of `a · e` by `grad_sum_fin`, added to `Analysis/GradientProduct`; the forward pass the Jacobian-vector product, transposed by `dot_array_vjp`; substitution for the input, the backward pass of the composite the inner after the outer, by additivity in the seed; 2026-10-20; Certigrad (Selsam, Liang and Dill, ICML 2017, PMLR 70), section 4.2, for the statement's shape)
99. (an array flattened by `equiv_idx_fin` and unflattened, the two inverse; the gradient with respect to an array as the gradient of the unflattened map at the flattened point, unique, read entrywise from any gradient of the flattened map; a descent step on the flattened parameters taken entrywise; the gradient of `θ ↦ ℓ (M θ + c)` with entries `δ · M eₖ` by `grad_compose_vjp`; for the affine layer, `Wᵀ δ` by `dot_matrix_apply`, `δ` by `dot_fbasis_r`, and `δ xᵀ` as only the term of the entry survives the double sum, by `sum_fin_single` twice and the injectivity of the numbering; `δ` the backward pass of a vector expression at seed `1` by `vexpr_gradient_correct`; 2026-10-20; Certigrad (Selsam, Liang and Dill, ICML 2017, PMLR 70), section 4.2, for the statement's shape)
100. (Wilson's theorem in any decidable field: a list without repetition of exactly the nonzero elements has product `-1`, by `InversePairs` and `Hierarchy/DecField`'s square roots of one; Gauss, Disquisitiones art. 77)
101. (reciprocals of successors bounded; closed subsets of a metric space contain the limits of their sequences under `ExcludedMiddle`, and conversely under `HasTrChoice 0 nat`; a limit of points within `ρ + 1 / (n + 1)` of `x` within `ρ` of it; moved from `NearestExists` on 2026-10-21 (S12-6))
102. (the max metric on a product of metric spaces; the product of two compact subsets compact by the tube lemma, without `ExcludedMiddle`)
103. (Heine-Borel in `R`ⁿ, a subset compact exactly when closed and bounded, under `ExcludedMiddle`; boxes compact by induction on `n` through `CompactProduct`, in the sup metric, which has the Euclidean metric's open sets; Lebl, *Basic Analysis I*, version 6.3, Theorem 7.4.14, p. 284, for the statement, proved there through sequential compactness)
104. (the norm `sqrt (ip v v)` of any inner product over an ordered field with a square root as a section hypothesis: non-negative, its square, unique, zero only at zero, signs, non-negative scalars, `ip u v ≤ ‖u‖ ‖v‖`, the triangle inequality and finite sums; from 2026-10-22, fixing known defect S11-8, `EuclideanNorm`'s norm is its instance at the dot product and `Topology/InnerNorm`'s at the reals' square root, both of which proved these facts themselves before; Kreyszig, section 3.1, for the statements; Mathlib `norm_smul`, `real_inner_le_norm`, `norm_add_le` for the shapes)
