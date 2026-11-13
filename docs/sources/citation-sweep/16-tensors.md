# Citation sweep, section 16: Multilinear algebra and tensors

The sweep's verdicts for the files of section 16 of the concept map
([../../concept-map/16-tensors.md](../../concept-map/16-tensors.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Batch 158 (Coq-HoTT at `fd312335`, `Algebra.AbGroups.TensorProduct`):

- `ab_tensor_prod_ind_hprop_triple`: induction over pure tensors `a ⊗ (b ⊗ c)` of a triple tensor product; section 16, Tensor products (b). (The naturality lemmas and `equiv_ab_tensor_prod_rec` read with it are row (d).)

Batch 158 (Mathlib at `56a00585`, exterior and symmetric algebras):

- `ExteriorAlgebra.map_id`, `map_comp_map`, and `exteriorPower.map`, `map_id`, `map_comp`: `Λ` and `Λⁿ` as functors on linear maps; section 16, The top exterior power (c2).
- `ExteriorAlgebra.ι_mul_prod_list`: `ι (f i)` times the product of the `ι (f j)` (`i` among the `j`) is zero; section 16, The top exterior power (c1).
- `ExteriorAlgebra.ιMulti_span_fixedDegree`: the span of the `n`-fold products is `(range ι)ⁿ`; section 16, The top exterior power (c2).
- `Module.Basis.ext_alternating`: alternating maps agreeing on injective families of basis vectors are equal; section 16, The top exterior power (b).
- `SymmetricAlgebra.algebraMapInv`: the augmentation `S(M) → R`, killing `ι`; section 16, The tensor algebra (b).
Batch 158 (Mathlib at `56a00585`):

- `LinearAlgebra/Matrix/Kronecker`, `Matrix.trace_kronecker`: `trace (A ⊗ₖ B) = trace A * trace B`; section 16, Tensor products (c).
- The same, `Matrix.det_kronecker`: `det (A ⊗ₖ B) = det A ^ card n * det B ^ card m`; section 16, Tensor products (c).
- `LinearAlgebra/TensorProduct/Matrix`, `TensorProduct.toMatrix_comm`: the matrix of `M ⊗ N ≃ N ⊗ M` in the product bases is the permutation matrix of the swap; section 16, Tensor products (c).
- `Algebra/FreeAlgebra`, `FreeAlgebra.equivMonoidAlgebraFreeMonoid`: the free algebra is the monoid algebra of the free monoid; section 16, The tensor algebra (a).
Batch 158 (Lebl, *Basic Analysis II*, version 6.3, section 8.6):

- Lebl, Exercise 8.6.1, p. 62: for a `C²` map, a second difference quotient in the values of `f` alone tends to `∂²f/∂x_l∂x_m(p)`; section 16, Tensor calculus on `R`ⁿ (b′).
- Lebl, Exercise 8.6.2, p. 62: `xy(x²−y²)/(x²+y²)` has continuous first partials but unequal mixed second partials at the origin; section 16, Tensor calculus on `R`ⁿ (b′).
- Lebl, p. 62, the remark after Proposition 8.6.2's proof: only the two mixed second partials need be continuous; section 16, Tensor calculus on `R`ⁿ (b′).
- Lebl, Exercise 8.6.5, p. 62: for a `C²` map on `R²`, the five-point quotient over `t²` tends to the Laplacian; section 16, Tensor calculus on `R`ⁿ (a).
- Lebl, Exercise 8.6.6, p. 63: on `R²`, first and second partials existing with the second bounded gives `C¹`; section 16, Tensor calculus on `R`ⁿ (b).
Batch 158 (Selsam, Liang and Dill, ICML 2017, PMLR 70, sections 3-4):

- Section 3, p. 4: the derivative of softplus `log(1 + exp x)` is `exp x / (1 + exp x)` (`gsplus_spec`); section 16, Reverse-mode automatic differentiation (a), as a primitive.
- Section 4.3, p. 6: distributions as a monad (`sample`, `det`, `compose`) with `E (det xs) f = f xs` and `E (compose d₁ d₂) f = E d₁ (λx, E (d₂ x) f)`; section 16, Reverse-mode automatic differentiation (d).
- Section 4.1, p. 5: graph optimisations (integrating out part of the objective) keep the expected cost and its gradient; section 16, Reverse-mode automatic differentiation (d).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Tensor/FormalSum.v` | wrong result or page | Mathlib at `56a00585`, `Data/Finsupp/Defs` (`Finsupp`), `LinearAlgebra/Finsupp/Defs`, read 2026-11-12 | cites no numbered result; the module `LinearAlgebra.Finsupp` is absent at `56a00585` (now a directory); header, ledger note 62 and map (a) corrected |
| `theories/Tensor/FreeModuleOn.v` | wrong result or page | the same | cites no numbered result; the same module name corrected |
| `theories/Tensor/FreeModuleOnRec.v` | matches | Mathlib at `56a00585`, `Finsupp.linearCombination`, `Finsupp.basisSingleOne`, read 2026-11-12 | cites no numbered result; both present |
| `theories/Tensor/Multilinear.v` | matches | Mathlib at `56a00585`, `MultilinearMap`, `Function.update`, read 2026-11-12 | cites no numbered result |
| `theories/Algebra/Bilinear.v` | matches | Mathlib at `56a00585`, `LinearAlgebra/BilinearMap` (`LinearMap.mk₂`, `LinearMap.BilinMap`), read 2026-11-12 | cites no numbered result; `BilinMap` has one module for both arguments, so the header and ledger note 60 now also name `mk₂` |
| `theories/Tensor/TensorProduct.v` | wrong result or page | Coq-HoTT at `fd312335`, `Algebra/AbGroups/TensorProduct`; Mathlib at `56a00585`, `LinearAlgebra/TensorProduct/Defs`, read 2026-11-12 | the Coq-HoTT names present; the module `LinearAlgebra.TensorProduct` is absent at `56a00585` (a directory); header and map (b) corrected |
| `theories/Tensor/TensorRec.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Algebra/AbGroups/TensorProduct`, read 2026-11-12 | upstream's `equiv_ab_tensor_prod_rec` is an equivalence of types; the file proves the computation rule and uniqueness on pure tensors. Header and Coq-HoTT note 37 reworded; (d) added |
| `theories/Tensor/TensorFunctor.v` | wrong result or page | the same | `functor_ab_tensor_prod_idmap` absent at `fd312335`, now `functor_ab_tensor_prod_id`; `functor2_ab_tensor_prod` named for `tensor_map_ext`; the swap's naturality only for endomorphisms, said. Header and Coq-HoTT note 38 corrected |
| `theories/Tensor/TensorUnit.v` | wrong result or page | the same; Mathlib at `56a00585`, `TensorProduct.lid`, `rid` | `ab_tensor_prod_Z_l` absent at `fd312335`, now `ab_tensor_prod_Z_r` and `left_unitor_ab_tensor_prod`; upstream proves the right unit, here the left; isomorphisms, not natural unitors. Header and Coq-HoTT note 39 corrected |
| `theories/Tensor/TensorAssoc.v` | wrong result or page | the same, and `WildCat/MonoidalTwistConstruction` | `ab_tensor_prod_twist_map_tensor`, `ab_tensor_prod_assoc`, `ab_tensor_prod_assoc_tensor` absent at `fd312335`, now `ab_tensor_prod_twist_map_additive_l`, `ab_tensor_prod_twist_twist`, `associator_ab_tensor_prod` (by `associator_twist'`); the isomorphism, not naturality. Header and Coq-HoTT note 40 corrected |
| `theories/Tensor/TensorFree.v` | wrong result or page | Mathlib at `56a00585`, `LinearAlgebra/TensorProduct/Basis` (`Module.Basis.tensorProduct`), `LinearAlgebra/Dimension/Constructions` (`Module.finrank_tensorProduct`), read 2026-11-12 | cites no numbered result; named `Basis.tensorProduct` and `TensorProduct.finrank_tensorProduct`, absent at `56a00585` (now in namespace `Module`); header, ledger note 66 and map (c) corrected |
| `theories/Tensor/KroneckerProduct.v` | matches | Mathlib at `56a00585`, `LinearAlgebra/Matrix/Kronecker`, `LinearAlgebra/TensorProduct/Matrix`, read 2026-11-12 | cites no numbered result; `Matrix.kroneckerMap`, `Matrix.kronecker`, `Matrix.mul_kronecker_mul`, `TensorProduct.toMatrix_map` present |
| `theories/Tensor/Shape.v` | matches | NumPy manual, version 2.5, `ravel_multi_index` (C order), read 2026-11-12 | cites no numbered result; C order is the file's lexicographic numbering |
| `theories/Tensor/TensorArray.v` | matches | NumPy manual, version 2.5, `reshape`, `transpose`, `outer`, read 2026-11-12 | cites no numbered result |
| `theories/Tensor/Contraction.v` | matches | NumPy manual, version 2.5, `einsum`, `tensordot`, read 2026-11-12 | cites no numbered result |
| `theories/Algebra/AlgebraOver.v` | matches | Mathlib at `56a00585`, `Algebra/Algebra/Defs` (`Algebra`, `Algebra.ofModule`), read 2026-11-12 | cites no numbered result; `ofModule` takes the two laws the header names |
| `theories/Tensor/FreeAlgebra.v` | wrong result or page | Mathlib at `56a00585`, `Algebra/FreeAlgebra`, module doc (implementation details), read 2026-11-12 | cites no numbered result; called Mathlib's `FreeAlgebra` a quotient of a free magma algebra; it is a quotient of the inductive `FreeAlgebra.Pre`. Header corrected |
| `theories/Tensor/TensorAlgebra.v` | matches | Mathlib at `56a00585`, `LinearAlgebra/TensorAlgebra/Basic`, read 2026-11-12 | cites no numbered result; the quotient of `FreeAlgebra R M` by `Rel`, as described |
| `theories/Tensor/TensorAlgebraRec.v` | matches | the same | cites no numbered result; `TensorAlgebra.lift`, `ι_comp_lift`, `lift_unique` present |
| `theories/Algebra/QuotientAlgebra.v` | matches | Mathlib at `56a00585`, `RingTheory/Ideal/Quotient/Operations`, read 2026-11-12 | cites no numbered result; `Ideal.Quotient.algebra`, `Ideal.Quotient.liftₐ` present |
| `theories/Tensor/SymmetricAlgebra.v` | matches | Mathlib at `56a00585`, `LinearAlgebra/SymmetricAlgebra/Basic`, read 2026-11-12 | cites no numbered result; Mathlib quotients by the ring congruence of `ι u ι v = ι v ι u`, the same ideal |
| `theories/Tensor/SymmetricAlgebraRec.v` | matches | the same (`SymmetricAlgebra.lift`, `algHom_ext`) | cites no numbered result |
| `theories/Tensor/ExteriorAlgebra.v` | wrong result or page | Mathlib at `56a00585`, `LinearAlgebra/ExteriorAlgebra/Basic`, `LinearAlgebra/CliffordAlgebra/Basic`, read 2026-11-12 | `ExteriorAlgebra.ι_mul_ι_comm` absent at `56a00585`; now `ExteriorAlgebra.ι_add_mul_swap` (here `ealg_iota_plus_comm`). Header and ledger note 82 corrected |
| `theories/Tensor/ExteriorAlgebraRec.v` | matches | the same (`ExteriorAlgebra.lift`, `hom_ext`) | cites no numbered result |
| `theories/Tensor/Alternating.v` | matches | Mathlib at `56a00585`, `LinearAlgebra/Alternating/Basic` (`AlternatingMap`, `map_swap`, `map_perm`), read 2026-11-12 | cites no numbered result |
| `theories/Tensor/MultilinearExpand.v` | wrong result or page | Mathlib at `56a00585`, `LinearAlgebra/Multilinear/Basic`, `LinearAlgebra/Multilinear/Basis`, read 2026-11-12 | `Basis.ext_multilinear` is `Module.Basis.ext_multilinear` at `56a00585`; header and ledger note 85 corrected |
| `theories/Tensor/AlternatingDet.v` | wrong result or page | Mathlib at `56a00585`, `LinearAlgebra/Determinant` (`AlternatingMap.eq_smul_basis_det`, `Module.Basis.det_self`), read 2026-11-12 | `Basis.det_unique` absent at `56a00585`; now `Module.Basis.det_self`, uniqueness `eq_smul_basis_det` at a map with value 1, there for maps into `R` only. Header and ledger note 86 corrected |
| `theories/Tensor/ExteriorWedge.v` | matches | Mathlib at `56a00585`, `ExteriorAlgebra.ιMulti`, `ιMulti_apply`, read 2026-11-12 | cites no numbered result |
| `theories/Hierarchy/FinSnoc.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/Fin`, read 2026-11-12 | cites no numbered result; the definition it describes is present |
| `theories/Tensor/ExteriorWords.v` | matches | none | cites no work |
| `theories/Tensor/ExteriorLift.v` | overstated, reworded | Mathlib at `56a00585`, `LinearAlgebra/ExteriorAlgebra/OfAlternating` (`liftAlternating`), `LinearAlgebra/ExteriorPower/Basic` (`exteriorPower.alternatingMapLinearEquiv`), read 2026-11-12 | claimed the universal property of `Λⁿ(M)`; proves existence (`ealg_lift_wedge`), not uniqueness. Header, section 3's docstring and ledger note 88 reworded; (c3) added |
| `theories/Tensor/ExteriorPower.v` | overstated, reworded | Mathlib at `56a00585`, `ExteriorAlgebra.exteriorPower`, `ιMulti_span_fixedDegree`, `ExteriorAlgebra.map`, read 2026-11-12 | called `Λ` a functor; composites are proved (`ealg_map_compose`), the identity law only in an example on letters. Header and ledger note 89 reworded; the bare `exteriorPower` (a namespace) now `ExteriorAlgebra.exteriorPower` |
| `theories/Tensor/ExteriorTop.v` | wrong result or page | the same | the bare `exteriorPower` corrected to `ExteriorAlgebra.exteriorPower`, header and map (c2); the content as stated |
| `theories/Tensor/JacobianArray.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, chapter 2, for the statements, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Tensor/HessianArray.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, chapter 2, for the statements, no edition or page; closed, as above; "Schwarz's theorem" points to `Analysis/SecondPartials` |
| `theories/Tensor/IteratedPartials.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, chapter 2, for the statements; closed, as above; the whole space only, said |
| `theories/Tensor/IteratedPartialsOpen.v` | overstated, reworded | Lebl, *Basic Analysis II*, version 6.3, section 8.6, Definition 8.6.1 and Proposition 8.6.2 p. 60, Exercise 8.6.3 p. 62, rendered 2026-11-12 | Exercise 8.6.3 is any permutation of the `k` letters; the file proves the exchange of two adjacent letters (`partials_swap_on`) and composes none. Header, docstring of `partials_array_symmetric_on`, ledger note 136 and map (b′) reworded; (b″) added. Proposition 8.6.2 as stated, `partials_swap_front_on` at `w = nil` |
| `theories/Analysis/OpenVec.v` | matches | none | cites no work |
| `theories/Tensor/ArrayForm.v` | source unread | Mathlib at `56a00585`, `MultilinearMap` present, read for the shape, 2026-11-12 | cites Spivak, *Calculus on Manifolds*, chapter 2, for the statements; closed, as above |
| `theories/Tensor/HigherDerivative.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, chapter 2, for the statements; closed, as above |
| `theories/Tensor/IteratedDirectional.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, chapter 2, for the statements; closed, as above |
| `theories/Analysis/GradientProduct.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, chapter 2, for the statements, no edition or page; closed, as for `Tensor/JacobianArray` |
| `theories/Tensor/Backprop.v` | differs, says so | Selsam, Liang and Dill, ICML 2017, PMLR 70 (no printed pages; counted from the first), section 4.2, equation (3), p. 5, rendered 2026-11-12 | cites (3) for the shape without the expectation, and says so; expressions are trees, shared intermediates left to the tape |
| `theories/Tensor/Tape.v` | differs, says so | the same | the deterministic shape of (3) over a straight-line tape, without the expectation, said |
| `theories/Tensor/VectorBackprop.v` | overstated, reworded | the same, sections 4.1-4.2, pp. 4-5, rendered 2026-11-12 | cited section 4.2 for a correctness this file does not prove (it defines the expressions and both passes); now points to (3), proved without the expectation in `Tensor/VectorJacobian`, and notes (3) is stated for scalar values |
| `theories/Tensor/VectorJacobian.v` | overstated, reworded | the same, section 4.2, equation (3), p. 5, rendered 2026-11-12 | did not name the dropped expectation; now says (3) without the expectation, for expression trees with vector values |
| `theories/Tensor/VectorCompose.v` | overstated, reworded | the same | did not name the dropped expectation; now does, for the composite of two expressions |
| `theories/Tensor/ArrayGradient.v` | overstated, reworded | the same, section 4.1, p. 4, and equation (3), p. 5, rendered 2026-11-12 | proves no backward pass; defines the gradient in an array parameter. Now cites section 4.1 and the `∇θ` of (3), says there is no backward pass or expectation here |
| `theories/Tensor/AffineLayer.v` | overstated, reworded | the same, section 4.2, equation (3), p. 5, rendered 2026-11-12 | did not name the dropped expectation; now does, for a loss through one affine layer with the weights as parameter. Ledger notes 98, 99 and map (a)-(c2) reworded; (d) added |
