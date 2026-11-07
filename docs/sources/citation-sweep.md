# Citation sweep

The owner's decision of 2026-11-07 (`docs/process/selecting-sources.md`,
item 0): check that every formal statement matches the numbered result its
header, docstring or ledger row cites, or that the citation names each
difference. The check is the one in `docs/process/review-checklist.md`.
Each file gets one row, with one verdict:

- **matches**: stated as the source states it;
- **differs, says so**: the citation names each added hypothesis, weaker
  conclusion, special case or proof step;
- **overstated, reworded**: the citation claimed more than the file
  proves, and this sweep reworded the header, docstring, ledger row and
  map row to say what it proves;
- **wrong result or page**: the citation names the wrong result,
  edition or page, corrected here;
- **source unread**: the work could not be read; a backlog line asks for
  it.

A row names the source's version and the locator read, and the date.

## Order

1. The files behind present map rows that were split (a row marked
   "split" whose state is present).
2. The files whose ledger row mentions a hypothesis.
3. The rest, by map section.

A ledger row or header that says a work was "read through" a hint means
the work itself was not read: the second sweep batch found seven such rows
in section 23, and five of them cited statements stronger than the files'.
Treat them as high-risk.
The fourth batch found six more, in section 23's calculus of variations:
none overstated, but three cited the wrong page or result.

## Counts

| Verdict | Files |
| --- | --- |
| matches | 82 |
| differs, says so | 48 |
| overstated, reworded | 24 |
| wrong result or page | 14 |
| source unread | 1 |

## Timing

The first sweep batch (2026-11-07), section 23's seven remaining Teschl files behind split
rows, took from 09:24 to 09:30 by the session's clock, reading pp. 36–38 and 42–46 and
rendering four of them, then rewording five files, five ledger rows and two map rows. `make verify` then took seven minutes more. Files
citing one source the session already holds go at about one a minute; a new source adds the
time to get and read it.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Differential/DifferentiableDependence.v` | overstated, reworded | Teschl, author's preliminary version (preface April 2012), Theorem 2.10 and its proof, pp. 46–47, 2026-11-07 | cited Theorem 2.10 for `k = 1`; proves the differentiability step of its proof at one point, with the solutions, a global Lipschitz bound, `A` bounded and continuous, and `uniformly_linearized` assumed. The case that started the sweep |
| `theories/Differential/LinearizeAlong.v` | overstated, reworded | the same, p. 47, (2.52) | `differentiable_dependence_deriv`'s docstring cited Theorem 2.10 for `k = 1`; the header's (2.52) citation matched. `Differential/DependenceSine` (2026-11-07) meets every hypothesis for `x' = sin x` at `0` |
| `theories/Differential/DependenceRemainder.v` | differs, says so | the same, pp. 46–47 | cites the case `k = 1` of the proof, with the remainder bound after (2.52) as the hypothesis `linearizes_along` |
| `theories/Differential/PicardMap.v` | matches | Teschl, author's preliminary version (preface April 2012), section 2.2, (2.11) and (2.13), p. 36, 2026-11-07 | the map `K` of (2.13) on `C([a, b], Rⁿ)` with `t₀ = a`, for a field the header calls jointly continuous on `R × Rⁿ` |
| `theories/Differential/PicardBounds.v` | differs, says so | the same, (2.14)–(2.20), p. 37, rendered 2026-11-07 | the header names the factor `n`; `picard_bound`'s docstring citing (2.15) did not, and now does |
| `theories/Differential/PicardLindelof.v` | overstated, reworded | the same, Theorem 2.2 and its proof, p. 38, rendered 2026-11-07 | the header and ledger named the smaller `T₀` (`n L T₀ < 1`); `picard_lindelof`'s docstring said "Theorem 2.2, existence", and nothing named `f` continuous on all of `R × Rⁿ` (his `U` open) or the missing backward interval. All three now say so |
| `theories/Differential/PicardUnique.v` | overstated, reworded | the same, Theorem 2.2, p. 38, rendered 2026-11-07 | `picard_lindelof_unique` proves uniqueness only among solutions that stay in the ball, which the theorem does not assume; its docstring said "Theorem 2.2, uniqueness". Header, docstring, ledger and map row now name the ball, `T₀` and `U = Rⁿ⁺¹` |
| `theories/Differential/PicardDependence.v` | differs, says so | the same, Theorem 2.8 and (2.43), pp. 43–44, rendered 2026-11-07 | the header names `n L` and `f` Lipschitz on all of `[a, b] × Rⁿ`, Teschl's set `V` taken as `[a, b] × Rⁿ`; the docstring and ledger row now name `V` too |
| `theories/Differential/VariationalEquation.v` | overstated, reworded | the same, (2.49)–(2.50), p. 46, rendered 2026-11-07 | the solutions `Ψ v` are hypotheses, not constructed, and they are vectors where (2.50) solves for the matrix from `I`; nothing said so. Header, ledger and map row now do |
| `theories/Analysis/Gronwall.v` | differs, says so | the same, Lemma 2.7, p. 42, and (2.37)–(2.38) with `γ = 0`, p. 43, rendered 2026-11-07 | the header names the constant case and a continuous `φ`; the ledger row now names `φ` continuous on `R` too |
| `theories/Differential/MeanValueCurve.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), 2.2.3, p. 7, author's PDF, 2026-11-07 | said "the statement is Wang's"; Wang bounds the increment by `‖f' (c)‖ ‖x - y‖` at some `c`, `mvi_curve` by a bound `M` on every derivative. Header and ledger now say so |
| `theories/Differential/MeanValueIneq.v` | overstated, reworded | the same, and Lebl, *Basic Analysis II*, version 6.3, Proposition 8.4.2, p. 46, text, 2026-11-07 | the same weaker form, for `f` on all of `E`; Lebl's Proposition 8.4.2 is that form, matched one segment at a time. Header and ledger now say so |
| `theories/Differential/StrictDeriv.v` | matches | Wang, *Banach Calculus* (2012-04-26), 3.2, p. 10, author's PDF, 2026-11-07 | cites the contraction estimate of Wang's proof as such; the notion is Mathlib's. Until now read only through the hint |
| `theories/Differential/InverseFunction.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), 3.2, pp. 10–11, and Lebl, *Basic Analysis II*, version 6.3, Theorem 8.5.1, p. 51, both rendered 2026-11-07 | cited both "for the statement". The inverse here is unique in a closed ball, with no open `V`, `W` and no continuity or differentiability, where theirs is `Cᵖ` and `C¹`. The hypothesis, strict differentiability at `x₀`, is weaker. Header and ledger now say so |
| `theories/Differential/InverseFunctionDeriv.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), 3.2, p. 11, rendered 2026-11-07 | `(f⁻¹)' (b) = f' (f⁻¹ (b))⁻¹` at every `b`, with `f⁻¹` of class `Cᵖ`, in Wang; here at `b = f x₀` only. Header and ledger now say so; map row (b2) says "at the centre" |
| `theories/Differential/ImplicitLift.v` | matches | Wang, *Banach Calculus* (2012-04-26), 3.3, p. 11, rendered, and Lebl, *Basic Analysis II*, version 6.3, p. 55, text, 2026-11-07 | the lift of Wang's proof and Lebl's "complete the basis" remark after Proposition 8.5.5, cited as such; the ledger's locator now names the remark |
| `theories/Differential/ImplicitFunction.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), 3.3, p. 11, rendered, and Lebl, *Basic Analysis II*, version 6.3, Theorem 8.5.6, p. 55, text, 2026-11-07 | Wang's `g` is the unique continuous one and `Cᵖ`, Lebl's `C¹` on an open `W`; here `g` is unique pointwise in a closed ball and differentiable at `a` only, with no continuity. Header, ledger and map row (b3) now say so |
| `theories/Differential/InverseFunctionRn.v` | overstated, reworded | Lebl, *Basic Analysis II*, version 6.3, Theorem 8.5.1, p. 51, rendered 2026-11-07 | the header named Lebl's stronger hypothesis but not his stronger conclusion, open `V`, `W` and `g` `C¹` on `W`; here `g` has a derivative at `f x₀` only. Now named |
| `theories/Differential/ImplicitFunctionRn.v` | overstated, reworded | Lebl, *Basic Analysis II*, version 6.3, Theorem 8.5.6, p. 55, text, 2026-11-07 | Lebl's `g` is `C¹` on an open `W`; here it has a derivative at `a` only, the value his formula gives. Now named |
| `theories/Functional/NormBall.v` | matches | none | cites no numbered result, only a step of `docs/hints/23-calculus.md` |
| `theories/Functional/ProductBanach.v` | matches | none | the same |
| `theories/Differential/FDeriv.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), section 2.1, the definition, Exercise 6 and 2.1.1, p. 4, rendered 2026-11-07 | the statements as Wang's, but for total maps on normed spaces where Wang's `f` is on an open `U` of a Banach space; nothing said so. Header, ledger and map row (a1) now do |
| `theories/Differential/FDerivChain.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), section 2.1, p. 4, and 2.1.4, p. 5, rendered 2026-11-07 | continuity and the chain rule as Wang's, for total maps where his `f : U → V`, `g : V → G` are on open sets; header and ledger now say so. `fderiv_local` cites nothing |
| `theories/Differential/FDerivBilinear.v` | differs, says so | Wang, *Banach Calculus* (2012-04-26), 2.1.2, p. 5, rendered 2026-11-07 | the header named Wang's Banach spaces and open set; the ledger row now does too. `fderiv_bilinear` is Exercise 7's case `k = 2`, uncited |
| `theories/Differential/FDerivEuclid.v` | matches | the same, section 2.1, p. 4 | cites only the definition `fderiv_iff_deriv` agrees with; the theorem is original |
| `theories/Algebra/ProductModule.v` | matches | none | cites no work |
| `theories/Functional/ProductNorm.v` | matches | none | cites Mathlib's `Prod.norm_def` for the choice of the max norm, no numbered result |
| `theories/Differential/Gateaux.v` | matches | Liberzon, *Calculus of Variations and Optimal Control Theory*, author's preliminary copy (dated August 9, 2011), 1.3.2, (1.33)–(1.37), pp. 16–17, 2026-11-07 | the first variation (1.34) as a derivative along lines, zero at a minimum along a line (1.37); fixed `A = V` in `fderiv_local_min`. Until now read only through the hint |
| `theories/Differential/FundamentalLemma.v` | matches | the same, Lemma 2.1, p. 30, Lemma 2.2, p. 33 | both lemmas, over variations differentiable on `R`, fewer than Liberzon's, so a weaker hypothesis; the header now says so. Until now read only through the hint |
| `theories/Differential/Lagrangian.v` | matches | none | cites no work |
| `theories/Differential/EulerLagrange.v` | differs, says so | the same, 2.3.1, (2.14), p. 29, and 2.3.3, (2.23), p. 33 | the header named `y` `C¹` on `R` and `L` differentiable in its last two slots; it now names Liberzon's `L ∈ C¹`. Until now read only through the hint |
| `theories/Differential/C1Interval.v` | wrong result or page | the same, 1.3.1, (1.31), p. 15 | cited p. 14 for the 1-norm, which is (1.31) on p. 15; the space is `C¹ ([a, b], Rⁿ)` and the file takes `n = 1`, unnamed. Header, ledger and hint corrected |
| `theories/Differential/C1Complete.v` | wrong result or page | the same, 1.3.1, pp. 14–15 | the same page; Liberzon does not state completeness, which the header now says |
| `theories/Differential/ActionDerivative.v` | wrong result or page | the same, (1.38), p. 17, and Exercise 2.3, p. 29 | `action_fderiv` is the first part of Exercise 2.3, (2.14) in the sense of (1.38) for the 1-norm, which nothing named; p. 14 was p. 15. Header, ledger and map row (a3c) now name the exercise |
| `theories/Differential/Gradient.v` | matches | none | cites only a step of `docs/hints/23-calculus.md` |
| `theories/Differential/SecondVariation.v` | wrong result or page | the same, 2.6, pp. 46–48, (2.57)–(2.61), pp. 47–48 rendered | `second_variation_nonneg` cited (2.61), the `P`, `Q` form after integrating by parts; it proves `δ²J ≥ 0` of p. 47 in (2.57)'s form, twice Liberzon's `δ²J`. Header, ledger and map row (b2) now say so |
| `theories/Differential/Plateau.v` | matches | the same, Figure 2.12, p. 49 | cites a figure, and says the formula is its own |
| `theories/Differential/Legendre.v` | differs, says so | the same, 2.6.1, (2.62), p. 49 | (2.62) with `y` only `C¹` and the cross term bounded directly, both named; Liberzon assumes `L ∈ C³` |
| `theories/Differential/MultiplierPlane.v` | differs, says so | the same, 1.2.2, (1.25), pp. 9–11 | the rule in two variables with one constraint, under weaker hypotheses, named |
| `theories/Differential/LagrangeMultiplier.v` | overstated, reworded | the same, 2.5.1, (2.50), pp. 42–44 | said `y` is an extremal of `J + λ C` (2.50), Liberzon's Euler–Lagrange equation for `L + λ M`; it proves the first variation of `J + λ C` zero, assuming some `η₀` with `δC (η₀) ≠ 0` for his `y` not an extremal of `C`, for a minimum. Header, ledger and map row (b3) now say so |
| `theories/Differential/WeakLimit.v` | matches | T. Schmidt, *Calculus of Variations*, lecture notes, Hamburg, version of 2020-03-09, section 2.3, p. 30, author's PDF, rendered 2026-11-07 | cites the page for weak convergence in a reflexive space, and names its own inner product space and functionals `⟨z, -⟩`; no numbered result |
| `theories/Differential/WeakCompact.v` | differs, says so | the same, "sequential weak compactness", p. 30, rendered | the header named the Hilbert space and the dense sequence; it now adds that the dense sequence is a hypothesis Schmidt's weak version lacks, as his footnote 11 says. The ledger note now does too |
| `theories/Differential/DirectMethod.v` | overstated, reworded | the same, 2.1, (II), pp. 15–16, p. 15 rendered, the coercivity remark, p. 29; Garguichevich, Gariboldi, Marangunic and Pallara, MAT Serie A 13 (2006), section 1, Definitions 1.3, 1.5 and Theorem 1.6, p. 6, text, 2026-11-07 | Schmidt's `F` takes values in the extended reals, Garguichevich's in `]-∞, +∞]`; `J` here is real-valued, unnamed. Header, ledger and map row (e2) now say so, and name Schmidt's p. 29 remark for bounded sublevel sets |
| `theories/Differential/ConvexWeakLSC.v` | overstated, reworded | Garguichevich et al. (2006), Theorem 1.7 (i), p. 7, rendered 2026-11-07 | one direction, in a Hilbert space, with continuity for lower semicontinuity, all named; `F : X → ]-∞, +∞]` there, `J` real-valued here, unnamed. Header, ledger and map row (e2) now say so |
| `theories/Analysis/OpenSubsets.v` | overstated, reworded | Lebl, *Basic Analysis II*, version 6.3, Theorem 8.3.7, p. 38, rendered, and Proposition 8.4.6, p. 48, text, 2026-11-07 | `rpartial_compose_on` cited 8.3.7 "read through partials": Lebl asks only that `f` and `g` be differentiable at `p` and `f(p)` and concludes `g ∘ f` differentiable; here both have continuous partials on open sets and the conclusion is the partials. Header, ledger note 112 and map row (a) now say so. 8.4.6's one direction was named |
| `theories/Differential/CkOn.v` | differs, says so | the same, Definition 8.6.1, p. 60, text | names maps total on `Rⁿ`, the truncated existential and the empty predicate at `K = 0` |
| `theories/Analysis/ContinuityVec.v` | matches | none | cites no work |
| `theories/Hierarchy/ListSnoc.v` | matches | none | cites no work |
| `theories/Differential/CkOnCompose.v` | differs, says so | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Theorem B.2, p. 148, and `Cʳ` on p. 147, author's PDF, rendered 2026-11-07 | B.2's `Cʳ` part, `r ≥ 1`; ledger note 114 named the total maps and `MapsInto`, and the header now does too, with B.2's formula used in partials form |
| `theories/Differential/SmoothOn.v` | differs, says so | the same | Sjamaar's smooth is `Cʳ` for every `r ≥ 1` (p. 147), as `issmoothon_iff_isckon` has it; B.2 at `r = ∞`. The header now also names the total maps, as note 114 did |
| `theories/Differential/C1Diffeo.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Theorem B.9, p. 151, author's PDF, rendered 2026-11-07; Lebl, *Basic Analysis II*, version 6.3, Theorem 10.7.2, p. 134, text | `IsC1DiffeoOn` is B.9's hypothesis, with `g`, `h` total and read on `U`, `V`, as the header says; Lebl's is named as for the Riemann integral. Note 116 read B.9 only through the hint until now and now quotes it |
| `theories/Differential/DiffeoMeasurable.v` | matches | Lebl, the same, p. 134 | cites 10.7.2 only as the theorem the file serves |
| `theories/Differential/DiffeoCube.v` | overstated, reworded | Lebl, the same, proof of 10.7.2, pp. 135–136, rendered 2026-11-07 | called its bound Lebl's cube estimate; Lebl bounds `‖g'(x)⁻¹ g'(y) - I‖ < ε` and gets `(1 + 4√n ε)ⁿ` on a rectangle, `cube_image_le` bounds the entries of `B · Dg y - I` by `η` and gets `(1 + η n)ⁿ` on a cube about the point. Header, docstring, ledger notes 116 and 118 and map row (b1) now say so |
| `theories/Differential/DiffeoGrid.v` | differs, says so | the same | follows the proof, and names the grid levels for Lebl's cover and Lebesgue measure for the Riemann integral |
| `theories/Differential/DiffeoGood.v` | differs, says so | the same | names continuity at each point for Lebl's uniform continuity on a compact set |
| `theories/Differential/DiffeoCells.v` | wrong result or page | the same, and p. 137, rendered 2026-11-07 | cited pp. 135–136 for the proof's summing of the bounds on small rectangles, which is on p. 137; batch 7 marked it matches before p. 137 was read. Header, map row (b2b) and hint now cite pp. 135–137 |
| `theories/Differential/DiffeoOpen.v` | wrong result or page | the same, and p. 137, rendered 2026-11-07 | an inequality for open `W ⊆ U` and Lebesgue measure; Lebl's inequality, for a compact rectangle, is on p. 137, outside the cited pp. 135–136, and two docstrings called the bound Lebl's. Header, docstrings and map row (b2b) corrected; batch 7 had marked it differs, says so |
| `theories/Measure/HalfOpenBox.v` | matches | none | cites no work |
| `theories/Analysis/ContinuityDet.v` | matches | none | cites no work |
| `theories/Differential/DiffeoLsc.v` | wrong result or page | Lebl, the same, proof of 10.7.2, pp. 135–137, rendered 2026-11-07 | said Lebl's proof is for a continuous function; Lebl's `f` is Riemann integrable, reduced to `f ≥ 0` on pp. 136–137 and bounded by an upper sum on p. 137, outside the cited pp. 135–136. Header and map row (b2c) corrected |
| `theories/Differential/DetMeasurable.v` | matches | none | cites no work |
| `theories/Measure/DyadicSteps.v` | matches | none | cites no work |
| `theories/Differential/DiffeoOpenEq.v` | matches | Sjamaar, the same, B.9, p. 151; Lebl, the same, 10.7.2, p. 134, and its last step, p. 137 | cites both as the theorem it follows, states its own case, open `W`, and names that the inverse is Sjamaar's hypothesis and Lebl's conclusion |
| `theories/Differential/DiffeoMeasurableEq.v` | differs, says so | Sjamaar, the same, B.9, p. 151 | measurable `E ⊆ U` for B.9's integrable functions, named |
| `theories/Differential/DiffeoIntegral.v` | differs, says so | the same | quotes B.9 and names `f` read on `V` through `1_V` and the integrability shown equivalent; `integral_diffeo` asks no integrability, by the library's `integral` |
| `theories/Measure/VecOpenSigma.v` | overstated, reworded | Tao, *An Introduction to Measure Theory* (2011), Exercise 1.7.19 (iv), p. 195 of the author's preliminary version (<https://terrytao.files.wordpress.com/2012/12/gsm-126-tao5-measure-book.pdf>, PDF page = printed page + 16), rendered 2026-11-07 | cited the exercise for the statement, unnamed that Tao's is two Borel factors `Rᵈ`, `Rᵈ'` and this `n` factors `R` through cylinders, with no page. Header and ledger row now say so. `VecGrid` and `VecBoxUnique` cite the same exercise and are unswept |
| `theories/Differential/Forms.v` | overstated, reworded | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Definition 7.16, p. 99, and Proposition 2.1, p. 19, rendered 2026-11-07 (<https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf>, PDF page = printed page + 6) | quoted 7.16 without its "depends smoothly on `x`", which `IsFormOn` does not ask; header and ledger row now name it, and that 2.1 is for chapter 2's product `Σ f_I dx_I`, here the pointwise wedge |
| `theories/Tensor/Wedge.v` | matches | the same, Exercise 7.7, p. 100, and the product of covectors as a determinant, p. 96, rendered 2026-11-07 | cites 7.7 for `Alt` and (iv), with which the normalisation `1 / (k! l!)` agrees; claims no result of Sjamaar's. The hint had called the normalisation Spivak's, unread; it now cites 7.7 (iv) |
| `theories/Tensor/BlockSign.v` | matches | none | cites no work |
| `theories/Tensor/WedgeComm.v` | matches | the same, Proposition 2.1, p. 19 | `b ∧ a = (-1)^(k l) a ∧ b`, for any `a`, `b`, with `v` read through `transport Fin (nat_add_comm k l)` |
| `theories/Tensor/PermExtend.v` | matches | none | cites no work |
| `theories/Tensor/WedgeAssoc.v` | source unread | none | attributes the absorption argument to Spivak, *Calculus on Manifolds*, chapter 4, not read and says so; a backlog line of 2026-11-07 asks for it |
| `theories/Differential/ExtDeriv.v` | overstated, reworded | the same, section 2.2, p. 20, Propositions 2.5 and 2.6, pp. 21–22, rendered 2026-11-07 | cited 2.5(i), linearity, which the file does not prove (`rpartial_ext_deriv` carries partials to partials; additivity is `FormSums`' `ext_deriv_plus`). Header, ledger row and map row (b) now cite only 2.6, which Sjamaar proves for `C²`, as `ext_deriv_ext_deriv` asks |
| `theories/Differential/FormPartials.v` | matches | none | cites no work |
| `theories/Tensor/WedgeLinear.v` | matches | none | cites no work |
| `theories/Differential/Pullback.v` | differs, says so | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), section 3.2, p. 39, and Proposition 3.10, p. 40, rendered 2026-11-07 | the pullback along any matrix field `J`, Sjamaar's along a smooth `φ` by substitution; named, with naturality for the product of the matrices, "as the chain rule gives for Jacobians", and `φ*(dyᵢ) = dφᵢ` when `J`'s rows are `φ`'s partials |
| `theories/Differential/PullbackExtDeriv.v` | differs, says so | the same, Theorem 3.11, p. 41, rendered 2026-11-07 | Sjamaar's `φ` smooth; here `φ` of class `C²` and `w` of class `C¹`, named, and that the proof is not Sjamaar's |
| `theories/Differential/FormSums.v` | matches | none | cites no work |
| `theories/Tensor/WedgeOneLast.v` | matches | none | cites no work |
| `theories/Tensor/WedgeOne.v` | overstated, reworded | the same, proof of Theorem 5.11, p. 70, rendered 2026-11-07 | the ledger row cited the proof "for the statement", the wedge expansion `(a ∧ b)(v) = Σᵢ (-1)ⁱ a(vᵢ) b(v without i)`, which Sjamaar does not state; his step `d (gᵢ dt₁ ⋯ d̂tᵢ ⋯ dt_k) = (-1)^(i+1) ∂gᵢ/∂tᵢ dt₁ ⋯ dt_k` follows from it on the standard basis. Header and ledger row now say so |
| `theories/Differential/ExtDerivExpand.v` | differs, says so | the same | `ext_deriv_basis` gives Sjamaar's step for every `w`, places counted from `0`, named |
| `theories/Differential/VecInsert.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), section 5.2, p. 66, rendered 2026-11-07 | cites the faces `c_{i,ρ}`, "insert `ρ` in the `i`-th slot", for the shape; claims no result |
| `theories/Differential/StokesBox.v` | differs, says so | the same, Theorem 5.11 and its proof, pp. 70–71, and Exercise 5.6 (ii) and (iii), p. 72, rendered 2026-11-07 | 5.11 for the identity cube and `w` with continuous partials on all of `R^(k+1)`, places from `0`, named; Green's and Gauss's formulas on the unit square and cube, for any 2-chain and `n`-chain in Sjamaar, named |
| `theories/Topology/SupContinuous.v` | matches | none | cites no work |
| `theories/Differential/StokesCube.v` | differs, says so | the same, section 5.1, pp. 63 and 65, section 5.2, p. 66, Theorem 5.11, pp. 70–71 | `C²` cube on all of `R^(k+1)` and `C¹` form on all of `Rⁿ`, named; the header now also names Sjamaar's smooth cube on `[0,1]^(k+1)` and form on an open `U` |
| `theories/Differential/StokesChain.v` | wrong result or page | the same, pp. 65–67 and 70–71 | cited section 5.2, pp. 66–67, for chains, which Sjamaar defines in section 5.1, p. 65; and glossed his `∂c = Σᵢ Σ_ρ (-1)^(i+ρ) c_{i,ρ}` "with places counted from 0", which read so gives the opposite sign; his places count from `1`. Header, ledger row and hint corrected, and the header names chains as lists, not formal combinations |
| `theories/Differential/PullbackPartials.v` | matches | the same, Theorem 5.11, p. 70 | cites 5.11 for the use, names that Sjamaar assumes the cube and form smooth; claims no result of his |
| `theories/Differential/StokesBoxOn.v` | differs, says so | the same | 5.11 for the identity cube and `w` of class `C¹` on an open set containing it, named |
| `theories/Differential/StokesCubeOn.v` | differs, says so | the same | `C²` cubes on an open `W` containing `[0,1]^(k+1)` and mapping it into `U`, `w` of class `C¹` on `U`, named |
| `theories/Analysis/IntegralRel.v` | matches | none | cites no work |
| `theories/Analysis/JointContinuityVec.v` | matches | none | cites no work |
| `theories/Analysis/RadialIntegral.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), the cylinder operator `κ` and Lemma 10.7, p. 128, rendered 2026-11-07 | cites `κ` for the use; claims no result of Sjamaar's |
| `theories/Differential/VecPrepend.v` | matches | none | cites no work |
| `theories/Differential/HomotopyOp.v` | matches | the same, p. 128, Theorem 10.17, p. 131, and Exercise 10.3, p. 136, rendered 2026-11-07 | `K` is `κ φ*` for the contraction `φ (x, t) = x₀ + t (x - x₀)`, with Sjamaar's `dt` in front: `(φ* w)(∂ₜ, v) = tᵏ w (φ (x, t)) (x - x₀, v)`; the radial form is said to be worked out here |
| `theories/Differential/PrependAlternating.v` | matches | none | cites no work |
| `theories/Differential/HomotopyOpForm.v` | matches | none | cites no work |
| `theories/Differential/Poincare.v` | overstated, reworded | the same, Lemma 10.7, p. 128, and its proof, p. 129, Theorem 10.8, p. 129, Theorem 10.17, p. 131, and its proof, pp. 131–132, and Exercise 10.3, p. 136, rendered 2026-11-07 | called `poincare_lemma` "a closed form is exact", but its `η = K w` is stated only to have partials, not to be a form or of class `C¹`, so it is not `IsExactOn` (`DeRhamStar`'s `star_exact` is); Sjamaar's primitive is a smooth form. Header, docstring, ledger row and map row (b) now say so, and name `C¹` for Sjamaar's smooth `w` |
| `theories/Differential/Chart.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 1.1, p. 1, rendered 2026-11-07 | charts as Michor's homeomorphisms onto open sets of `Rⁿ`, as unbundled data; claims no result |
| `theories/Differential/Atlas.v` | differs, says so | the same, 1.1–1.4, pp. 1–4, pp. 1, 3 and 4 rendered 2026-11-07 | Michor's manifolds separable and metrizable; here Hausdorff with a countable base, named, with the metrization step |
| `theories/Differential/SmoothLocal.v` | matches | the same, 1.3, p. 3 | cites 1.3 for the use; claims no result of Michor's |
| `theories/Differential/SmoothMap.v` | differs, says so | the same, 1.3, p. 3, rendered 2026-11-07 | continuity and every pair of charts read on its open domain, for Michor's chart at each `x` with `f(U) ⊆ V`, named as the equivalent form |
| `theories/Analysis/RealPoly.v` | matches | none | cites no work |
| `theories/Analysis/SmoothStep.v` | matches | the same, proof of 1.5, p. 4, rendered 2026-11-07 | Michor's `h`, smooth on `R` |
| `theories/Differential/SmoothOne.v` | matches | the same | `h` smooth as a map on `R¹` |
| `theories/Differential/SmoothBump.v` | matches | the same | `h(r² - \|x - c\|²)` on `Rⁿ`, Michor's `f_{α,x}` before the chart |
| `theories/Differential/ClosedBall.v` | matches | the same | claims no result; the header had called Michor's `εDⁿ` "this ball read through a chart", where it is this ball in `Rⁿ` with `c = 0` and `r = ε`, now said |
| `theories/Differential/ChartBump.v` | differs, says so | the same | any closed ball inside the chart's `Vcᵢ`, for Michor's `εDⁿ` about the chart's centre inside `u(U ∩ U_α)`; `chart_bump_zero`'s docstring now says `Ucᵢ` stands for `U ∩ U_α` |
| `theories/Topology/Lindelof.v` | differs, says so | the same | any space with a countable base, where Michor's base is the metric balls about a countable dense set, named |
| `theories/Differential/BumpCover.v` | differs, says so | the same, proof of 1.5, pp. 4–5, rendered 2026-11-07 | covers by the bumps' positive sets, where Michor covers by the interiors of their supports; header and ledger row now name it, and give pp. 4–5 for p. 4 |
| `theories/Differential/SmoothInv.v` | matches | the same, proof of 1.5, p. 5 | the ingredients of Michor's `gₙ` and `gₙ / g`; claims no result |
| `theories/Differential/LocalSum.v` | matches | the same | Michor's "locally only a finite sum"; `IsLocallyFinite`, terms `0` on a neighbourhood past a bound, is his locally finite supports for a sequence |
| `theories/Differential/BumpSum.v` | differs, says so | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), proof of 1.5, p. 5, rendered 2026-11-07 | Michor's `gₙ` counted from `0`, with `1/(k+1)` for his `1/n`, named; local finiteness on `{fₖ > 1/(N+1)}` where Michor uses `V = {fₙ > fₙ(x)/2}`, now named |
| `theories/Differential/Partition.v` | differs, says so | the same, Theorem 1.5 and its proof, pp. 4–5 | indexed by `nat`, for a Hausdorff `M` with a countable base, named |
| `theories/Differential/LabelSum.v` | matches | the same, p. 5 | cites the re-indexing for the use; claims no result |
| `theories/Differential/PartitionCover.v` | differs, says so | the same | Theorem 1.5 indexed by the cover, for a Hausdorff `M` with a countable base where Michor's is separable and metrizable; named in the docstring, and now in the ledger row |
| `theories/Differential/Tangent.v` | matches | the same, 1.7–1.8, p. 6, rendered 2026-11-07 | Michor's own "so `TₓM` consists of all linear mappings `Xₓ : C^∞(M) → R`" with Leibniz's rule at `x` |
| `theories/Differential/ChartDerivation.v` | matches | the same, 1.8, p. 7, rendered 2026-11-07 | `∂/∂uⁱ\|ₓ(f) = ∂(f ∘ u⁻¹)/∂xⁱ (u(x))` |
| `theories/Differential/TangentLocal.v` | matches | the same, 1.8, p. 6 | Michor's factoring through germs, by one chart bump where he cites 1.5, named |
| `theories/Analysis/RadialContinuity.v` | matches | the same, 1.7, p. 6 | cites Michor's `hᵢ` for the use; claims no result |
| `theories/Differential/Hadamard.v` | differs, says so | the same | Michor's `f(x) = f(a) + Σ hᵢ(x)(xⁱ - aⁱ)` on `Rⁿ`, here on an open set star-shaped about `c`, named |
| `theories/Differential/ChartExtend.v` | matches | the same, 1.7–1.8, p. 6 | claims no result |
| `theories/Differential/TangentChart.v` | differs, says so | the same | Michor's expansion of 1.7 read in a chart, as `β(p) X f = Σⱼ ∂ⱼ(f ∘ ψᵢ)(c) X(Yⱼ)` with cut-off coordinates, the bump `β²` named as taking the place of one equal to `1` near `p` |
| `theories/Differential/TangentBasis.v` | differs, says so | the same, 1.7, p. 6, and 1.8, pp. 6–7, rendered 2026-11-07 | `TₓM ≃ Rⁿ` with the chart derivations primitive where Michor goes through `Tₓu`, named; `X = Σⱼ X(uʲ) ∂/∂uʲ\|ₚ` with `X`'s coordinates as coefficients, named |
| `theories/Differential/Cotangent.v` | wrong result or page | the same, 3.3, p. 22, and 9.1, p. 115, rendered 2026-11-07 | cited only 3.3, for the differential, and called `df = Σⱼ ∂ⱼf duʲ` Michor's; his cotangent bundle, the dual, and its frame `(duʲ)` are in 9.1, p. 115, and he does not write the expansion. Header, docstring, ledger row and map row (d4) now cite 9.1 and say so |
| `theories/Differential/VectorField.v` | differs, says so | the same, 3.1, p. 21, and 3.3, p. 22, rendered 2026-11-07 | 3.3 with a section's smoothness taken as smoothness on every function, named; `vector_field_chart`, the lemma of 3.1, has `X(x)`'s chart coordinates for Michor's `X(x)(uʲ)`, now named |
| `theories/Differential/TangentMap.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 1.11, p. 8, rendered 2026-11-07 | `tangent_map` is Michor's `(T_x f X)(h) = X(h ∘ f)`; linearity is his, functoriality claims no source |
| `theories/Differential/ManifoldForm.v` | differs, says so | the same, 9.4, p. 117, rendered 2026-11-07; Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Definition 7.16, p. 99, rendered 2026-11-07 | fields of alternating multilinear maps without the smooth dependence on the point both authors ask, which the header defers to a later file; the ledger row now names `SmoothForm`'s `IsSmoothForm`. The wedge's `1 / (k! l!)` is Michor's |
| `theories/Differential/ManifoldFormPullback.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 9.5, p. 117 | Michor's 9.5 (1), with `f*(φ ∧ ψ) = f*φ ∧ f*ψ`, `(g ∘ f)* = f* ∘ g*` and `Id* = Id`; that `f*φ` is smooth is `SmoothForm`'s |
| `theories/Differential/ChartJacobian.v` | matches | the same, 1.11, p. 8 | the quoted "the matrix of `T_x f` ... is just the Jacobi matrix" is Michor's |
| `theories/Differential/FormChart.v` | wrong result or page | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, p. 99 and Definition 7.1, p. 92, rendered 2026-11-07; Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 1.11, p. 8, and 9.1, p. 115 | `chart_form_differential`'s docstring called `df = Σⱼ ∂ⱼf duʲ` Michor's, which he does not write (as `Cotangent` found); docstring and ledger row now say so. The transformation law is Sjamaar's (7.1) with `i` and `j` swapped, for charts of an abstract atlas where his manifolds lie in `Rᴺ` |
| `theories/Differential/SmoothSum.v` | matches | none | cites no work |
| `theories/Differential/SmoothForm.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, p. 99; Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 9.4–9.5, p. 117 | `IsSmoothForm` is Sjamaar's requirement that the `f_I` be smooth, read through charts (`issmoothform_iff_basis`); `issmoothform_pullback` is Michor's `f*φ ∈ Ωᵏ(N)` |
| `theories/Differential/ChartExtDeriv.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, section 7.1, p. 92; Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 9.8, pp. 120–121, rendered 2026-11-07 | Sjamaar's `(dα)ᵢ = dαᵢ` and his check of (7.1) for `dα`, by Theorem 3.11 as he does; Michor's 9.8 (3) in a chart |
| `theories/Differential/ManifoldExtDeriv.v` | matches | the same, and Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 9.9 (3), (4), p. 121, rendered 2026-11-07 | `d` defined through charts, Sjamaar's way, which Michor's 9.8 (3) shows agrees with his (2); `d ∘ d = 0` and `f* ∘ d = d ∘ f*` as 9.9 (3), (4) |
| `theories/Differential/TransitionJacobian.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.6, p. 127, rendered 2026-11-07 | `transition_jacobian i j` is Michor's `d(u_β ∘ u_α⁻¹)` for `α = i`, `β = j`; the cocycle laws claim no source |
| `theories/Differential/Orientation.v` | matches | the same, 10.6–10.7, p. 127; Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, section 8.2, pp. 105–106, rendered 2026-11-07 | `IsOrientedAtlas` is Michor's condition; `IsOrientation`, a sign on each chart changing by the sign of the determinant, is his normed section of `Or(M)`, as the header says; Sjamaar's continuous orientation of the tangent spaces is not the definition used |
| `theories/Differential/ReflectCoord.v` | matches | none | cites 10.7 only through `OrientationAtlas`; claims no result |
| `theories/Differential/ReflectedChart.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.7, p. 127 | Michor calls the equivalence "obvious", as the header says; the construction is the file's |
| `theories/Differential/OrientationAtlas.v` | matches | the same | the quoted condition `det d(u_α ∘ u_β⁻¹)(u_β(x)) > 0` and "for the smooth structure of `M`" are Michor's; the converse direction is `Orientation`'s `isorientation_one_iff` |
| `theories/Differential/TransitionDiffeo.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.3, p. 125, rendered 2026-11-07 | the quoted "the diffeomorphisms `u_α ∘ v_β⁻¹ : v_β(U_α ∩ V_β) → u_α(U_α ∩ V_β)`" is Michor's; the file proves them C¹ diffeomorphisms, the hypothesis of the change of variables |
| `theories/Differential/ChartIntegral.v` | matches | the same, and 10.7, p. 128, rendered 2026-11-07 | the integral through one chart is Michor's oriented `∫ ω^α dy¹ ∧ … ∧ dyᵐ`; `chart_integral_transition` is his step through `\|det d(u_α ∘ v_β⁻¹)\|` for a top form on an oriented atlas, as the header says |
| `theories/Differential/CompactIntegrable.v` | matches | the same, 10.3, p. 125 | the integrability Michor uses without comment, as the header says |
| `theories/Differential/ChartSum.v` | matches | the same | Michor's exchange of `∫` and `Σ_β` |
| `theories/Differential/PartitionIntegral.v` | differs, says so | the same, and 10.7, p. 128 | the lemma's double sum for one atlas, named; finite lists of bumps summing to `1` where `w` is not `0`, for Michor's partition of unity `f_α` indexed by the atlas, now named in the header and ledger row |
| `theories/Differential/PartitionExists.v` | wrong result or page | the same, Theorem 1.5, p. 4, and its proof, p. 5, rendered 2026-11-07 (batch 13) | cited "Theorem 1.5 (p. 5)"; the theorem is on p. 4, and the file uses the sequence `gₙ` of its proof, on p. 5. Header and ledger row now say so |
| `theories/Differential/ManifoldIntegral.v` | differs, says so | the same, 10.3, p. 125, and 10.7, p. 128 | Michor's `∫_M ω` on an oriented atlas, for a compactly supported smooth top form, through every finite partition of `PartitionIntegral`, named |
| `theories/Differential/CrossChart.v` | matches | the same, 10.3, p. 125 | one step of the lemma's proof, for a diffeomorphism, which for the identity is Michor's step between two atlases, as the header says |
| `theories/Differential/DiffeoManifoldIntegral.v` | differs, says so | the same | the lemma of 10.3, for a density and two atlases, here for top forms on oriented atlases and an orientation-preserving diffeomorphism, the generalisation named |
| `theories/Differential/HalfSpace.v` | differs, says so | the same, 10.8, p. 128, rendered 2026-11-07 | Michor's half-space `x₁ ≤ 0`, indexed from `0`; smoothness by an extension near each point, for his one extension on a neighbourhood of the domain, named |
| `theories/Differential/HalfJacobian.v` | matches | the same, 10.10, p. 129, rendered 2026-11-07 | makes Michor's `du_αβ(x)` at a boundary point precise; claims no result |
| `theories/Differential/HalfAtlas.v` | differs, says so | the same, 10.8, p. 128 | one atlas, for Michor's equivalence class, on any `M`, for his second countable metrizable one; the header and ledger row now name both, as `Atlas` does |
| `theories/Differential/HalfBoundary.v` | matches | the same | Michor's `u_αβ` preserving the boundary, and the boundary through one, equivalently any, chart; the proof by a local maximum where he cites the inverse function theorem, named |
| `theories/Differential/BoundaryChart.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.8, p. 128, rendered 2026-11-07 | the chart of the boundary behind Michor's "obviously `∂M` is itself a smooth manifold of dimension `m − 1`"; the construction is the file's, as the header says |
| `theories/Differential/BoundaryAtlas.v` | differs, says so | the same | Michor's "obviously" sentence, for one atlas, Hausdorff with a countable base, for his equivalence class on a second countable metrizable space; the header and ledger row now name it, as `HalfAtlas` does |
| `theories/Differential/DetFirstRow.v` | matches | the same, Lemma 10.10, p. 129, rendered 2026-11-07 | the header cites no work; `det_first_row`'s quoted `det du = λ det(du \| 0 × R^{m-1})` is Michor's |
| `theories/Differential/HalfJacobianTop.v` | differs, says so | the same | the top row `(λ, 0, …, 0)` of the proof of Lemma 10.10; `λ ≥ 0` off `- e₀` and `λ > 0` from `det J > 0`, where Michor reads `λ > 0` off `- e₁`; the header and ledger row now say so |
| `theories/Differential/HalfOrientation.v` | matches | the same, and 10.7, p. 127 | `IsOrientedHalfAtlas` is the oriented atlas the proof of Lemma 10.10 starts from, 10.7's condition at boundary points too; `half_transition_factors_pos` is the proof's `λ > 0` and `det(du \| 0 × R^{m-1}) > 0`; the empty dimension `1` case is named |
| `theories/Differential/BoundaryOrientation.v` | differs, says so | the same, Lemma 10.10, p. 129 | `isorientedatlas_boundary` is the proof's conclusion, that the restricted atlas is oriented; the lemma's "canonical", independence of the oriented atlas, is not proved, now named in the docstring, header and ledger row |
| `theories/Differential/StokesBoxGeneral.v` | differs, says so | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Theorem 5.11, p. 70, rendered 2026-11-07 | the step of 5.11's proof for one cube, here the identity on any box with continuous partials and no chains; the header said "for the unit cube" and now names each difference, as does the ledger row |
| `theories/Differential/CompactSupportForm.v` | matches | the same, Theorem 9.9, step 1, p. 119, rendered 2026-11-07 | the quoted box "(9.2)" and the coefficients and partials vanishing along its walls are Sjamaar's |
| `theories/Differential/StokesHalf.v` | wrong result or page | the same, and Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.11, pp. 129–130, rendered 2026-11-07 | cited Michor 10.11 "(p. 129)"; the computation in one chart that the file follows, `∫_U d(fω) = ∫ ω₁(0, x², …, xᵐ)`, is on p. 130. The header and ledger row now say so, and name the `C¹` form on all of `R^(n+1)` for Sjamaar's smooth form on the half-space |
| `theories/Differential/SmoothPlateau.v` | matches | none | cites no work |
| `theories/Differential/HalfExtDeriv.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Theorem 9.9, step 1, p. 119 | Sjamaar's "smooth functions `gᵢ` defined on `Hⁿ`"; the file says what that means on an open subset, `C¹`, as the header says |
| `theories/Differential/FormCutoff.v` | matches | none | cites no work |
| `theories/Differential/StokesHalfChart.v` | differs, says so | the same, step 2, p. 120, rendered 2026-11-07 | the third equality, for a form supported where one extension serves, named; the quotation "which uses step 1" was not Sjamaar's words, now "the third equality uses step 1" |
| `theories/Differential/HalfHull.v` | differs, says so | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.8, p. 128 | smoothness by an extension near each point, for Michor's one extension on a neighbourhood of the domain; the header said "as in Michor" and now names it, as does the ledger row |
| `theories/Differential/HalfForm.v` | wrong result or page | the same; Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Theorem 9.9, p. 119 | the header's citations match; the docstring called `ω_α = (u_β ∘ u_α⁻¹)^* ω_β` Michor's, which is not in 10.3–10.8 (pp. 125–128), and a search of the text of pp. 110–128 did not find it; the attribution is dropped |
| `theories/Differential/HalfBump.v` | differs, says so | the same, proof of 1.5, p. 4, rendered 2026-11-07, and 10.8, p. 128 | Michor's bump `f_{α,x}` of p. 4, here a plateau, as the header says, in a chart with boundary |
| `theories/Differential/HalfPartition.v` | wrong result or page | the same, proof of 1.5, p. 5, rendered 2026-11-07; Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, pp. 118 and 120, rendered 2026-11-07 | cited "proof of 1.5 (p. 4)" for "the same sum": Michor's `gₙ = h(fₙ) h(1/n - f₁) ⋯` are on p. 5 and are divided by their sum, unlike the sweep; and said a finite family on a compact set is "what Sjamaar uses", where his partition is locally finite and subordinate to the atlas (p. 118). Header and ledger row now say so |
