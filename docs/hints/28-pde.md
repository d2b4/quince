# Hints: 28. Partial differential equations and geometric analysis

Hints for the absent original nodes of section 28 of the concept map,
[28-pde.md](../concept-map/28-pde.md); [README.md](README.md) says what a
hint holds. **Nothing below was typechecked.** No built tree was available
when these hints were written (2026-11-16), so every lemma is a
mathematical statement with a proposed name, not a Rocq statement; the
first batch on a node turns its lemmas into Rocq and fixes whatever does
not typecheck. The Quince declarations named were read at `e7e53031` and
found again by `git grep` at `1fdfd005`. Declarations marked "proposed" do
not exist yet.

**The books the rows name were not available.** Evans, *Partial
Differential Equations*, and Stein and Shakarchi, *Fourier Analysis*, are
closed books. Every statement below is located in an open work that
stands in for them, and what a hint says of the two books is marked "from
memory". Works read, each cited by printed page:

- **Hunter**, *Notes on Partial Differential Equations* (UC Davis, revised
  2014-06-18), cited as "Hunter". Its abstract says the notes are heavily
  based on Evans and cover roughly his chapter 2 and chapters 5–7. PDF
  page = printed page + 6. The main stand-in for Evans, chapters 5–7.
- **van Neerven**, *Functional Analysis*, second edition, arXiv
  2112.11166v8. PDF page = printed page + 20.
- **Hunter and Nachtergaele**, *Applied Analysis* (2001), the authors'
  chapter PDFs of chapter 7, "Fourier Series", and chapter 10, cited as
  "H&N" or "H–N". Section 7.3 stands in for Stein and Shakarchi's chapter
  4; section 10.4 treats `H¹ ((0, 1))` directly. PDF page = printed page −
  147 in chapter 7 and − 243 in chapter 10. The text layer of both PDFs is
  unreadable, so every line taken from them was read on a rendered page.
- **Lebl**, *Basic Analysis II*, version 6.3 (2026-05-15), for termwise
  differentiation of series.
- **Clément and Martin**, *The Lax–Milgram Theorem. A detailed proof to be
  formalized in Coq*, Inria RR-8934, arXiv 1607.03618v2. PDF page =
  printed page + 2. It covers Hilbert-space preliminaries and Lax–Milgram
  only: it names `L²`, `H¹` and `H¹₀` as later work (pp. 4 and 60).
- **van Doorn and Macbeth**, *Integrals Within Integrals: A Formalization
  of the Gagliardo-Nirenberg-Sobolev Inequality*, ITP 2024, LIPIcs 309,
  article 37 (page `37:n` is cited as `n`), and **Armstrong and Kempe**,
  arXiv 2604.05984v1, for the far-target hint only.
- **Gantumur**, "MATH 580 Lecture Notes 2: The Cauchy-Kovalevskaya
  theorem", 17 pages, dated October 3, 2011 in the footnote of p. 1, cited
  as "Gantumur". PDF page = printed page. Pages 1–11 were read; sections
  5–6 (pp. 12–17) were not, except Exercise 22, p. 12. The main stand-in
  for Evans, section 4.6.
- **Warnick**, "Handout: The Cauchy-Kovalevskaya Theorem", Cambridge Part
  III, Analysis of PDE, Michaelmas 2019, 5 pages, cited as "Warnick".
- **"Lecture 3 — Existence of Analytic solutions — The Method of
  Majorants"**, 3 pages, with the footnote "Class notes by Ibrahim Al
  Balushi", cited as "the class notes". Gantumur's abstract thanks Ibrahim
  for his class notes; his Lecture Notes 2 is the typed version of the
  same lecture.
- **Lebl**, *Tasty Bits of Several Complex Variables*, version 4.4, is
  read in [05-analysis.md](05-analysis.md), whose rows "Power series (c)",
  "(d)" and "(e)" the Cauchy–Kowalevski hint depends on.

Not available, so anything said of them is from memory and marked so:
Evans; Stein and Shakarchi; Folland, *Introduction to Partial
Differential Equations*; and Boldo, Clément, Faissole, Martin and
Mayero's Coq proof of the Lax–Milgram theorem (CPP 2017), which the
Dirichlet row cites for shapes.

Each formula attributed to a source was read on the rendered page or in
the page text; each hint's "Checked against" says which. Statements are
restated in the source's notation unless the text says otherwise, and a
misprint is shown as a formula.

## Sobolev spaces on an interval

Not blocked. Both "needs" are present: `L²` of any measure as a quotient, with
its Hilbert structure (`Measure/LpSpace`, `L2Inner`, `L2Hilbert`), and section
12's Hilbert spaces (`Topology/Hilbert`). No statement of this row exists in
Quince: a search of `theories/` and of the map files for Sobolev spaces, weak
derivatives, absolutely continuous functions and the Poincaré inequality found
none.

**Statements.** Notation: `(0, 1)` is the interval, `‖·‖` the norm of
`L² (0, 1)`, `⟨·,·⟩` its inner product.

1. Weak derivative. Hunter, Definition 3.1 (p. 47): `f ∈ L¹_loc (Ω)` is weakly
   differentiable with respect to `x_i` if there is `g_i ∈ L¹_loc (Ω)` with
   `∫_Ω f ∂_i φ dx = − ∫_Ω g_i φ dx` for all `φ ∈ C_c^∞ (Ω)`. On the interval,
   H–N, p. 264 (unnumbered definition before Theorem 10.22): `v ∈ L² ([0, 1])`
   is the weak `L²`-derivative of `u ∈ L² ([0, 1])` if
   `∫₀¹ v φ dx = − ∫₀¹ u φ' dx` for all `φ ∈ C_c^∞ ((0, 1))`. Also van Neerven,
   Definition 11.4 (p. 379), and his Remark 11.5 (p. 379): test functions of
   class `C_c^k`, `k ≥ |α|`, give the same notion.
2. A zero weak derivative. Hunter, Proposition 3.6 (p. 49): if
   `f : (a, b) → R` is weakly differentiable and `f' = 0`, then `f` is a
   constant function.
3. The space. Hunter, Definition 3.23 (p. 58): `W^{k,p} (Ω)` is the locally
   integrable `f` with `∂^α f ∈ L^p (Ω)` for `0 ≤ |α| ≤ k`; `H^k = W^{k,2}`;
   the norm is `(Σ_{|α| ≤ k} ∫_Ω |∂^α f|^p dx)^{1/p}`, and `H^k (Ω)` is a
   Hilbert space with `⟨f, g⟩ = Σ_{|α| ≤ k} ∫_Ω (∂^α f) (∂^α g) dx`. For
   `k = 1` this is Hunter's (4.13) (p. 99), `(u, v)₁ = ∫_Ω (u v + Du · Dv) dx`;
   on the interval, `∫₀¹ (u v + u' v') dx`. H–N, p. 264: `H^k ((0, 1))` is the functions of
   `L² ([0, 1])` with `k` weak derivatives in `L² ([0, 1])`. Van Neerven,
   Definition 11.18 (p. 388), uses the norm `Σ_{|α| ≤ k} ‖∂^α f‖_p` and proves
   completeness there; that norm is equivalent to Hunter's and is not the
   Hilbert norm. This hint takes Hunter's.
4. One variable. Hunter, appendix 3.A.2, states these without full proofs:
   - Example 3.59 (p. 79): for `g ∈ L¹ (a, b)`, `f (x) = ∫ₐˣ g (t) dt` is
     absolutely continuous on `[a, b]` and `f' = g` pointwise almost everywhere;
   - Theorem 3.60 (p. 79): `f : [a, b] → R` is absolutely continuous exactly
     when `f'` exists almost everywhere in `(a, b)`, `f' ∈ L¹ (a, b)`, and
     `f (x) = f (a) + ∫ₐˣ f' (t) dt` for every `x ∈ [a, b]`;
   - Theorem 3.62, (3.19) (p. 79): for absolutely continuous `f`, `g`,
     `∫ₐᵇ f g' dx = f (b) g (b) − f (a) g (a) − ∫ₐᵇ f' g dx`;
   - Theorem 3.63 (p. 80): for `f ∈ L¹_loc (a, b)`, `f ∈ AC [a, b]` exactly
     when `f` is weakly differentiable in `(a, b)` with `f' ∈ L¹ (a, b)`. See
     "Faults in the source" for how to read it.
5. `H¹ ⊂ C [0, 1]`. Hunter, Example 4.8 (p. 97):
   `|f (x) − f (y)| ≤ (∫₀¹ |f' (t)|² dt)^{1/2} |x − y|^{1/2}`. H–N, Theorem
   10.25 (p. 266): `H¹ ((0, 1))` is a subset of `C ([0, 1])`, and there is
   `C > 0` with `‖u‖_∞ ≤ C ‖u‖_{H¹}` for all `u ∈ H¹ ((0, 1))` (10.32).
6. `H¹₀`. H–N, Definition 10.23 (p. 265): `H^k₀ ((0, 1))` is the closure of
   `C_c^∞ ((0, 1))` in `H^k ((0, 1))`. Hunter, Example 4.8 (p. 97):
   `H¹₀ (0, 1) = {u ∈ H¹ (0, 1) : u (0) = 0, u (1) = 0}`. H–N, p. 265, after
   Definition 10.23, says the same for `H^k₀`: its functions are those of `H^k`
   whose derivatives of order at most `k − 1` vanish at the endpoints. Neither
   proves it there. **This hint takes the endpoint description as the
   definition** and leaves the closure description to sub-node (f).
7. Poincaré. Hunter, Theorem 4.9, (4.11) (p. 98): for an open `Ω ⊂ Rⁿ` bounded
   in some direction there is `C` with `∫_Ω u² dx ≤ C ∫_Ω |Du|² dx` for all
   `u ∈ H¹₀ (Ω)`; the proof ends with `C = a²` for `Ω` between `0 < x_n < a`.
   Van Neerven, Theorem 11.43 (p. 411): for a bounded open `D` in
   `(0, r) × R^{d−1}` and `1 ≤ p < ∞`,
   `‖f‖_p ≤ r p^{−1/p} ‖∂f/∂x₁‖_p` for `f ∈ W^{1,p}₀ (D)`. On `(0, 1)` with
   `p = 2` these read `∫ u² ≤ ∫ u'²` (Hunter, `a = 1`) and `∫ u² ≤ ½ ∫ u'²`
   (van Neerven, `r = 1`).
8. The Dirichlet inner product. Hunter, Corollary 4.10 (p. 99): `H¹₀ (Ω)` with
   `(u, v)₀ = ∫_Ω Du · Dv dx` (4.12) is a Hilbert space whose norm is
   equivalent to the standard one; the proof gives
   `‖u‖₀ ≤ ‖u‖₁ ≤ (C + 1)^{1/2} ‖u‖₀`.
9. Smooth functions are dense. H–N, Theorem 10.22 (p. 264): `C^∞ ([0, 1])` is
   dense in `H^k ((0, 1))`. Hunter, Theorem 3.24 (p. 59), is the case of `Rⁿ`
   (`C_c^∞ (Rⁿ)` dense in `W^{k,p} (Rⁿ)`, `1 ≤ p < ∞`), and the paragraph after
   it cites Meyers and Serrin for any open set.

Evans, from memory, not read: weak derivatives and `W^{k,p}` are his sections
5.2.1 and 5.2.2, and Poincaré's inequality for `W^{1,p}₀` is in section 5.6.1.

**Route.** The design decision first. On an interval `H¹` can be defined
(i) by weak derivatives against test functions, (ii) as the functions
`u (x) = c + ∫₀ˣ g` with `g ∈ L²`, or (iii) as the completion of `C¹ [0, 1]`
in the `H¹` norm. **Take (ii) as the definition, on the carrier
`R × L² (0, 1)`.** Reasons:

- It is the cheapest over what Quince has. The indefinite integral of a class
  `g` is an inner product, `∫₀ˣ g = ⟨g, χ_{[0, x)}⟩`, so it is defined on the
  quotient with no choice of representative, it is linear in `g`, and
  Cauchy–Schwarz (`inner_abs_le_norm`) gives the Hölder bound of statement 5
  in one line. The Hilbert structure comes from `L²`'s.
- It makes `H¹ ⊂ C [0, 1]` a definition: `(c, g)` has the continuous
  representative `x ↦ c + ⟨g, χ_{[0, x)}⟩` as data. Under (i) or (iii) a
  continuous representative has to be found inside an almost-everywhere class.
- (i) needs integration by parts and du Bois-Reymond's lemma in `L²` before
  the space is even known to be complete with a usable description. (iii)
  needs a metric completion, which Quince does not have
  (`Topology/IsometricExtension` extends maps to a completion that is already
  given), and then the same lemmas to find out what its points are.
- Hunter's Theorems 3.60 and 3.63 say (ii) is the same space as (i). The
  equivalences worth proving are **(i) ⇔ (ii)** (sub-node (d)) and the density
  half of **(iii)**, that `C¹` functions are dense in the complete space
  (sub-node (e)). The pointwise half of 3.60, `f' = g` almost everywhere,
  needs Lebesgue's differentiation theorem, which Quince lacks; leave it out.
  Do not define absolute continuity by Hunter's Definition 3.56 (the `ε`–`δ`
  form over finite families of intervals): nothing in this row or the next
  uses it, and its equivalence with (ii) is the Lebesgue fundamental theorem,
  a measure-theory row of its own.

Steps:

1. The measure. Lebesgue measure on `[0, 1)` as
   `with_density lebesgue (rind (ico 0 1))`, the construction of
   `Fourier/CircleMeasure.circle_measure` on `[−π, π)`. State it once for any
   `ico a b` and copy the proofs of `CircleMeasure` and `CircleDense`: every
   set has finite measure; an integral against it is the Lebesgue integral of
   the cut-off function; a function continuous on `R` is in its `L²`; the inner
   product of two such functions is their Riemann integral; continuous
   functions on `R` vanishing off `(a, b)` are dense in its `L²`
   (`continuous_dense_lp_interval`, after cutting the function off to the open
   interval; the left endpoint, where `ico a b` and the open interval differ,
   is null, as the header of `Fourier/CircleDense` notes). Write `L2I` for
   `Lp` of this measure at `p = 2`, with `a = 0`, `b = 1`.
2. The indefinite integral. For `x : R`, `χ x` is the class of
   `rind (ico 0 x)`, and `lint g x = ⟨g, χ x⟩`. It is `0` for `x ≤ 0` and
   `⟨g, 1⟩` for `1 ≤ x`. Since `‖χ x − χ y‖² ≤ |x − y|`,
   `|lint g x − lint g y| ≤ ‖g‖ |x − y|^{1/2}` for all real `x`, `y`, so
   `lint g` is continuous on `R` and `|lint g x| ≤ ‖g‖`. For `g` the class of
   a continuous `γ`, `lint g x` is the Riemann integral of `γ` over `[0, x]`,
   `0 ≤ x ≤ 1`, so there it has derivative `γ x`
   (`derivable_pt_lim_primitive`).
3. `H¹`. The carrier is `R × L2I`. `h1_fun (c, g) x = c + lint g x`;
   `h1_class (c, g)` is the class of `h1_fun (c, g)` in `L2I`; `h1_der` is the
   second projection. The inner product is Hunter's (4.13):
   `h1_inner p q = ⟨h1_class p, h1_class q⟩ + ⟨h1_der p, h1_der q⟩`. It is the
   pullback of `L2Complex`'s `l2c_inner` along the linear map
   `p ↦ (h1_class p, h1_der p)`, which is injective because
   `‖c · 1‖ = |c|`. Completeness: from `|c| ≤ ‖h1_class (c, g)‖ + ‖g‖` a
   Cauchy sequence has Cauchy components in `R` and `L2I`; their limits
   (`lim_complete`) form the limit, since
   `‖(c, g)‖_{H¹} ≤ |c| + 2 ‖g‖`.
4. The embedding. `|h1_fun p x| ≤ 3 ‖p‖_{H¹}` and
   `|h1_fun p x − h1_fun p y| ≤ ‖p‖_{H¹} |x − y|^{1/2}`. So `p ↦ h1_fun p`
   restricted to `[0, 1]` is a bounded linear injection into
   `Functional/ContinuousMaps`'s `CMap` of the closed interval with `sup_norm`.
5. `H¹₀` and Poincaré. `h1_zero p` says `h1_fun p 0 = 0` and `h1_fun p 1 = 0`,
   that is `c = 0` and `⟨g, 1⟩ = 0`. Evaluations are bounded functionals, so
   `h1_zero` is a closed submodule (`closed_kernel`, `closed_and`), and a
   closed submodule of a Hilbert space is one (a small general lemma, proposed
   for `Topology/`). For `c = 0`, `|lint g x| ≤ ‖g‖` gives
   `‖h1_class (0, g)‖ ≤ ‖g‖`, Hunter's Poincaré inequality with `C = 1`;
   `|lint g x|² ≤ x ‖g‖²` gives van Neerven's constant `½`, at the cost of
   `∫₀¹ x dx`. Hence Hunter's Corollary 4.10: on `H¹₀` the Dirichlet inner
   product `⟨h1_der p, h1_der q⟩` has norm between `‖p‖_{H¹} / √2` and
   `‖p‖_{H¹}`, so it is an inner product and complete.
6. Integration by parts in `L²`. For `g, h : L2I`,
   `⟨[lint g], h⟩ + ⟨g, [lint h]⟩ = lint g 1 · lint h 1`. This is Hunter's
   (3.19) for `f = lint g` and `g = lint h` with `a = 0`, `b = 1`. Both sides
   are bilinear and bounded by `3 ‖g‖ ‖h‖`; for classes of continuous
   functions it is `RiemannInt_by_parts_continuous`; density (step 1) carries
   it to all of `L2I`. Fubini on the triangle `{t < x}` also proves it and
   costs more: the triangle's measurability and a product measure of two
   densities.
7. Weak derivatives. A test function is a `φ : R → R` with a derivative `φ'`
   at every point, `φ'` continuous at every point, and `φ 0 = 0 = φ 1`.
   `IsWeakDeriv u v` for `u, v : L2I` says `⟨u, [φ']⟩ = − ⟨v, [φ]⟩` for every
   test function. **This departs from the sources**, whose test functions are
   `C_c^∞ ((0, 1))`: the class here is larger, so a weak derivative in this
   sense is one in theirs. It is the class du Bois-Reymond's lemma already
   uses in Quince (`Differential/FundamentalLemma.IsVariation`, with `η'`
   continuous everywhere), and with it no mollifier is needed. Then:
   - (ii) ⇒ (i): `IsWeakDeriv (h1_class (c, g)) g`, by step 6 with
     `h = [φ']`, since `lint [φ'] x = φ x` on `[0, 1]`.
   - du Bois-Reymond in `L²` (Hunter's Proposition 3.6): if `⟨w, [φ']⟩ = 0`
     for every test function, `w = ⟨w, 1⟩ · 1`. For continuous `γ` with mean
     `m = ⟨[γ], 1⟩`, the primitive of `γ − m` is a test function, so
     `⟨w − ⟨w, 1⟩ · 1, [γ]⟩ = 0`; by density the vector is orthogonal to
     itself. This is Hunter's argument with his fixed bump `η` replaced by the
     constant `1`, which the larger test class allows.
   - (i) ⇒ (ii): if `IsWeakDeriv u v` then `u − [lint v]` has weak derivative
     `0`, so `u = h1_class (c, v)` with `c = ⟨u − [lint v], 1⟩`.
8. Density of `C¹`. For `(c, g)` and `ε > 0` there is merely a continuous `γ`
   with `‖(c, g) − (c, [γ])‖_{H¹} < ε`, and `h1_fun (c, [γ])` is `C¹` on
   `[0, 1]` with derivative `γ`. With step 3 this is the content of (iii).
9. Later, and not needed by row 2: agreement with the sources' test class. A
   weak derivative against `C_c^∞ ((0, 1))` is one against step 7's class once
   `C_c^∞ ((0, 1))` is dense in `L2I`. Quince has no mollifiers; a route
   without them is Weierstrass approximation (`Probability/Weierstrass`) times
   a smooth cut-off built from `Analysis/SmoothStep.smooth_step`.

**Lemmas in build order.** Proposed names; `μ` is the interval measure, all
classes are in `L2I`, and every lemma sits under the section hypotheses of
`Measure/LpSpace` (`Univalence`, `ExcludedMiddle`).

Sub-node (a):

- `interval_measure a b`: the measure `with_density lebesgue (rind (ico a b))`;
  `ismeasure_interval`; `interval_measure_finite`: no set has measure `∞`;
  `interval_measure_ico`: for `a ≤ y ≤ x ≤ b`, the measure of `ico y x` is
  `x − y`, and for any `y ≤ x` it is at most `x − y`.
- `integral_interval`: for measurable `g`, `∫ g dμ` is the Lebesgue integral
  of `rind (ico a b) · g`.
- `islp_interval_continuous`: a function continuous at every point of `R` is in
  `L²` of `μ`. `islp_interval_bounded`: so is a measurable function bounded on
  `[a, b)`.
- `l2_interval_riemann`: for `α`, `β` continuous on `R`, `⟨[α], [β]⟩` is the
  Riemann integral of `α β` over `[a, b]`.
- `continuous_dense_l2_interval`: for `f` in `L²` of `μ` and `ε > 0` there is
  merely a `γ` continuous on `R`, zero off `(a, b)`, with `‖f − γ‖ < ε`.
- `l2i_one`: the class of the constant `1`; `‖c · l2i_one‖ = |c|` (for
  `a = 0`, `b = 1`).
- `l2i_ind x`: the class of `rind (ico 0 x)`;
  `l2i_ind_dist`: `‖l2i_ind x − l2i_ind y‖² ≤ |x − y|`.
- `lint g x = ⟨g, l2i_ind x⟩`; `lint_plus`, `lint_scalar`: linear in `g`;
  `lint_left`: `lint g x = 0` for `x ≤ 0`; `lint_right`:
  `lint g x = ⟨g, l2i_one⟩` for `1 ≤ x`.
- `lint_holder`: `|lint g x − lint g y| ≤ ‖g‖ √|x − y|`;
  `lint_bound`: `|lint g x| ≤ ‖g‖`; `continuity_pt_lint`.
- `lint_riemann`: for `γ` continuous on `R` and `0 ≤ x ≤ 1`, `lint [γ] x` is
  the Riemann integral of `γ` over `[0, x]`; `derivable_lint`: so
  `lint [γ]` has derivative `γ x` at each `x` of `(0, 1)`.
- `lint_l2 g`: the class of `lint g`; linear; `‖lint_l2 g‖ ≤ ‖g‖`.

Sub-node (b):

- `ishilbert_submodule` (proposed for `Topology/`): for a Hilbert space
  `(V, ip)` and a closed submodule `M`, `submodule_carrier M` with
  `ip` on first projections is a Hilbert space.
- `iscomplete_equiv_inner` (proposed for `Topology/`): if two inner products
  on `V` satisfy `ip₂ v v ≤ C · ip₁ v v` and `ip₁ v v ≤ C' · ip₂ v v`, and
  `inner_dist ip₁` is complete, so is `inner_dist ip₂`.
- `H1 = R × L2I`, `h1_fun`, `h1_class`, `h1_der`, `h1_inner`.
- `h1_class_linear`; `isinnerproduct_h1`.
- `h1_const_le`: `|c| ≤ ‖h1_class (c, g)‖ + ‖g‖`;
  `h1_norm_le`: `‖(c, g)‖_{H¹} ≤ |c| + 2 ‖g‖`.
- `ishilbert_h1` (under `HasTrChoice 0 nat`, from `ishilbert_l2`).
- `h1_sup_bound`: `|h1_fun p x| ≤ 3 ‖p‖_{H¹}`; `h1_holder`:
  `|h1_fun p x − h1_fun p y| ≤ ‖p‖_{H¹} √|x − y|`.
- `h1_cmap p`: `h1_fun p` on `[0, 1]`, a point of `CMap`;
  `isboundedlinear_h1_cmap`; `h1_cmap_injective`.

Sub-node (c):

- `h1_eval x`: `p ↦ h1_fun p x`, a bounded linear functional on `H1`.
- `h1_zero p`: `h1_fun p 0 = 0` and `h1_fun p 1 = 0`; `issubmodule_h1_zero`;
  `closed_h1_zero`; `h1_zero_iff`: `h1_zero (c, g)` exactly when `c = 0` and
  `⟨g, l2i_one⟩ = 0`.
- `H10 = submodule_carrier h1_zero`; `ishilbert_h10` for the restricted
  `h1_inner`.
- `poincare_interval`: for `p` with `h1_fun p 0 = 0`,
  `‖h1_class p‖ ≤ ‖h1_der p‖`. `poincare_interval_half`: the same with
  `‖h1_class p‖² ≤ ½ ‖h1_der p‖²` (van Neerven's constant; optional).
- `h10_dirichlet p q = ⟨h1_der p, h1_der q⟩` on `H10`;
  `h10_norm_equiv`: `h10_dirichlet p p ≤ h1_inner p p ≤ 2 · h10_dirichlet p p`;
  `isinnerproduct_h10_dirichlet`; `ishilbert_h10_dirichlet`.

Sub-node (d):

- `lint_by_parts`: `⟨lint_l2 g, h⟩ + ⟨g, lint_l2 h⟩ = lint g 1 · lint h 1`.
- `IsTestFun φ φ'`; `lint_test`: for a test function, `lint [φ'] x = φ x` for
  `0 ≤ x ≤ 1`.
- `IsWeakDeriv u v`; `weak_deriv_h1`: `IsWeakDeriv (h1_class (c, g)) g`.
- `du_bois_reymond_l2`: if `⟨w, [φ']⟩ = 0` for every test function, then
  `w = ⟨w, l2i_one⟩ · l2i_one`.
- `h1_of_weak_deriv`: if `IsWeakDeriv u v`, there is a unique `c` with
  `u = h1_class (c, v)`; `weak_deriv_unique`: `v` is determined by `u`;
  `weak_deriv_iff`: `IsWeakDeriv u v` exactly when `u = h1_class (c, v)` for
  some `c`.

Sub-node (e):

- `c1_dense_h1`: step 8.

**Already in Quince.**

- `L²`. `Measure/LpSpace`: `Lp mu p` is the kernel's set quotient of the
  record `LpFun` by almost-everywhere equality, for any `[0, ∞]`-valued measure
  `mu` on any measurable space and real `1 ≤ p`; real-valued functions only;
  `lp_class`, `lp_class_eq`, `ae_eq_of_lp_class`, `ismetric_lp`. Its section
  takes `Univalence` and `ExcludedMiddle`. `Measure/L2Inner`: `l2_inner`,
  `islp_rind` (the indicator of a set of finite measure is in `L²`),
  `islp_two_of_square`, `lp_norm_square`. `Measure/L2Hilbert`: `l2_qinner`
  (by `Quotient_rec2`), `isinnerproduct_l2`, `isleftmodule_l2`, and
  `ishilbert_l2` under `HasTrChoice 0 nat`. Completeness (Riesz–Fischer) is
  `Measure/LpSpaceComplete.lp_complete`, under the same choice. Classes are
  handled with the HoTT library's `Quotient_rec2` and `Quotient_ind_hprop`,
  as `L2Hilbert` does. `LinearAlgebra/InnerProduct.IsInnerProduct` has the
  field `inner_self_zero` (`ip v v = 0` gives `v = 0`).
  `Measure/CondExpSets`: `lpf_rind` (an indicator as an `LpFun`) and
  `islp_const` (constants are in `L²`), in a section whose hypothesis `hfin`
  says every set has finite measure. That section also binds countable choice
  and a sub-σ-algebra; if they get in the way, both facts are two lines from
  `islp_rind`.
- A product of two `L²` spaces as a Hilbert space:
  `Measure/L2Complex.L2C`, `l2c_inner`, `isinnerproduct_l2c`, `ishilbert_l2c`.
  It is the model for `H1`'s instances, and its comment on naming the product
  instances again at a `Definition` applies to `H1`.
  `Algebra/ProductModule.isleftmodule_prod`.
- The interval. `Measure/LebesgueBorel.lebesgue`;
  `Measure/LebesgueIntervals`: `ico`, `measurable_ico`, `lebesgue_ico`,
  `lebesgue_ico_finite`, `rind_ico_split`. `Measure/WithDensity`:
  `with_density`, `ismeasure_with_density`, `integral_with_density`,
  `integrable_with_density`, `integrable_of_with_density`.
  `Measure/IndicatorReal`: `rind`, `rind_square`, `measurable_rind`,
  `integral_rind`. The proofs to copy: `Fourier/CircleMeasure`
  (`circle_measure`, `circle_measure_finite`, `integral_circle`,
  `integrable_circle_continuous`, `integral_circle_continuous`),
  `Fourier/TrigSystem.islp_circle_continuous`, and `Fourier/CircleDense`
  (`lp_norm_circle`, `islp_cut`, `lp_norm_circle_sup`,
  `continuous_periodic_dense`).
- Lebesgue against Riemann. `Measure/LebesgueRiemann`: `piece`,
  `integrable_piece`, `integral_piece_split`, `lebesgue_riemann`.
  `Measure/LebesgueContinuous`: `lebesgue_riemann_continuous`, and for a
  function continuous only on `[a, b]`, `clamped`, `continuity_clamped`,
  `clamped_on`, `measurable_closed_on`.
  `Measure/MeasurableReal.measurable_of_continuity_pt`.
- Density. `Measure/ContinuousDense.continuous_dense_lp_interval`: an `f` in
  `Lᵖ` of Lebesgue measure on `R`, zero off `(u, v)`, is within `ε` of a `g`
  continuous on `R` and zero off `(u, v)`, merely.
  `Measure/StepDense.step_dense_lp`.
- Calculus. `Analysis/Primitive`: `primitive`, `derivable_pt_lim_primitive`
  (under `ExcludedMiddle`). `Analysis/FTC.FTC_Riemann`.
  `Analysis/IntegrationRules`: `RiemannInt_by_parts`,
  `RiemannInt_by_parts_continuous`.
- du Bois-Reymond for continuous functions:
  `Differential/FundamentalLemma`: `IsVariation`, `du_bois_reymond`,
  `fundamental_lemma`. The `L²` lemma above is new; its test class is
  `IsVariation 0 1` with `η'` continuous on all of `R`.
  `Differential/C1Interval`: `IsC1ab`, `C1ab`, a normed space of `C¹` maps,
  usable to state sub-node (e).
- Hilbert spaces. `Topology/Hilbert.IsHilbert`;
  `Topology/InnerNorm`: `inner_norm`, `inner_dist`, `inner_abs_le_norm`,
  `inner_norm_square`; `Topology/CompleteMetric`: `IsCauchy`, `IsComplete`,
  `lim_complete`, `iscomplete_R`; `Topology/LinearFunctional`: `IsBounded`,
  `kernel_hprop`, `issubmodule_kernel_hprop`, `closed_kernel`,
  `isbounded_inner`, `inner_ext`; `Topology/MetricClosed.closed_and`;
  `Topology/ClosedLimit.closed_lim`; `Algebra/Submodule`: `IsSubmodule`,
  `submodule_carrier`, `isleftmodule_submodule`.
- `C [0, 1]`. `Functional/ContinuousMaps`: `CMap`, `sup_norm`,
  `isnormedmodule_cmap`; `Functional/ContinuousMapsComplete`:
  `compact_c_interval`, `isbanach_c_interval`;
  `Functional/ContinuousNormed.continuous_normed_iff`;
  `Functional/BoundedLinear.IsBoundedLinear`;
  `Functional/NormedInstances`: `isnormed_inner`, `isbanach_hilbert`.
- Other. `Measure/Holder.holder` (not needed: the `p = 2` case is
  `inner_abs_le_norm`). `Measure/Fubini.fubini`, for the other proof of step 6.

Missing, and what replaces each here:

- Absolutely continuous functions, the Lebesgue fundamental theorem of
  calculus and Lebesgue's differentiation theorem: absent. Definition (ii)
  needs none of them.
- Mollifiers and the density of `C_c^∞` in `L²`: absent. Only step 9 needs
  them, and it has a route without mollifiers.
- A closed submodule of a Hilbert space as a Hilbert space, and completeness
  under an equivalent inner product: absent; the two proposed `Topology/`
  lemmas. A product of two Hilbert spaces exists only as `L2C`.
- Metric completion: absent; not needed.
- An `L²` space of an interval: only `circle_measure` on `[−π, π)`.

**Obstacles.**

- Classical hypotheses. Everything over `Measure/` already sits under
  `Univalence` and `ExcludedMiddle` (section hypotheses of `LpSpace`), so the
  row inherits them and adds no new use, except `closed_lim` (excluded middle)
  inside `ishilbert_submodule`. `HasTrChoice 0 nat` enters only through
  `ishilbert_l2`, so only the completeness statements carry it:
  `ishilbert_h1`, `ishilbert_h10`, `ishilbert_h10_dirichlet`. State the
  inner-product and embedding lemmas without it.
- No choice of representatives. `lint` is `l2_qinner` against a fixed class, so
  it needs no representative. A proposition about a class (density, the
  integration by parts) is proved by `Quotient_ind_hprop` from a
  representative. du Bois-Reymond ends with `inner_self_zero`, an equality of
  classes, so no "almost everywhere" set is handled by hand. The one place
  almost-everywhere reasoning is visible is `lint_right` and
  `interval_measure_ico` (the point `1` and the set off `[0, 1)` are null for
  `μ`).
- Constructive content kept: `h1_fun` and the embedding into `C [0, 1]` are
  data computed from `(c, g)`; the witness `c` of `h1_of_weak_deriv` is
  `⟨u − lint_l2 v, l2i_one⟩`, unique, so it is data too.
- `lint g` is a function on all of `R`, constant outside `[0, 1]`. Keep it so:
  `Measure/` wants functions on `R` measurable everywhere, and
  `measurable_of_continuity_pt` wants continuity at every point. A function
  continuous only on `[0, 1]` goes through `clamped`.
- Derivatives of `lint [γ]` hold on the open interval; at `0` and `1` the
  function is constant on one side. State pointwise derivatives on `(0, 1)`,
  or use the primitive of `γ` on `R`, which agrees with `lint [γ]` on
  `[0, 1]`.
- Universes. The interval measure, `integral`, `IsLp` and `HasTrChoice 0 nat`
  meet the traps of (`pitfalls.md`, Universes: measures and σ-algebras): give
  each lemma its own `HasTrChoice` binder, and take a measurability fact as a
  hypothesis of a small lemma when one function is used at two levels.
- Instance search. `H1` and `L2I` as `Definition`s do not unfold for instance
  search; name `Plus`, `Zero`, `Neg`, `Scalar R` for them explicitly, as
  `Measure/L2Complex` does (`pitfalls.md`, Instance search: missing or wrong
  instances).
- The two inner products on `H10` share one carrier. State the Dirichlet one
  as an explicit argument (`IsHilbert H10 h10_dirichlet`), never as an
  instance found by search.
- General `(a, b)`. The measure layer costs nothing more for `ico a b`, and
  `circle_measure` is then the case `(−π, π)`. `H¹` itself is stated on
  `(0, 1)`, as the row asks; on `(a, b)` the constants become `b − a` and
  `l2i_one` no longer has norm `1`.

**Split.**

- (a) The interval measure, `L² (0, 1)` and the indefinite integral: steps 1–2.
  Locators: Hunter, Example 3.59 (p. 79) and Example 4.8 (p. 97). Split in
  the map (2026-11-21) into (a1), step 1, and (a2), step 2.
  - (a1) landed in `Measure/IntervalMeasure` and `Measure/IntervalDense`,
    for any `[a, b)`, under the names proposed above, with
    `interval_measure_le` for "at most `x − y`" and the density statement
    `continuous_dense_l2_interval` at the level of functions. Not done:
    `islp_interval_bounded`. `Fourier/CircleWindow.ae_ne_point` (the
    point `u` is null) lives in `Fourier/`, which `Measure/` may not
    import, so `continuous_dense_l2_interval` builds the same `ae` term
    inline; (a2) can do the same at the point `1`.
  - (a2) landed in `PDE/IndefiniteIntegral` and
    `PDE/IndefiniteIntegralRiemann`, over `interval_measure 0 1`, under the
    names proposed above, with `l2i_ind_dist_le` for `l2i_ind_dist`,
    `inner_norm_scalar_one` for `‖c · l2i_one‖ = |c|`, `l2i_class f hf` for
    the class `[γ]` of a continuous function, and `lint_l2_plus`,
    `lint_l2_scalar`, `lint_l2_norm` for `lint_l2`. Norms are
    `inner_norm (l2_qinner mu)`. `L2I` is not a definition: the files
    write `Lp (interval_measure 0 1) 2`, so no instance has to be named
    again. `derivable_lint` goes through `Analysis/Primitive.primitive`
    and `derivable_pt_lim_local`, on `(0, 1)` only.
- (b) `H¹ (0, 1)` as a Hilbert space and `H¹ ⊂ C [0, 1]`: steps 3–4.
  Locators: Hunter, Definition 3.23 (p. 58), (4.13) (p. 99); H–N, Theorem
  10.25 (p. 266).
  - (b) landed in `PDE/SobolevH1`, `PDE/SobolevH1Complete` and
    `PDE/SobolevH1Embedding`, under the names proposed above, with
    `h1_class p = scalar (fst p) l2i_one + lint_l2 (snd p)` (linear by the
    module laws; `h1_class_fun` says it is the class of `h1_fun p`),
    `h1_const_le_norm` (`|c| ≤ 2 ‖p‖₁`), `h1_class_norm_le`,
    `h1_der_norm_le`, and `h1_cmap_sup_le` for (10.32). Completeness is
    proved directly, coordinate by coordinate, as in
    `Measure/L2Complex.ishilbert_l2c`; neither `Topology/` lemma was
    needed, so both move to (c), which uses them. Every lemma carries
    `HasTrChoice 0 nat`, not only completeness: `interval_measure`'s
    `IsMeasure` instance needs it, so the files bind it as a section
    `Context`, as (a2) does.
  - Not done: `h1_cmap_injective`. `h1_cmap p = h1_cmap q` gives
    `fst p = fst q` and `lint (snd p − snd q) = 0` on `[0, 1]`, and
    concluding `snd p = snd q` needs that classes orthogonal to every
    `χ_[0, x)` vanish, which is du Bois-Reymond in `L²` (step 7), or the
    integration by parts of step 6 against `[γ]`. Prove it in (d).
- (c) `H¹₀` and the Poincaré inequality, with the two `Topology/` lemmas
  listed under sub-node (b): step 5.
  - (c) landed in `PDE/SobolevH10`, `PDE/Poincare`,
    `Topology/HilbertSubmodule` and `Topology/CompleteEquiv`, under the
    names proposed above, with these departures. `h1_zero` is the
    conjunction of the kernels of `h1_eval 0` and `h1_eval 1`, so
    `closed_h1_zero` is `closed_and` of two `closed_kernel`s.
    `ishilbert_submodule` takes the submodule as `V -> HProp` and its
    closedness for `open_metric (inner_dist ip)`; the restricted inner
    product is `sub_inner`. `iscomplete_equiv_inner` is stated with norms,
    `‖v‖₁ ≤ a ‖v‖₂` and `‖v‖₂ ≤ b ‖v‖₁` with `a, b > 0`, as a corollary of
    `iscomplete_equiv_dist` for any two metrics. `poincare_interval` needs
    only `h1_fun p 0 = 0`; `poincare_interval_sq` is the squared form.
    `h10_norm_equiv` is Hunter's `‖u‖₀ ≤ ‖u‖₁ ≤ √2 ‖u‖₀`, squared.
    `isinnerproduct_h10_dirichlet` is a lemma, not an instance. Not done:
    `poincare_interval_half` (van Neerven's `½`), marked optional above.
- (c) `H¹₀` and the Poincaré inequality: step 5. Locators: Hunter, Example 4.8
  (p. 97), Theorem 4.9 (p. 98), Corollary 4.10 (p. 99); van Neerven, Theorem
  11.43 (p. 411); H–N, Definition 10.23 (p. 265).
- (d) Integration by parts and weak derivatives, (i) ⇔ (ii): steps 6–7.
  Locators: Hunter, Definition 3.1 (p. 47), Proposition 3.6 (p. 49), Theorems
  3.62 and 3.63 (pp. 79–80); H–N, p. 264.
  - (d) landed in `PDE/IntegrationByParts`, `PDE/WeakDerivative`,
    `PDE/WeakDerivativeUnique` and `Analysis/PolyFunDeriv`, under the
    names proposed above, with these departures. Density is one lemma,
    `l2i_dense_zero`: a functional Lipschitz for the norm that vanishes on
    the classes of continuous functions zero off `(0, 1)` vanishes;
    `lint_by_parts` applies it twice to the defect of (3.19), once in each
    argument. `IsTestFun phi dphi` is a record (`test_deriv`, `test_cont`,
    `test_zero`, `test_one`), with classes `test_class` and
    `test_der_class`. `weak_deriv_unique` was not a corollary of
    `h1_of_weak_deriv`: it needs the test functions themselves dense
    (`test_dense`), which no step above gives. It is proved by Weierstrass
    (`Probability/Weierstrass`): a polynomial within `r` of a continuous
    `f` vanishing at `0` and `1`, minus the line through its endpoint
    values, is a test function within `3 r` of `f` (`test_approx`), and a
    polynomial is `C¹` by `Analysis/PolyFunDeriv.derivable_polyfun`. Also
    proved: `h1_class_injective`, from which `h1_cmap_injective` follows.
    `weak_deriv_iff` is stated with `{c : R & u = h1_class (c, v)}`.
- (e) `C¹` functions are dense: step 8. Locators: H–N, Theorem 10.22 (p. 264);
  Hunter, Theorem 3.24 (p. 59).
  - (e) landed in `PDE/SobolevH1Dense`, with these departures. The `C¹`
    functions are `Differential/C1Interval`'s `C1ab 0 1` (derivative
    constant off `[0, 1]`), sent into `H1` by `h1_of_c1 u = (u 0, [u'])`;
    `h1_fun_of_c1` says its function is `u` on `[0, 1]`, by `FTC_Riemann`.
    The approximant of `(c, g)` is `c1_primitive c f`, `c + ∫₀ˣ f ∘ clamp`
    for a continuous `f` near `g`, so `p − h1_of_c1 u = (0, g − [f])` and
    `h1_norm_le` bounds it by `2 ‖g − [f]‖`. The density of continuous
    classes is `PDE/IntegrationByParts.l2i_dense`, from which
    `l2i_dense_zero` is now proved. `test_approx` was not needed.
- (f) Later: agreement with `C_c^∞ ((0, 1))` test functions, and
  `H¹₀` as the closure of `C_c^∞ ((0, 1))`: step 9. Locators: van Neerven,
  Remark 11.5 (p. 379); H–N, Definition 10.23 (p. 265).
  - (f) landed in five files. Smoothness of one variable is
    `Analysis/SmoothFun.IsSmoothFun f := forall n, IsCn n f`, with
    `IsCn (S n) f` a derivative everywhere that is `Cⁿ`; each closure
    (products, reciprocals, affine substitution) is one induction on
    `n`, so no Leibniz formula is needed. `C_c^∞ ((0, 1))` is
    `PDE/SmoothTest.IsSmoothTest φ φ'`, vanishing off `[δ, 1 − δ]`.
    Density in `L²` (`smooth_test_dense`) is step 9's route: a polynomial
    times `PDE/SmoothPlateau.cutoff_plateau`, which is 1 on
    `[2δ, 1 − 2δ]`; it lives in `PDE/` because the smooth step's sign
    lemmas are in `Differential/SmoothBump`. Agreement
    (`weak_deriv_smooth_iff`) goes through du Bois-Reymond with Hunter's
    bump `η`, taken from density as a smooth test function within `1/2`
    of `1`; `γ − (⟨γ, 1⟩ / ⟨η, 1⟩) η` has a smooth test primitive
    (`stest_primitive`, by `null_derivative_loc`). The closure is
    `PDE/SobolevH10Closure.h10_closure`, stated with `ε` and the metric
    of `h1_inner`.

Row 2 needs (a)–(d). (e) and (f) can wait.

**(c2) landed** on 2026-11-21 as `Analysis/DampedSeries` and `PDE/HeatInitial`, with
`trig_series_fourier` added to `Fourier/UniformTrigSeries`. Departures from the list
above: both limits are stated as `merely {d & 0 < d * forall t, 0 < t -> t < d -> …}`.
They rest on one general lemma, `damped_series_small`: if `Σ m` converges, there is a
`δ`, depending only on `m`, `w` and `ε`, such that every series with `c n ≤ m n` and
`c n ≤ m n w n t` (`0 ≤ t < δ`) sums below `ε`. `damping_bounds` gives
`0 ≤ 1 − exp (−y) ≤ min (1, y)` for `y ≥ 0`. `heat_sol_initial_uniform` compares
`heat_sol a t` with `trig_series a` and needs no bound `B`. The identification `g = f` is
`trig_series_fourier` (the partial sums converge, so do their Cesàro means, which are the
Fejér means, and those converge to `f`), and `heat_sol_initial_continuous` is the uniform
statement for `f` itself. The integrability of an `L²` function on the circle, which
`fourier_coef_minus` needs, comes from `CondExpSets.integrable_l2` with
`circle_measure_finite`. (d) is next.

**(d) split and (d1) landed** on 2026-11-21 as `PDE/HeatEnergy`. (d1) is the energy
and uniqueness; (d2) landed the same day as `PDE/HeatWellPosed`. The class of solutions
is a section `Context`: `u ut ux uxx : R -> R -> R` and `T`, with, for `0 < t < T`, `periodic (u t)`,
`derivable_pt_lim (u t) x (ux t x)`, `derivable_pt_lim (ux t) x (uxx t x)`,
`derivable_pt_lim (fun s => u s x) t (ut t x)`, `ut t x = uxx t x`, and `cont2_at` of `u`
and `ut`. `heat_ux_periodic` derives the periodicity of `u_x`. `heat_energy_deriv`
differentiates `t ↦ ∫_{−π}^{π} u (clamp a b t, x)² dx` at `t₀ ∈ (a, b)`, for
`0 < a < b < T` and any integrability proofs, with value `−2 ∫ u_x (t₀, ·)²`; the clamp
makes `param_derivative`'s integrability at every real `t` hold, and
`derivable_pt_lim_local` removes it near `t₀`. `heat_energy_decreasing` takes `[a, b]`
around `[t₁, t₂]` and applies `derive_increasing_interv` to `−E`. `heat_unique` states
the energy's limit as: for every `ε > 0` merely a `δ > 0` with `∫ u (s, ·)² < ε` for
`0 < s < δ`, for every integrability proof. In (d2), `heat_periodic_wellposed`, the
series solution is in this class on any `T` by `PDE/HeatSolution` and `PDE/HeatContinuity`;
the difference `v − u` of two solutions is in it (`cont2_plus`, `cont2_opp`,
`derivable_pt_lim_minus`); `l2_dist_triangle` is `minkowski` for
`‖v − u‖₂ ≤ ‖f − v‖₂ + ‖f − u‖₂`; and the energy is `‖v − u‖₂²` by
`integral_circle_continuous` and `lp_norm_square`, the last applied by `transport`, since
`rewrite` finds no `l2_inner` subterm after the `change`.

**(g2) landed** on 2026-11-21. `PDE/CauchyKowalevskiSums`: `mps_sum_mvar`,
`ps_bounded_sum_fun` (a sum function on `|t| < s` from `ps_bounded`, by `LEM` and
`Radius.abel_cv`), `ck_system_of_sums` (step 10's lemma: majorants `F_j ≫ f_j`, `G ≫ I (u)`
with `G` zero in degree 0 and convergent at a point `y` with `s_0 ≤ θ y_l`; equal sums of
`∂_n u_j` and `f_j` at `(x, I (u) (x))` on `Σ |x_i| < s_0` give the formal system), and
`ck_slot_sum` for `σ : Fin N ≃ ck_slot n' m` (through `fsum` and `ck_slot_equiv`).
`PDE/CauchyKowalevskiMajorantSystem`, for `σ` a bijection and the hypotheses of
`MajorantScalarCoefSum` with `ρ ≤ 1`, `0 < s`: `ck_major_ell`, `ck_major_F_val_sum`,
`ck_major_system` (the `v`, `w` of the scalar sums are built in the proof from the new
`MajorantScalarCoefSum.ck_major_coef_bounded`, `ck_major_coef_deriv_bounded`; diamond
`s_0 = s / (2 (n' + 1) + 2)`, `y = 2 s_0`, `θ = 1 / 2`) and `ck_major_dominates` (with
`ck_majorises`: `U ≫ ck_coef σ f j` when `(f_j)_0 = 0` and `|(f_j)_β| r^|β| ≤ M`). For (g3):
`ck_major_dominates` gives `|(u_j)_α| ≤ (U_j)_α`; `U` converges where `|L (z)| < s`
(`ck_major_U_sum`), so the formal solution converges absolutely there; still to choose
`ρ`, `ω`, `s` from `M`, `r` (step 7) and to prove the equation by `ck_system_of_sums`'s
converse direction (G1 and `mps_subst_sum` with `F ≫ f`, `I (U) ≫ I (u)`).

**(g3) landed** on 2026-11-21 as `PDE/CauchyKowalevskiZero`: `mps_majorised_cv`,
`mps_sum_fun` (a sum function on a diamond, by `LEM`), `ck_arg`, `ck_zero_cv`,
`ck_zero_deriv_cv`, `ck_zero_coef_bound` (Gantumur's (29) for `u` at `ε`, from
`mps_coef_bound` on `U`), `ck_zero_of` and `cauchy_kowalevski_zero`: on
`Σ |x_i| < ε = s / (2 (n' + 1) + 2)` the formal solution sums to `u_j`, `∂_i u_j` exists as
`rpartial` (by `mps_partial`), (40) holds with `f_j`'s value the sum of its series at
`ck_arg`, and `u_j (x', 0) = 0`. `CauchyKowalevskiMajorantSystem` now exports
`ck_major_inner_low` (no constant terms in `I (U)`). For (g4): `ρ`, `ω`, `s` are still
hypotheses; step 7's choice (`ρ = r / (r + 3 n' m M)`, `ω = M`,
`σ_0 = r² / (6 (r + m M (r + 3 n')))`) must be shown to meet them, then steps 10–11.

**(g4) split and (g4a) landed** on 2026-11-21. The map splits (g4) into (g4a) (step 7's
constants), (g4b) (CK3, step 10) and (g4c) (general `f_j (0)`, step 11). (g4a) is
`PDE/CauchyKowalevskiRadius`: `ck_radius_rho_pos`, `ck_radius_rho_le`, `ck_radius_aM`
(`3 a' M ≤ r`), `ck_radius_xi` (`(1 / ρ + m M) s = r / 6`), `ck_radius_s_pos` and
`cauchy_kowalevski_zero_radius` (`cauchy_kowalevski_zero` at `ρ = r / (r + 3 n' m M)`,
`ω = M`, `s = r² / (6 (r + m M (r + 3 n')))`, from `0 < M`, `0 < r` alone). For (g4b): the
class of solutions (families convergent on a diamond, or bounded at a radius), the slice
of each `ũ_j` from the data on sums (G2 in `n'` variables), and a majorant of `I (ũ)` with
no constant terms that converges at a point `y`, for `ck_system_of_sums`, then
`ck_coef_unique`.

**(g4b) landed** on 2026-11-21. `Analysis/MultiSliceScale`: `mps_deriv_zero_fam`,
`mps_sum_slice` (at `x_n = 0` a family sums to what its slice sums to, from
`MultiIdentity.mhom_snoc`), `mps_sum_scale_le` (no constant term: the sum at `λ z` is at
most `λ` times the sum at `z`), `mdelta_cases`. `PDE/CauchyKowalevskiUnique`, for any slot
map `σ`, `|(f_j)_β| r^|β| ≤ M` (no `f_j (0) = 0`), families `v_j` with `|(v_j)_α| t^|α| ≤ C`
and functions `u_j`, `p_ij` with the sums, `rpartial`, (40) and the data on
`Σ |x_i| < t`: `ck_unique_slice` (`mps_identity` in `n'` variables),
`ck_unique_deriv_sum` (`mps_partial` at `e = t / 2` and `uniqueness_limite`),
`ck_unique_inner_low`, `ck_unique_inner_small` (`mps_abs_cv` at `(c_0, …, c_0)`, then
`mps_sum_scale_le`) and `cauchy_kowalevski_unique` (`ck_system_of_sums` with the
majorants `|f_j|`, `|I (v)|` and `θ = 1 / 2`, then `ck_coef_unique`). For (g4c): step 11;
the uniqueness half of the general case can reuse `cauchy_kowalevski_unique` directly,
since it already allows any `f_j (0)`.

**(g4c) landed** on 2026-11-21. `Analysis/MultiSubstConst`: `mps_subst_const`
(`(a ∘ g)_γ = a_0` at degree `0`, with no hypothesis on `g`). `PDE/CauchyKowalevskiShift`,
over a slot map `σ` and the slot `zn` with `σ zn = ck_z (inr tt)`: `ck_shift_c`, `ck_shift`
(`T`), `ck_shift_major`, `ck_shift_f` (`f̃_j = f_j ∘ T + (− c_j) · 1`), `ck_shift_f0`.
`CauchyKowalevskiShiftBound`: `ck_shift_f_bound` (`|(f̃_j)_β| (s_0 / 2)^|β| ≤ 2 M`,
`s_0 = r / (2 (N + 1) (1 + M))`, by `mps_subst_coef_le` at `(s_0, …, s_0)` and
`mps_abs_cv`), `ck_shift_f_sum` (`mps_subst_sum` at `θ = 1 / 2`, then uniqueness of the
sum). `CauchyKowalevskiZero.cauchy_kowalevski_zero_bounded` and
`CauchyKowalevskiRadius.cauchy_kowalevski_zero_radius_bounded` export the coefficient bound
at `ε` that `cauchy_kowalevski_unique` needs. `PDE/CauchyKowalevskiGeneral`:
`ck_lift_small` (from `ck_unique_inner_small` and `mps_majorises_sum_le`: near `0` every
argument of `f̃_j` is at most `s_0 / 2`), `ck_lift_eq`, and `cauchy_kowalevski`, which
states the radius as an existential `ε`. For (e) and (h1): `cauchy_kowalevski` takes
`σ` an equivalence and `|(f_j)_β| r^|β| ≤ M`, with no condition on `f_j (0)`.

**(e) landed** on 2026-11-21 as `PDE/CauchyKowalevskiOde`: `cauchy_kowalevski` and
`cauchy_kowalevski_unique` at `n' = 0`, for `σ : Fin N ≃ ck_slot 0 m` and `f_j` the
coefficients at `(0, e)`, with `u_j − e_j` the unknown. One variable is `Fin 1`:
`ck_ode_D` (`Σ |x_i| = |x_n|`), `ck_ode_of_rpartial` and `ck_ode_rpartial_of` (`rpartial`
in `Fin 1` is `derivable_pt_lim`, by `derivable_unshift` and `derivable_pt_lim_shift`).
The solution's series is stated as a family over `Fin 1 -> nat`, not as `nat -> R`.

**(h1) split and (h1a) landed** on 2026-11-21. The map splits (h1) into (h1a) (Warnick's
quasilinear form), (h1b) (general data at one point) and (h1c) (higher order, Corollaries 16
and 20 at one point); (h2) now needs (h1c). (h1a): `Analysis/MultiMultBound`:
`mps_sum_sum_fin`, `mps_mult_bound` (`|(a · b)_γ| (r / (2 (n + 1)))^|γ| ≤ (2 A) (2 B)`, by
`mps_abs_cv`, `mps_mult_abs_cv` and `mps_coef_bound` at a constant point), and
`sum_fin_abs_scale_le`. `CauchyKowalevskiGeneral.cauchy_kowalevski_small` adds to
`cauchy_kowalevski` that every argument of `f_j` is at most a given `η` on the diamond
(`ck_lift_arg_le`); (h1b) and (h1c) will need it too, to evaluate their data's series at
those arguments. `PDE/CauchyKowalevskiQuasilinear`: `ck_ql_f`
(`Σ_{i,l} mconv (b_i^{jl}) (mvar (σ⁻¹ (ck_p i l))) + c^j`), `ck_ql_f_bound` (at
`s = r / (2 (N + 1))`), `ck_ql_f_sum`, and `cauchy_kowalevski_quasilinear`, at `η = s`.
`b` and `c` are families in all `N` arguments; Warnick's case uses only the `u` and `x'`
slots.

**(h1b) split and (h1b1) landed** on 2026-11-21. The map splits (h1b) into (h1b1) (the
right sides) and (h1b2) (the theorem); (h1c) now needs (h1b2). `PDE/CauchyKowalevskiLift`:
`mps_lift e a = a ∘ (y_(e 1), …, y_(e n))` for a map of variables `e`, with
`mps_lift_const`, `mps_lift_majorises`, `mps_lift_sum` (where `|x_j| ≤ s / 2` and a
majorant converges at `(s, …, s)`, the sum at `x` is `a`'s at `x ∘ e`) and
`mps_lift_coef_le`. `PDE/CauchyKowalevskiData`: for data `d_t` in `n` variables, one per
slot, `ck_data_T` (`T_t = y_t + mps_lift e (d_t)`), `ck_data_major`, `ck_data_f`
(`f_j ∘ T`), and `ck_data_f_bounded`: if `d_t` has no constant term,
`|(f_j)_β| r^|β| ≤ M` and `|(d_t)_β| r_d^|β| ≤ M_d`, some `s > 0` has
`|(g_j)_β| s^|β| ≤ 2 M`, and for `|x_i| ≤ s` the series of `g_j` sums at `x` to `f_j`'s at
`(x_t + d_t (x ∘ e))_t`. `MultiMultBound.mps_abs_cv_half` (absolute sum at most `2 M` where
`2 Σ |x_i| ≤ r`) serves both. For (h1b2): take `e i = σ⁻¹ (ck_z (inl i))`, `d_t` equal to
`ψ_k − ψ_k (0)` at `u_k`, `∂_i ψ_k − ∂_i ψ_k (0)` at `p_ik` (`mps_deriv`, bounded by
`MultiPartial.mps_deriv_coef_bound`) and `0` at the `z` slots, and `f_j` expanded at
`(0, ψ (0), ∂' ψ (0))`; apply `cauchy_kowalevski_small` to `g_j` with `η ≤ s`, so that its
arguments `y` have `|y_t| ≤ s`; then `u = w + ψ (x')`, with the partials of `ψ (x')` from
`MultiPartial.mps_partial` along the line `x + t e_(inl i)`, whose `x'` part is
`x' + t e_i`.

**(h1b2) landed** on 2026-11-21. `CauchyKowalevskiData.ck_data_f_bounded` gained a fourth
clause, `2 Σ |x_t + D_t| ≤ r` where `|x_i| ≤ s` and the `d_t` sum to `D_t` at `x ∘ e`: the
third clause only goes from a sum of `f_j` at `T (x)` to one of `g_j`, so the converse
direction needs `f_j` to converge at `T (x)`, and then uniqueness of the sum.
`Analysis/MultiConstTerm`: `mps_nc a = a − a_0 · 1` (`mps_nc_low`, `mps_nc_bound`,
`mps_nc_sum`), `mps_sum_zero_fam`, and `rpartial_restrict_inl`, `rpartial_restrict_inr`
(the partials of `x ↦ F (x')` on `Fin (S n)`). `PDE/CauchyKowalevskiInitial`: `ck_init_d`
(the data; `mps_deriv` bounded at `r / 2` by `M / (r − r / 2)`), `ck_init_D` (their sums,
`series_value`s), and `cauchy_kowalevski_initial`: with `ε` at most `r / 2`, so that the
series of `∂_i ψ` converges at `x'`, `U_j = w_j + ψ_j (x')`, and `f_j` is the expansion at
`(0, ψ (0), ∂' ψ (0))`, read as `∂_i ψ_k (0) = (mps_deriv i ψ_k)_0`. For (h1c): reduce
order `k` to order 1 by new unknowns for the derivatives of order `< k`, and apply
`cauchy_kowalevski_initial` to the first-order system.

**(h1c) split and (h1c1) landed** on 2026-11-21. The map splits (h1c) into (h1c1)
(Corollary 16, ordinary equations) and (h1c2) (Corollary 20 at one point); (h2) now needs
(h1c2). `PDE/CauchyKowalevskiOdeHigher`: the order of `u_i` is `S (q i)`; the unknowns
`u_i^(k)`, `k ≤ q i`, are indexed by `{i : Fin m & Fin (S (q i))}` and numbered by
`τ : Fin m' ≃` that type, with `fin_incl k` and `fsucc k` (from `Hierarchy/Fin`) for `k` and
`k + 1`, and `fin_last` for `q i`. `ck_ode_hi_f`: `f_i` at the last unknown, else
`mvar (σ⁻¹ (ck_u (τ⁻¹ (i, k + 1)))) + e_(i,k+1) · mone`, the constant because
`cauchy_kowalevski_ode` evaluates right sides at `u − e`; bounded by
`M + r + Σ_a |e (τ a)|` (`mvar_bound`, `mone_scal_bound`, `Rabs_le_sum_fin_abs`).
`cauchy_kowalevski_ode_higher` reads off `u_(i,k)' = u_(i,k+1)` by uniqueness of the sum
(`infinite_sum_unique`), and `cauchy_kowalevski_ode_higher_unique` applies
`cauchy_kowalevski_ode_unique` with `du'` defined by a match on `τ a`. Gantumur prints (39)
as `u_i^(k) (0) = e_(j,k)`; the `j` is `i`. For (h1c2): the unknowns `u_(α,i)`, `|α| ≤ q_i − 1`,
need an index type of bounded multi-indices, and the solution of the first-order system
has `u_(α,i) = ∂^α u_i` only after an argument the notes do not give: (56)–(57) fix the
`∂_n` derivatives, and the spatial ones, `∂_ℓ u_(α,i) = u_(α+e_ℓ,i)`, need a uniqueness
argument for the differences.

(h1c2) was split on 2026-11-21 into (h1c2a), (h1c2b) and (h1c2c). (h1c2a), as built in
`PDE/CauchyKowalevskiHigher`: the order of `u_i` is `S (q i)`, so the unknowns are
`ck_hi_ix n' q`, triples `(i, (α', k))` with `|α'| + k ≤ q i`, `k` the `∂_n` index, numbered by
`τ : Fin m' ≃ ck_hi_ix n' q`. `ck_hi_f` matches on `dec (k = q i)` ((55): `f_i`), then on
`dec (|α'| + k < q i)` ((56): the `u` slot of `(α', k + 1)` plus `ψ` of it at `0`), then on
`MultiIndexStep.mlast_nz α'` ((57): the `p_ℓ` slot of `(mdec ℓ α', k + 1)` plus `∂_ℓ ψ` of it
at `0`); the proofs inside `ck_hi_ix` are propositions, so `ck_hi_f_at_top`, `_at_low` and
`_at_mid` restate each branch for any proof by `path_ishprop`. The data `ψ_x` are free
families with `|(ψ_x)_β| r^|β| ≤ M`; `|ψ_x (0)| ≤ M` and `|∂_ℓ ψ_x (0)| ≤ M / (r − r/2)`
(`mps_deriv_coef_bound`) give `ck_hi_f_bound` with `M + r + M + M / (r − r/2)`, and
`cauchy_kowalevski_higher_system` applies `cauchy_kowalevski_initial` and reads (55)–(57) off
by `infinite_sum_unique`, as `cauchy_kowalevski_ode_higher` does. For (h1c2b): the data of
(54) are `ψ_(α,i) = ∂'^(α') ψ_(i,k)` for `x = (i, (α', k))`, with a common bound for these
derivatives of the given families at a smaller radius. For (h1c2c): (55)–(57) give the `∂_n`
derivatives of every `U_x`; the spatial ones, `∂_ℓ U_(i,(α',k)) = U_(i,(α' + e_ℓ,k))` for
`|α'| + k < q i`, are what the uniqueness argument must supply.
(h1c2b), as built: `MultiDerivIter.mps_dmulti γ a` takes `|γ|` termwise derivatives, one
unit at a time from `mlast_nz γ`, through a fuelled `mps_dmulti_fuel`; the radii halve
(`mps_rad`) and the bounds grow, `M_(d+1) = M_d + M_d / (ρ_d − ρ_d/2)` (`mps_bd`), the added
`M_d` making them increasing so that one pair `(ρ_Q, M_Q)` serves every `|γ| ≤ Q`.
`CauchyKowalevskiHigherData.ck_hi_data ψ (i, (α', k)) = mps_dmulti α' (ψ i k)`, and
`ck_hi_data_hyps`, for `q i ≤ Q`, gives the hypotheses of `cauchy_kowalevski_higher_system`
at `(ρ_Q, M_Q)`. For (h1c2c), `Q` can be any bound on the orders, and the sum of
`mps_dmulti α' a` is the `α'`-th partial derivative of the sum of `a` by `mps_partial`, once
for each unit.

(h1c2c) was split on 2026-11-25 into (h1c2c1), (h1c2c2) and (h1c2c3), for an argument on
coefficients rather than on functions. (h1c2c1), as built: `MultiDerivComm.minc l α` is
`α + e_l`; `mps_deriv_minc` reads `∂_i a (α) = (α_i + 1) a (α + e_i)`, all by recursion on
`n` with `fin_snoc` and no arithmetic; `mps_deriv_comm` follows, and `mps_dmulti_step` lets
the first unit of `∂^γ` be any `l` with `γ_l > 0` (induction on the fuel, the two orders
meeting at `∂_l ∂_(l0)` of `γ − e_l − e_(l0)`). `ck_hi_data_step` is the compatibility
`∂_ℓ ψ_(i,(α',k)) = ψ_(i,(α' + e_ℓ,k))`. (h1c2c2), as built: `CauchyKowalevskiGeneral.cauchy_kowalevski_coef_bound` takes the
bound on the formal solution out of `cauchy_kowalevski_small`'s proof, and
`CauchyKowalevskiInitial.ck_init_coef_bound` gives it for the system with data.
`MultiZeroExt.mps_zext` places a family at `β_n = 0`. `CauchyKowalevskiHigherCoef.ck_hi_coef x` is
the formal family plus the extended `ψ_x`, bounded by `ck_hi_coef_bound` at some `(ρ, K)`; its
section `Coef` takes `U`, `P`, `ε` and the six clauses of `cauchy_kowalevski_higher_system`
as hypotheses, and on `D y < min ε (ρ/2)` gives `U_x` and `P_x j` as sums
(`ck_hi_coef_sum`, `ck_hi_coef_partial`, the latter by `mps_partial` and
`uniqueness_limite`), then `ck_hi_coef_low` (56), `ck_hi_coef_mid` (57) and
`ck_hi_coef_init` (`c_x (β', 0) = ψ_x β'`) by `mps_unique`. (h1c2c3), as built in `PDE/CauchyKowalevskiHigherSolve`: the section `Spatial` takes the
data's compatibility as a hypothesis `hψ` (given by `ck_hi_data_step`) and proves
`∂_ℓ c_(i,(α',k)) (β', t) = c_(i,(α'+e_ℓ,k)) (β', t)` by induction on `t`, for all `i`,
`α'`, `k`, `ℓ`, `β'` at once. `mps_deriv (S n') (inl ℓ) a (fin_snoc β' t)` is
convertibly `mps_deriv n' ℓ (fun γ => a (fin_snoc γ t)) β'`, and
`mps_deriv (S n') (inr tt) a (fin_snoc β' t)` is `INR (S t) * a (fin_snoc β' (S t))`, so the
step multiplies by `INR (S t)` (`Rmult_eq_reg_l`, `INR_S_pos`) and commutes `∂_ℓ` past
`∂_n`. At `t = 0` it is `hψ` through `ck_hi_coef_init`. When `|α' + e_ℓ| + k < q i`, (56)
and the hypothesis close it; when it is `= q i`, (57) at `ℓ' = mlast_nz (α' + e_ℓ)`, which
is `inl ℓ'` since `|α' + e_ℓ| > 0`: if `ℓ' = ℓ`, `mdec_minc`; otherwise `α' = ζ + e_ℓ'`
(`minc_mdec`), `mdec ℓ' (α' + e_ℓ) = ζ + e_ℓ` (`MultiDerivComm.mdec_minc_ne`), and the
hypothesis at `ζ` along `ℓ'` and `ℓ` with `mps_deriv_comm`. Proofs of the bound inside
the index are replaced by `ck_hi_coef_ix` (`path_ishprop`). `ck_hi_spatial` reads it on
functions by `infinite_sum_unique`, and `cauchy_kowalevski_higher` assembles Corollary 20
at one point on `D y < min ε (ρ/2)`.

(h2) was split on 2026-11-25 into (h2a), (h2b) and (h2c). (h2a), as built in
`PDE/CauchyKowalevskiInitialUnique`: `ck_init_unique` runs the change of unknown of
`cauchy_kowalevski_initial` backwards. `w = v − mps_zext ψ` is bounded at
`t' = min t (r/2)`, sums to `U − Ψ (x')`, has partials `P − Ψ'` (`derivable_pt_lim_minus`,
`rpartial_restrict_inl`, `_inr`) and zero data; `ck_unique_inner_small` needs no equation,
so it makes the arguments of the `w`-problem at most the `s` of `ck_data_f_bounded` on a
diamond `D x < c`, where that lemma's third clause turns the equation for `f` into the
equation for `f ∘ T`; then `cauchy_kowalevski_unique`. For (h2b): a solution in the form
of `cauchy_kowalevski_higher` gives one of (55)–(57), (57) from the spatial identities and
commuting `∂_n` with `∂_ℓ` on coefficients, so (h2a) for the system of
`cauchy_kowalevski_higher_system` applies. (h2b), as built in
`PDE/CauchyKowalevskiHigherUnique`: `ck_unique_deriv_sum` (through `τ`) makes `P_x j` the sum
of `∂_j v_x` on `D y < t/2`; `mps_unique` turns (56) and the spatial identity into
`ck_hu_low` and `ck_hu_spatial` on coefficients, and `ck_hu_mid` is (57) on coefficients
at `ζ = α' − e_ℓ` (`minc_mdec`, `mps_deriv_comm`); `ck_hu_slot` checks each right side of
`ck_hi_f` by cases on `k = q i` and `|α'| + k + 1 ≤ q i`, and `ck_init_unique` at radius
`t/2` and the constants of `ck_hi_coef_bound` gives `ck_hi_unique`.
(h2c) was split on 2026-11-25 into (h2c1), (h2c2) and (h2c3). (h2c1), as built in
`PDE/CauchyKowalevskiHigherFun`: `F_i` is given with `hF`, the third clause of
`expansion_at (F i) w_0 (f i) r`, `w_0` the initial values `ck_arg 0 (Ψ (0)) (∂' Ψ (0))`;
`ck_hi_arg_split` writes the arguments of `F_i` as `w_0` plus those of `f_i`. Near `0` the
latter are at most `r / (2 (N + 1))` in each slot, so their sum is below `r`
(`ck_unique_point_lt`): `ck_iu_small` writes each slot as the sum of `ck_inner σ w` (bounded
by `ck_unique_inner_small`) plus `ck_init_D`, the sum of `ck_init_d`, which has no constant
term, and `ck_sum_small` bounds such sums uniformly (`mps_abs_cv_half`,
`mps_sum_scale_le`, `mps_majorises_sum_le`). For (h2c2): translate `(ζ, 0)` to `0`, expand
`ψ_(i,k)` at `ζ` and `F_i` at the translated `w_0` (`real_analytic_at` is merely
inhabited, so the statement is too); a solution near `(ζ, 0)` re-expanded at a nearby
`(ζ'', 0)` (`expansion_at_recentre`) satisfies the hypotheses of `ck_hi_unique_fun` there.
(h2c2) was split on 2026-11-25 into (h2c2a), (h2c2b) and (h2c2c). (h2c2a), as built in
`PDE/CauchyKowalevskiHigherAt`: the data are families at `ζ`, the initial point is
`ck_at_point ζ = (ζ, 0)`, and `F_i` is expanded at the initial values there; the shifted
`F_i (w + (ζ, 0, 0))` (in the variable slots only) has the expansion `f_i` at the initial
values at `0` (`ck_at_shift_expansion`), so `cauchy_kowalevski_higher_fun` and
`ck_hi_unique_fun` apply to the unknowns translated by `(ζ, 0)`; `rpartial_shift` moves
partials along the translation (`y - c` is `y + - c` syntactically). (h2c2b), as built in
`PDE/CauchyKowalevskiDerivAgree` (in `PDE/` for `mps_sum_fun` and `rpartial_shift`): if
`a` at `p` and `b` at `p'` expand one function, `mps_dmulti_sum_agree` gives
`Σ ∂^γ a (x - p) = Σ ∂^γ b (x - p')` where both diamonds of radius `mps_rad r |γ|`,
`mps_rad r' |γ|` meet, by induction on the fuel of `mps_dmulti_fuel` (bounded by
`mps_dmulti_fuel_bound`); each step (`mps_deriv_sum_agree`) takes sum functions by
`mps_sum_fun`, partials by `mps_partial` at half the radius, and compares them on the
line `x + t e_l` (`sum_fin_abs_line_le`, `rpartial_line_unique`). For (h2c2c): the data at `ζ''` are any expansions of the data functions
there; `h0` at `ζ''` follows from (h2c2b) for `∂^(α') ψ_(i,k)`, the solution's families
recentred at `(ζ'' − ζ, 0)` by `mps_recentre_cv`, and then `ck_hi_unique_at` at `ζ''`. (h2c2c), as built in
`PDE/CauchyKowalevskiReExpand`: the old point is `p`, the new one `ζ`; the solution is
any `U`, `P` near `(p, 0)` whose unknowns are sums of families `w_x` bounded by `K` at `ρ`
(so `ck_hi_coef` at `p` with `ck_hi_coef_bound` qualifies), and the data `ψ0` at `p` and
`ψ` at `ζ` expand functions `φ_(i,k)`. For `Σ_l |ζ_l − p_l| < min ρ (mps_rad r0 Q)`,
`ck_hi_reexpand` gives `t > 0` with `U_x` the sum of `ck_hi_coef` at `ζ` on the diamond
of radius `t` at `(ζ, 0)`. The index `x` is finite (`|α'| ≤ q_i ≤ Q`), so one radius
`mps_rad r Q` serves every `∂^(α') ψ` (`mps_dmulti_bound`); the recentred families get
one bound for all `x` from `mps_recentre_bound_const`.
(h2c3) was split on 2026-11-25 into (h2c3a) and (h2c3b). (h2c3a), as built in
`PDE/CauchyKowalevskiLocalAgree`: two solutions in the form of `ck_hi_reexpand`'s context,
near `(p, 0)` with radius `ρ0 = min ρ (mps_rad r0 Q)` and near `(p', 0)` with `ρ1`, and a
hypothesis `hdat` that at each `ζ` with `Σ |ζ − p| < ρ0` and `Σ |ζ − p'| < ρ1` data and
right sides merely expand. For `y` in both diamonds, its projection `(y_inl, 0)` is in both
(`ck_la_proj`), where `ck_hi_reexpand` makes both solutions the sums of `ck_hi_coef`; the
intersection is convex (`sum_fin_abs_segment_le`) and `U_x + (−1) U'_x` real analytic on it
(`real_analytic_at_of_sum`, `expansion_at_scal` in `Analysis/RealAnalyticCentre`), so
`analytic_identity_convex` gives `U_x y = U'_x y` (`ck_hi_local_agree`). This replaces the
source's point `ζ''` of `B_ζ ∩ B_ζ' ∩ (Ω × {0})` by the projection of `y`. For (h2c3b):
from `real_analytic_on Ω ψ_(i,k)` and `F_i` real analytic, get at each `ζ ∈ Ω` (merely)
bounded families, `cauchy_kowalevski_higher_at` and `ck_hi_coef_bound` (for `hwK`); the
glued value at `y` is the unique `L` with merely a local solution at some `ζ` whose diamond
holds `y` and gives `L`, a proposition by `ck_hi_local_agree`; `hdat` needs the diamonds'
projections inside `Ω`, so shrink each radius below the distance from `ζ` to the outside
of `Ω`.

**Faults in the source.**

- Hunter, Theorem 3.63 (p. 80), reads: for `f ∈ L¹_loc (a, b)`, `f ∈ AC [a, b]`
  if and only if `f` is weakly differentiable in `(a, b)` and
  `f' ∈ L¹ (a, b)`. As a statement about a function it is false: the indicator
  of the point `(a + b) / 2` is zero almost everywhere, so it is weakly
  differentiable with derivative `0`, and it is not continuous. The intended
  statement is that `f` agrees almost everywhere with an absolutely continuous
  function. Checked by that example against Definition 3.56 (p. 78).
  `weak_deriv_iff` above is the corrected form, for `L²`.
- H–N, p. 266, proof of Lemma 10.24: the first integral on the right of the
  exchanged double integral has inner lower limit `a`,
  `∫₀ˣ (∫ₐᵗ h (y) dy) u' (t) dt`. It should be `0`: the region is
  `0 ≤ y ≤ t ≤ x`, and the lemma's kernel (p. 265) is `∫₀^y h (t) dt` for
  `0 ≤ y ≤ x`. Checked by redoing the exchange. The route above does not use
  this lemma.

**Checked against.** Hunter, pp. 47, 49, 58–59, 78–80, 97–99 (rendered
pages); H&N, pp. 264–266 (rendered pages); van Neerven, pp. 379, 388, 411
(rendered pages). Not read: Evans, sections 5.2.1, 5.2.2, 5.6.1. The Quince
declarations named were found by `git grep` at `1fdfd005`; nothing was
typechecked.

## The Dirichlet problem on an interval

Blocked only on row 1, sub-nodes (a)–(d). The other "need" is present:
`Topology/LaxMilgram.lax_milgram` and `Topology/Riesz.riesz`. No statement of
this row exists in Quince.

**Statements.**

1. The problem and its weak form. Hunter, (4.1)–(4.2) (p. 91): `−Δu = f` in
   `Ω`, `u = 0` on `∂Ω`. Definition 4.2, (4.4) (p. 92): for `f ∈ H⁻¹ (Ω)`, `u`
   is a weak solution if `u ∈ H¹₀ (Ω)` and
   `∫_Ω Du · Dφ dx = ⟨f, φ⟩` for all `φ ∈ H¹₀ (Ω)`. An `f ∈ L² (Ω)` acts by
   `⟨F_f, v⟩ = ∫_Ω f v dx` (p. 92). Van Neerven, Definition 11.42 (p. 410),
   tests against `φ ∈ C_c^∞ (D)` instead. On `(0, 1)`:
   `∫₀¹ u' v' dx = ∫₀¹ f v dx` for all `v ∈ H¹₀ (0, 1)`.
2. Existence and uniqueness. Hunter, Theorem 4.11 (p. 99): for `Ω` bounded in
   some direction and `f ∈ H⁻¹ (Ω)` there is a unique weak solution
   `u ∈ H¹₀ (Ω)` of `−Δu = f`; the proof is the Riesz representation theorem
   on `H¹₀` with the inner product (4.12). Van Neerven, Theorem 11.44 (p. 412):
   for bounded `D` and `f ∈ L² (D)` there is a unique weak solution
   `u ∈ H¹₀ (D)`, and a `C ≥ 0` independent of `f` with
   `‖u‖_{H¹₀ (D)} ≤ C ‖f‖₂`, where his `H¹₀` norm is `‖∇u‖₂` (pp. 411–412).
3. Lax–Milgram. Hunter, Theorem 4.20 (p. 103): for a Hilbert space `H` and a
   bilinear form `a` with constants `C₁, C₂ > 0` such that
   `C₁ ‖u‖² ≤ a (u, u)` and `|a (u, v)| ≤ C₂ ‖u‖ ‖v‖` for all `u, v`, every
   bounded linear functional `f` has a unique `u` with `⟨f, v⟩ = a (u, v)` for
   all `v`. He gives no proof. Van Neerven, Theorem 11.61 (pp. 425–426), adds
   `‖A⁻¹‖ ≤ α⁻¹`. Clément and Martin, Theorem 198 (p. 56), adds
   `‖u‖_H ≤ (1 / α) ‖f‖_{H'}` (123), and proves it by the contraction that
   `Topology/LaxMilgram` uses.
4. A non-symmetric problem. Hunter, (4.16)–(4.20) (pp. 101–102): for
   `Lu = − Σ ∂_i (a_ij ∂_j u) + Σ ∂_i (b_i u) + c u` (4.16) with
   `a_ij, b_i, c ∈ L^∞ (Ω)`, `a_ij = a_ji` (4.17) and
   `Σ a_ij (x) ξ_i ξ_j ≥ θ |ξ|²` for almost every `x` and every `ξ` (4.18),
   the form (4.20) is
   `a (u, v) = ∫_Ω {Σ a_ij ∂_i u ∂_j v − Σ b_i u ∂_i v + c u v} dx`. Theorem
   4.21, (4.23)–(4.24) (p. 103): `C₁ ‖u‖²_{H¹₀} ≤ a (u, u) + γ ‖u‖²_{L²}` and
   `|a (u, v)| ≤ C₂ ‖u‖_{H¹₀} ‖v‖_{H¹₀}`. Theorem 4.22 (p. 105): for `μ ≥ γ`
   there is a unique weak solution of `Lu + μu = f` (see "Faults in the
   source"). Van Neerven, Theorem 11.64 (p. 428), is the symmetric
   Sturm–Liouville case `− div (a ∇u) + q u = f` with bounded measurable
   `a`, `q`, by Lax–Milgram.
   **This hint's special case, not stated in a source in this form:** on
   `(0, 1)`, for `a`, `b`, `c` continuous on `[0, 1]` with `a ≥ θ > 0`,
   `c ≥ 0` and `sup |b| < θ`, the form
   `∫₀¹ (a u' v' − b u v' + c u v) dx` is bounded and coercive on `H¹₀` with
   the Dirichlet norm, with constant `θ − sup |b|`, so `Lu = f` has a unique
   weak solution for every `f ∈ L²`. This is the conclusion of Hunter's Theorem
   4.22 for `μ = 0` in one dimension; the hypothesis `sup |b| < θ` and the
   Poincaré inequality `‖u‖ ≤ ‖u'‖` replace his condition `μ ≥ γ`. The
   coefficients are continuous, not `L^∞`, because Quince has no
   multiplication by a bounded measurable function on `L²` classes.
5. Regularity. In one dimension the sources integrate the equation directly.
   Van Neerven, p. 410: for `d = 1` and `D = (a, b)` one integrates twice and
   fixes the two constants by `u (a) = u (b) = 0`, arriving at
   `u (x) = ∫ₐᵇ k (x, y) f (y) dy` with, p. 411,
   `k (x, y) = (b − y) (x − a) / (b − a)` for `x ≤ y` and
   `(b − x) (y − a) / (b − a)` for `y ≤ x`. His Problem 11.19 (p. 432) asks,
   on `[0, 1]` with `k (x, y) = (1 − x) y` for `0 ≤ y ≤ x` and `(1 − y) x` for
   `x ≤ y ≤ 1`, that `u = T_k f` lies in `H¹₀ (0, 1)` and is a weak solution of
   `−u'' = f`, `u (0) = u (1) = 0`, for `f ∈ L² (0, 1)`. A classical solution,
   p. 410, is a `u ∈ C² (D) ∩ C (D̄)` with `−Δu = f` on `D` and `u = 0` on
   `∂D`, for `f ∈ C (D̄)`. H–N, p. 258: when the homogeneous problem has only
   the zero solution and the leading coefficient never vanishes, `Au = f`,
   `Bu = 0` has a unique solution `u ∈ C² ([0, 1])` for every
   `f ∈ C ([0, 1])`. The statements to prove, in this hint's form:
   - for `f ∈ L² (0, 1)` the weak solution has `u' = c − ∫₀ˣ f` in `L²`, with
     `c = ∫₀¹ (1 − t) f (t) dt`; so `u'` is in `H¹` with weak derivative `−f`
     (`u ∈ H²`);
   - for `f` continuous, `u` is twice differentiable with `u'' = −f`,
     `u (0) = u (1) = 0`, and `u (x) = ∫₀¹ k (x, y) f (y) dy`;
   - a classical solution is the weak solution.
   The general results, not for this row: Hunter, Theorem 4.27 (p. 112),
   interior `H²` regularity; van Neerven, Theorem 11.46 (p. 413).

Evans, from memory, not read: weak solutions are his section 6.1.2,
Lax–Milgram is Theorem 1 of section 6.2.1 (the locator `Topology/LaxMilgram`'s
header already gives), and regularity is section 6.3. Boldo, Clément, Faissole,
Martin and Mayero (CPP 2017), from memory, not read: a Coq proof of Lax–Milgram
over Coquelicot, following Clément and Martin's detailed proof, for a complete
subspace of a Hilbert space. Quince already has the theorem, so its shape is
no longer needed here.

**Route.**

1. The space. `V = H10` with `h10_dirichlet`, a Hilbert space by row 1 (c).
   The Dirichlet form of `−u'' = f` is this inner product.
2. The functional. For `f : L2I`, `F_f p = ⟨f, h1_class p⟩`. It is linear, and
   bounded by `‖f‖` for the Dirichlet norm, by `poincare_interval`.
3. Existence and uniqueness. `riesz` gives the unique `u` with
   `h10_dirichlet u p = F_f p` for all `p`: Hunter's proof of Theorem 4.11.
   The row's title asks for Lax–Milgram: `lax_milgram` applies with `a` the
   inner product, bound `1` (`isboundedform_inner`) and coercivity `1`
   (`iscoercive_inner`), and uniqueness is `lax_milgram_unique`. Since the
   form is symmetric the two agree; van Neerven says as much after Theorem
   11.61 (p. 426). Prove the estimate `‖u'‖ ≤ ‖f‖` by testing with `u`.
4. Regularity for `f ∈ L²`. Elements of `H10` are the `(0, h)` with
   `⟨h, 1⟩ = 0`, and `F_f (0, h) = ⟨f, lint_l2 h⟩ = − ⟨lint_l2 f, h⟩` by
   `lint_by_parts`, since `lint h 1 = 0`. So `u' + lint_l2 f` is orthogonal to
   every `h` orthogonal to `1`. Then it is a multiple of `1`: with
   `w = u' + lint_l2 f` and `m = ⟨w, 1⟩`, the vector `w − m · 1` is orthogonal
   to `1`, hence to `w`, hence to itself. This uses no projection theorem. So
   `u' = m · 1 − lint_l2 f`, and `⟨u', 1⟩ = 0` fixes
   `m = ⟨lint_l2 f, 1⟩ = ∫₀¹ (1 − t) f`.
5. Regularity for continuous `f`. Let `f` be the class of a `φ` continuous on
   `R`. With `P` the primitive of `φ` from `0`, the map
   `U x = m x − ∫₀ˣ P` is twice differentiable on `R` with `U' = m − P` and
   `U'' = −φ`, it agrees with `h1_fun u` on `[0, 1]`, and `U 0 = U 1 = 0`.
   The Green formula follows by one integration by parts.
6. Classical solutions are weak: for `U` twice differentiable with
   `U'' = −φ` continuous and `U 0 = U 1 = 0`, the class data `(0, [U'])` is in
   `H10` and satisfies the weak equation, by `RiemannInt_by_parts_continuous`
   against `h1_fun p` for `p` with a continuous derivative, then density. By
   uniqueness it is the solution of step 3.
7. The non-symmetric case (statement 4), where Lax–Milgram is needed. The
   multiplication `g ↦ a g` by a function continuous on `[0, 1]` is a bounded
   operator of `L2I` with norm at most `sup |a|`. The form is
   `⟨a u', v'⟩ − ⟨b u, v'⟩ + ⟨c u, v⟩`; boundedness from Cauchy–Schwarz and
   Poincaré, coercivity from `⟨a u', u'⟩ ≥ θ ‖u'‖²`, `⟨c u, u⟩ ≥ 0` and
   `|⟨b u, u'⟩| ≤ sup |b| ‖u‖ ‖u'‖ ≤ sup |b| ‖u'‖²`. Then `lax_milgram`.

**Lemmas in build order.** Proposed names; `u`, `p` range over `H10`.

Sub-node (a):

- `dirichlet_functional f p = ⟨f, h1_class p⟩`; `ismodulehom_dirichlet_functional`;
  `isbounded_dirichlet_functional`: `|F_f p| ≤ ‖f‖ · ‖h1_der p‖`.
- `IsWeakSolution f u`: `h10_dirichlet u p = dirichlet_functional f p` for all
  `p`.
- `dirichlet_weak_solution`: for every `f : L2I` there is a unique `u` with
  `IsWeakSolution f u` (as a contractible type, or an inhabitant and a
  uniqueness lemma, as `riesz` and `ishprop_representing` do).
- `dirichlet_weak_lax_milgram`: the same `u` from `lax_milgram`.
- `dirichlet_weak_bound`: `‖h1_der u‖ ≤ ‖f‖`.

Sub-node (b):

- `orthogonal_one_span`: if `⟨w, h⟩ = 0` for every `h` with
  `⟨h, l2i_one⟩ = 0`, then `w = ⟨w, l2i_one⟩ · l2i_one`.
- `dirichlet_weak_derivative`: if `IsWeakSolution f u` then
  `h1_der u = ⟨lint_l2 f, l2i_one⟩ · l2i_one − lint_l2 f`.
- `dirichlet_h2`: so `IsWeakDeriv (h1_der u) (− f)`.
- `dirichlet_classical`: for `φ` continuous on `R` and `IsWeakSolution [φ] u`,
  there is `U : R → R` with first derivative `U'` and second derivative `−φ`
  at every point, `U 0 = 0 = U 1`, and `U x = h1_fun u x` for `0 ≤ x ≤ 1`.
- `dirichlet_green`: `U x = ∫₀¹ k (x, y) φ (y) dy` for `0 ≤ x ≤ 1`, `k` as in
  van Neerven's Problem 11.19.
- `classical_is_weak`: step 6.

Sub-node (c):

- `mult_l2 a`: multiplication of a class by a function continuous on `R`;
  linear; `‖mult_l2 a g‖ ≤ M ‖g‖` when `|a| ≤ M` on `[0, 1]`;
  `⟨mult_l2 a g, g⟩ ≥ θ ‖g‖²` when `a ≥ θ` on `[0, 1]`.
- `elliptic_form a b c u p`; `isbilinear_elliptic_form`;
  `isboundedform_elliptic`; `iscoercive_elliptic` (constant `θ − sup |b|`,
  under `a ≥ θ > 0`, `c ≥ 0`, `|b| ≤ B < θ` on `[0, 1]`).
- `elliptic_weak_solution`: existence by `lax_milgram`, uniqueness by
  `lax_milgram_unique`.

**Already in Quince.**

- `Topology/LaxMilgram.lax_milgram`: in a section over `Funext`,
  `ExcludedMiddle`, `HasTrChoice 0 nat`, a Hilbert space `(V, ip)`, a bilinear
  `a` (`IsBilinear`), `m` with `IsBoundedForm ip a m` and `al` with
  `IsCoercive ip a al`: for a linear `f` (`IsModuleHom`) with `IsBounded ip f`
  it returns `{u : V & forall v, a u v = f v}`. It states no norm bound;
  `form_op` and `form_op_spec` give the operator of the form.
- `Topology/BilinearForm`: `IsBoundedForm` (`0 ≤ m` and
  `|a u v| ≤ m ‖u‖ ‖v‖`), `IsCoercive` (`0 < al` and `al · ip v v ≤ a v v`),
  `isbilinear_inner`, `isboundedform_inner`, `iscoercive_inner`,
  `isbounded_form_r`, `lax_milgram_unique`.
- `Topology/Riesz`: `riesz` (same hypotheses; returns
  `{z : V & forall x, f x = ip z x}`), `ishprop_representing`, `riesz_self`,
  `riesz_bound`.
- `Topology/LinearFunctional`: `IsBounded` (merely a constant),
  `ismodulehom_inner`, `isbounded_inner`, `inner_ext`.
- `Analysis/Primitive`: `primitive`, `derivable_pt_lim_primitive`;
  `Analysis/IntegrationRules.RiemannInt_by_parts_continuous`.
- From row 1: `H10`, `h10_dirichlet`, `poincare_interval`, `lint_by_parts`,
  `lint_riemann`, `IsWeakDeriv`.

Missing: the a priori bound of Lax–Milgram (Clément and Martin's (123)) is not
stated in Quince; this row proves its own bound directly. Multiplication
operators on `L²` classes are absent (`Measure/HolderLinf` bounds integrals,
not operators); sub-node (c) adds the continuous-coefficient case.

**Obstacles.**

- Classical hypotheses. Existence takes `ExcludedMiddle` and
  `HasTrChoice 0 nat` through `riesz` and `lax_milgram`. Uniqueness
  (`lax_milgram_unique`, `inner_ext`) takes neither, and neither do the
  regularity lemmas of sub-node (b) beyond the standing hypotheses of
  `Measure/`: they assume a weak solution and compute its derivative.
- A constructive existence proof is available here and worth a remark in the
  file: `dirichlet_weak_derivative` read backwards defines the solution,
  `u' = ⟨lint_l2 f, 1⟩ · 1 − lint_l2 f`, with no Riesz theorem and no choice.
  Stating `dirichlet_solution f` as that explicit element and proving
  `IsWeakSolution f (dirichlet_solution f)` gives existence under the
  hypotheses of `Measure/` only. Keep the Riesz and Lax–Milgram proofs too,
  since the row is about them.
- `lax_milgram` wants the inner product as an explicit argument; pass
  `h10_dirichlet`, not the restricted `h1_inner`.
- Second derivatives: state `U''` as "`U` has derivative `U'` and `U'` has
  derivative `−φ` at every point" (`derivable_pt_lim` twice); Quince's reals
  have no bundled `C²` class on an interval.
- The same universe traps as row 1 (`pitfalls.md`, Universes: measures and
  σ-algebras).

**Split.**

- (a) Weak solutions of `−u'' = f`: steps 1–3. Locators: Hunter, Definition
  4.2 (p. 92), Theorem 4.11 (p. 99), Theorem 4.20 (p. 103); van Neerven,
  Theorem 11.44 (p. 412).
  - (a) landed in `PDE/DirichletWeak` under the proposed names, with
    `dirichlet_functional_bound` (`|F_f u| ≤ ‖f‖ ‖u'‖`) and
    `dirichlet_weak_unique` for uniqueness. The map row was split into
    (a)–(c) as above. The explicit solution of "Obstacles" is left to
    (b), where `dirichlet_weak_derivative` computes it.
- (b) Regularity and the Green function: steps 4–6. Locators: van Neerven,
  pp. 410–411 and Problem 11.19 (p. 432); H–N, p. 258.
  - (b) landed in `PDE/DirichletRegular`, `PDE/DirichletGreen` and
    `PDE/DirichletClassical`. Departures: no `orthogonal_one_span`; the
    difference `d = u' − (m · 1 − ∫₀ˣ f)` is orthogonal to `1`, so to itself,
    inside `dirichlet_weak_derivative`. The explicit `dirichlet_solution` of
    "Obstacles" is there too, but deriving the formula from it by
    `dirichlet_weak_unique` fails with a universe inconsistency between the two
    statements. The Green formula holds for every `f ∈ L²`, with
    `k (x, y) = min (x, y) − x y`, whose class is `∫₀ʸ (χ_[0, x) − x)`: one
    `lint_by_parts`, no density. `dirichlet_classical` states the derivatives
    of `h1_fun u` on `(0, 1)` (van Neerven's `C² (D) ∩ C (D̄)`), with no `U`
    on `R`; `classical_is_weak` assumes `U`, `U'` differentiable on all of `R`.
- (c) A non-symmetric equation by Lax–Milgram: step 7. Locators: Hunter,
  (4.20) (p. 102), Theorems 4.21 and 4.22 (pp. 103, 105); van Neerven,
  Theorem 11.64 (p. 428).
  - (c) landed in `PDE/MultiplicationL2` and `PDE/DirichletElliptic`.
    `mult_l2 a` multiplies by `a (clamp 0 1 x)`, so `a` need only be continuous
    on `[0, 1]`; the product is in `L²` by `islp_dominated` under a merely known
    bound. The bounds `⟨a g, g⟩ ≥ θ ‖g‖²` and `‖a g‖ ≤ M ‖g‖` need no integral
    inequality beyond `integral_nonneg`: products compose as classes. Existence
    eliminates the merely known bounds of `a` and `c` into the solution type,
    a proposition by uniqueness. Van Neerven's Theorem 11.64 was not read.

**Faults in the source.**

- Hunter, Theorem 4.22 (p. 105), displays the Dirichlet problem as
  `Lu + μf = 0`, `u ∈ H¹₀ (Ω)`. It should be `Lu + μu = f`: the proof on the same page
  treats `a_μ (u, v) = a (u, v) + μ (u, v)_{L²}` and says that `u` is a weak
  solution of `Lu + μu = f`, and (4.19) (p. 102) is that problem. Checked by
  reading both.

**Checked against.** Hunter, pp. 91–92, 99, 101–103, 105, 112 (rendered
pages); van Neerven, pp. 410–412, 425–426, 428, 432 (rendered pages), p. 413
(page text); Clément and Martin, p. 56 (rendered pages), pp. 56–58 (page
text); H&N, p. 258 (rendered pages). Not read: Evans, sections 6.1.2, 6.2.1
Theorem 1, 6.3; Boldo et al., whole paper. The Quince declarations named
were found by `git grep` at `1fdfd005`; nothing was typechecked.

## The heat equation on an interval

**Which problem.** State the periodic problem first: `u_t = u_xx` for
`2π`-periodic `u (·, t)`, that is, the interval `[−π, π]` with periodic
boundary conditions. Three reasons. H&N section 7.3 treats exactly this
(a ring of length `2π`, p. 161). Stein and Shakarchi's chapter 4 treats
the heat equation on the circle (from memory, not read). And it needs
only what `theories/Fourier/` has: the real trigonometric system on
`circle_measure`, Bessel, Parseval. The Dirichlet problem on `[0, π]`
with sine series needs a sine system on a half period, which Quince
lacks; it is the last sub-node of the split and is obtained from the
periodic problem by odd extension.

**Statements.** H&N, section 7.3. H&N write complex series
`Σ_{n ∈ Z} f_n e^{inx}` with unnormalised coefficients `f_n`. Quince's
series are real (`trig n`, `fourier_coef`), so each statement is
followed by its form here. Write `ν n` for the frequency of `trig n`:
`ν 0 = 0`, `ν (2k + 1) = ν (2k + 2) = k + 1`. H&N's index `n` and
`−n` correspond to the two real functions of frequency `|n|`.

- The problem, (7.15), p. 161: `u_t = u_xx`, `u (x, 0) = f (x)`, with
  `f : T → R` and `T = R / (2πZ)` (p. 149).
- The energy identity, p. 161, two unnumbered displays after (7.15):
  for a smooth solution, `(u²)_t = (2 u u_x)_x − 2 u_x²`, hence
  `d/dt ∫_T u² (x, t) dx = −2 ∫_T |u_x (x, t)|² dx ≤ 0`, and so
  `‖u (·, t)‖ ≤ ‖f (·)‖` in the `L²` norm in `x`.
- The solution for a trigonometric polynomial, (7.16)–(7.19),
  pp. 161–162: for `f (x) = Σ_{n=−N}^{N} f_n e^{inx}`, the solution is
  `u (x, t) = Σ_{n=−N}^{N} f_n e^{−n²t} e^{inx}`, from
  `u̇_n + n² u_n = 0`, `u_n (0) = f_n` ((7.18) and the line after it).
- The solution for `f ∈ L² (T)`, (7.20), p. 162:
  `u (x, t) = Σ_{n=−∞}^{∞} f_n e^{−n²t} e^{inx}`, defined as `T (t) f`
  where `T (t)` is the bounded extension to `L² (T)` of the map on
  trigonometric polynomials; `‖T (t) f‖ ≤ ‖f‖` for `t ≥ 0` (display
  before, p. 162; see the fault noted below for its constants).
  Form here: `u (t, x) = Σ_n a n · exp (−(ν n)² t) · trig n x` with
  `a n = fourier_coef f n`, and
  `Σ_n (a n)² exp (−2 (ν n)² t) ≤ Σ_n (a n)² = ∫ f²`.
- The semigroup properties, p. 163, (a)–(c), stated there without
  proof: `T (0) = I`; `T (s) T (t) = T (s + t)` for `s, t ≥ 0`;
  `T (t) f → f` as `t → 0⁺` for each `f ∈ L² (T)`. Item (c) is the
  sense in which the solution attains `L²` data.
  Form here: for every `ε > 0` there is `δ > 0` with
  `‖u (t, ·) − f‖₂ < ε` for `0 < t < δ`.
- Smoothing, p. 163: for every `t > 0`, `u (·, t) ∈ C^∞ (T)`, and `u`
  has continuous partial derivatives in `x` and in `t` of all orders
  for `t > 0`. H&N prove it through `H^k (T)` and their Theorem 7.9
  (p. 160). The elementary statements that give the same are Lebl's
  Proposition 11.8.4 and 11.8.5 with the remark after them (p. 196): a
  Fourier series `Σ c_n e^{inx}` with `|c_n| ≤ C / |n|^α` for
  `n ≠ 0` converges absolutely and uniformly to a continuous function
  when `α > 1`, to a continuously differentiable one when `α > 2`, and
  to a `k` times continuously differentiable one when `α > k + 1`.
  The tools are Lebl's Theorem 11.2.4 (Weierstrass M-test, p. 146) and
  Theorem 11.2.14 (p. 149: if the `f_n` are continuously
  differentiable on a bounded interval `I`, `f_n'` converge uniformly
  to `g` and `f_n (c)` converges for some `c ∈ I`, then `f_n` converge
  uniformly to a continuously differentiable `f` with `f' = g`).
- Decay to the mean, p. 164:
  `sup_x |Σ_n f_n e^{−n²t} e^{inx} − ⟨u⟩| ≤ Σ_{n≠0} |f_n| e^{−n²t}`
  `≤ [Σ_{n≠0} |f_n|²]^{1/2} [2 Σ_{n=1}^{∞} e^{−2n²t}]^{1/2}`, with
  `⟨u⟩ = (1/2π) ∫_T f (x) dx`. Optional; see the fault below for the
  last step H&N add.
- Uniqueness. H&N do not state uniqueness; the energy identity above is
  its whole content, applied to the difference of two solutions.
  Hunter's PDE notes state uniqueness, for weak solutions of the
  Dirichlet problem on a bounded open set, by the same estimate with
  Gronwall's inequality (section 6.5.4, pp. 187–188).
  Form here (this hint's, not a source's): let `u` be `2π`-periodic in
  `x` for each `t ∈ (0, T)`, with `u_t`, `u_x`, `u_xx` existing on
  `(0, T) × R`, `u_t = u_xx`, and `u`, `u_t` jointly continuous there.
  If `∫_{−π}^{π} u (t, x)² dx → 0` as `t → 0⁺`, then `u = 0` on
  `(0, T) × R`.
- Uniform attainment of the data. No work read states it. Form here:
  if `Σ_n |a n|` converges, then `g (x) = Σ_n a n · trig n x` is
  continuous and
  `sup_x |u (t, x) − g (x)| ≤ (1/√π) Σ_n |a n| (1 − exp (−(ν n)² t))`,
  which tends to `0` as `t → 0⁺`; and if `f` is continuous and periodic
  with coefficients `a`, then `g = f`. Stein and Shakarchi prove uniform
  convergence for every continuous `f`, through the heat kernel as a
  good kernel (from memory, not read); that needs the kernel's
  positivity and is not proposed here.
- The Dirichlet problem, Hunter's PDE notes (6.2), p. 177, at `n = 1`,
  `Ω = (0, π)`, `f = 0`: `u_t = u_xx` on `(0, π)`, `u = 0` at
  `x = 0, π`, `u (x, 0) = g (x)`; and its energy identity, p. 178,
  unnumbered display: `(1/2) d/dt ∫_Ω u² dx + ∫_Ω |Du|² dx = ∫_Ω f u dx`.
  The sine-series solution `Σ_k b_k e^{−k²t} sin (k x)` is in no stored
  work read; it is the restriction of the periodic solution for the odd
  extension of `g`.

**Route.**

1. Frequencies. Define `ν` on the codes of `Fourier/TrigFunctions`:
   code `(k, true)` has frequency `k + 1`, code `(k, false)` has `k`.
   Each `trig n` is twice differentiable with
   `(trig n)'' = −(ν n)² · trig n`, and its first derivative is bounded
   by `ν n / √π`.
2. Weights. For `t₀ > 0` and `j : nat`,
   `(ν n)^{2j} exp (−(ν n)² t) ≤ 16 ((j + 1) / t₀)^{j+1} / (n + 1)²`
   for `n ≥ 1` and `t ≥ t₀`. This comes from
   `(y / (j + 1))^{j+1} ≤ exp y` at `y = (ν n)² t₀` and from
   `4 ν n ≥ n + 1`. So for a bounded sequence `a` every series
   `Σ_n a n (ν n)^i exp (−(ν n)² t) (trig n or its derivative)` with
   `i ≤ 2j` is dominated, for `t ≥ t₀`, by a multiple of `Σ 1 / (n+1)²`.
3. The classical solution. For bounded `a` define `u (t, x)` as the sum
   of `a n · exp (−(ν n)² t) · trig n x` for `t > 0`. By the M-test in
   `x` on any interval at fixed `t`, and in `t` on `[t₀, t₁]` at fixed
   `x`, and by the derivative of a uniform limit, `u` has `u_x`,
   `u_xx`, `u_t` given by the termwise series, and `u_t = u_xx` because
   the terms agree. `u (t, ·)` is periodic because each term is. Joint
   continuity of `u` and `u_t` on `t > 0` follows from a two-variable
   M-test (proposed lemma) or from bounded partial derivatives.
4. Coefficients of `u (t, ·)`. The partial sums are `trig_sum`s that
   converge uniformly, so the coefficient of `u (t, ·)` at `n` is
   `a n · exp (−(ν n)² t)`: integrate the uniform limit against
   `trig n` and use orthonormality.
5. `L²` data. For `f ∈ L²` of the circle take `a = fourier_coef f`,
   bounded by Bessel. Parseval for `f − u (t, ·)` gives
   `‖f − u (t, ·)‖₂² = Σ_n (a n)² (1 − exp (−(ν n)² t))²`. Split the
   sum at an index `N` past which `Σ (a n)²` is below `ε/2`; the first
   `N` terms tend to `0` with `t`. Parseval for `u (t, ·)` gives the
   contraction `‖u (t, ·)‖₂ ≤ ‖f‖₂`.
6. Energy. For `u` in the class of the uniqueness statement,
   `E (t) = ∫_{−π}^{π} u (t, x)² dx` has derivative
   `∫ 2 u u_t = ∫ 2 u u_xx = −2 ∫ u_x²`: differentiate under the
   integral, replace `u_t` by `u_xx`, integrate by parts, and cancel
   the boundary term by periodicity of `u` and `u_x`. So `E` is
   non-increasing on `(0, T)`. If `E (s) → 0` as `s → 0⁺`, then
   `E (t) ≤ 0`, so `E (t) = 0`, so `u (t, ·) = 0` on `[−π, π]` by
   continuity and everywhere by periodicity.
7. Well-posedness. The series solution of step 3 lies in the class of
   step 6, and two solutions that both attain `f` in `L²` differ by a
   solution whose energy tends to `0`.

**Lemmas in build order.** All proposed. `a : nat → R`; "bounded" means
`|a n| ≤ B` for all `n`.

- `trig_freq` (definition): `ν` as in step 1, on indices through
  `trig_half`. Test: `trig_freq 0 = 0`, `trig_freq 3 = 2`,
  `trig_freq 4 = 2`.
- `trig_freq_lower`: `n + 1 ≤ 4 · trig_freq n` for `n ≥ 1`.
- `derivable_pt_lim_trig`: `trig n` has a derivative `trig_deriv n x`
  at every `x`, with `|trig_deriv n x| ≤ trig_freq n / √π`.
- `trig_second_deriv`: `trig_deriv n` has derivative
  `−(trig_freq n)² · trig n x` at every `x`.
- `periodic_trig`: `trig n (x + 2π) = trig n x`.
- `heat_weight_bound`: step 2's inequality, for `t₀ > 0`, `t ≥ t₀`,
  `n ≥ 1`, every `j`.
- `heat_weight_summable`: for `t₀ > 0` and `j`, the series
  `Σ_n (trig_freq n)^{2j} exp (−(trig_freq n)² t₀)` converges.
- `heat_sol` (definition): for bounded `a` and `t > 0`, the sum of
  `a n · exp (−(trig_freq n)² t) · trig n x`, with `heat_sol_sum`
  stating that it is the `infinite_sum` of those terms. Define it
  totally (for example as the sum where it exists and `0` otherwise, or
  by taking the convergence proof from `sum_cv_compare`); say in the
  file which.
- `heat_sol_deriv_x`, `heat_sol_deriv_xx`, `heat_sol_deriv_t`: for
  `t > 0` the three partial derivatives exist and are the termwise
  sums.
- `heat_sol_equation`: `u_t (t, x) = u_xx (t, x)` for `t > 0`.
- `heat_sol_periodic`: `heat_sol a t` is `2π`-periodic for `t > 0`.
- `cont2_at_uniform_sum`: if each `g n` is jointly continuous at
  `(t₀, x₀)`, `|g n t x| ≤ M n` on a box around `(t₀, x₀)`, `Σ M n`
  converges and `g t x = Σ_n g n t x` on the box, then `g` is jointly
  continuous at `(t₀, x₀)`. Then `heat_sol_cont2`: `heat_sol a` and its
  `t`-derivative are jointly continuous at every `(t, x)` with `t > 0`.
- `fourier_coef_uniform_sum`: if `Σ_n |b n|` converges and
  `g x = Σ_n b n · trig n x`, then `g` is continuous and periodic and
  `fourier_coef g n = b n`.
- `heat_sol_coef`: `fourier_coef (heat_sol a t) n
  = a n · exp (−(trig_freq n)² t)` for `t > 0`.
- `heat_sol_contraction`: for `f ∈ L²` of the circle and
  `a = fourier_coef f`,
  `∫ (heat_sol a t)² ≤ ∫ f²` (integrals against `circle_measure`).
- `heat_sol_initial_l2`: for the same `f`, `a`: for every `ε > 0` there
  is `δ > 0` with `lp_norm circle_measure 2 (f − heat_sol a t) < ε` for
  `0 < t < δ`.
- `heat_sol_initial_uniform`: the uniform bound of the statements, for
  `Σ |a n|` convergent.
- `heat_energy_deriv`: step 6's derivative formula, for `u` with
  partial derivatives `ut`, `ux`, `uxx` given as functions.
- `heat_energy_decreasing`: `E (t₂) ≤ E (t₁)` for `0 < t₁ ≤ t₂ < T`.
- `heat_unique` (theorem): the uniqueness statement above.
- `heat_periodic_wellposed` (theorem): for `f ∈ L²` of the circle,
  `heat_sol (fourier_coef f)` is a classical periodic solution on
  `t > 0` that attains `f` in `L²`, and any other such solution equals
  it for `t > 0`.
- `heat_semigroup`: `heat_sol (fun n => a n · exp (−(trig_freq n)² s)) t
  = heat_sol a (s + t)` for `s ≥ 0`, `t > 0` (H&N (b), p. 163).

**Already in Quince.** The row's "needs section 26's Fourier series
(b)" is met: (b1), (b2), (b3) are present; (b4), the complex system, is
absent and not needed.

- `Fourier/TrigFunctions`: `trig_half`, `trig_code`, `trig`,
  `trig_sum`, `trig_bound` (`|trig n x| ≤ / sqrt pi`),
  `continuity_pt_trig`, `continuity_pt_trig_sum`. `trig n` is
  `/ sqrt pi * sin (INR (S k) * x)` for code `(k, true)` and
  `trig_norm k * cos (INR k * x)` for code `(k, false)`.
- `Fourier/CircleMeasure`: `circle_measure`,
  `integral_circle_continuous` (the integral of a continuous function
  is its `RiemannInt` over `[−π, π]`), `integrable_circle_continuous`.
- `Fourier/TrigSystem`: `trig_orthonormal`, `islp_circle_continuous`.
- `Fourier/RiemannLebesgue`: `fourier_coef f n
  = l2_inner circle_measure f (trig n)`, `bessel_trig`,
  `fourier_coef_square_summable`, `fourier_coef_minus`,
  `fourier_coef_l1_bound`.
- `Fourier/Parseval`: `trig_parseval` (`Σ (fourier_coef f n)²` sums to
  `l2_inner circle_measure f f`), `trig_parseval_inner`,
  `trig_complete`, `fourier_partial_l2`.
- `Fourier/Periodic`: `periodic`, `periodic_bounded`. `Fourier/Fejer`:
  `fejer` (uniform convergence of the Fejér means of a continuous
  periodic function), with `Analysis/Cesaro.cesaro`, identifies a
  uniformly convergent Fourier series of a continuous `f` with `f`.
- `Analysis/UniformConvergence`: `cvu`, `weierstrass_m`,
  `cvu_continuity`, `cvu_pointwise`. `cvu` is uniform convergence of
  functions of one variable on `[lo, hi]`.
- `Analysis/UniformDerivative`: `derivable_pt_lim_cvu` (the derivative
  of a limit when the derivatives converge uniformly; under
  `ExcludedMiddle`; at interior points).
- `Analysis/ExpPolyDecay`: `exp_ge_pow`
  (`pow (y / INR (S k)) (S k) ≤ exp y` for `0 ≤ y`).
  `Analysis/InverseSquares`: `inverse_squares_summable`.
  `Analysis/AbsoluteSeries`: `sum_cv_compare`, `sum_abs_le`,
  `infinite_sum_tail`.
- `Analysis/ExpDerivative`: `derivable_pt_lim_exp`,
  `derivable_pt_lim_exp_comp`. `Analysis/TrigDerivative`:
  `derivable_pt_lim_sin`, `derivable_pt_lim_cos`.
  `Analysis/ChainRule`: `derivable_pt_lim_comp`.
- For the energy argument: `Analysis/ParamDerivative.param_derivative`
  (differentiation under the integral; wants the integrand's
  `t`-derivative jointly continuous, `cont2_at`, along the segment),
  `Analysis/ParamContinuity`: `cont2_at`, `param_continuity`;
  `Analysis/JointContinuity`: `cont2_mult`, `cont2_comp`;
  `Analysis/IntegrationRules.RiemannInt_by_parts_continuous`;
  `Analysis/MeanValue.derive_increasing_interv` (monotone from the sign
  of the derivative); `Analysis/IntegralPositive.RiemannInt_nonneg_zero`
  (a continuous non-negative function with zero integral vanishes);
  `Analysis/IntegralUniform.RiemannInt_cvu`.

Missing, to be built by this node: the frequency of `trig n` and the
derivatives of `trig n` (no lemma differentiates `sin (c x)` or
`trig`); a two-variable M-test; the coefficients of a uniformly
convergent trigonometric series; everything named `heat_*`. No statement
of this row is present: `git grep` finds no `heat_` declaration, and no
other map section lists the heat equation.

**Obstacles.**

- Hypotheses. Every lemma that mentions `circle_measure` or
  `fourier_coef` carries the Fourier files' section hypotheses
  `Univalence`, `ExcludedMiddle` and `HasTrChoice 0 nat`. The series
  lemmas up to `heat_sol_cont2`, and the energy lemmas, need only
  `ExcludedMiddle` (`derivable_pt_lim_cvu`, `param_derivative`,
  integration by parts and the trigonometric derivatives take it). Keep
  the two groups in separate files so the classical solution and
  uniqueness do not inherit choice.
- The initial time. The series need not converge at `t = 0` for `L²`
  data, and `u` need not be continuous up to `t = 0`. State existence
  on `t > 0` with the data attained as a limit, and state uniqueness
  with the energy tending to `0`, not with `u (0, x) = 0`.
- `H&N` obtain `T (t)` on `L²` by extending a bounded operator
  (their Theorem 5.19). Do not follow that: defining `u` by the series
  for `t > 0` gives a function, where the extension gives only an `L²`
  class.
- Riemann and Lebesgue integrals. The energy uses `RiemannInt` over
  `[−π, π]` (where `param_derivative` and integration by parts live);
  Parseval uses `integral circle_measure`. `integral_circle_continuous`
  joins them for continuous integrands.
- `param_derivative` asks `Riemann_integrable (f t) c d` for every
  real `t`, while a solution lives on `0 < t < T`. Apply it to `u`
  with `t` clamped into a closed subinterval of `(0, T)`, or prove a
  local variant; the derivative at an interior `t₀` is the same.
- `cvu` has one variable. Joint continuity in `(t, x)` is not a `cvu`
  statement; hence `cont2_at_uniform_sum`.
- `heat_sol` as a total function: a sum that exists only for `t > 0`
  needs a convention at `t ≤ 0`; no lemma should depend on it.
- Pitfalls: `pitfalls.md`, "Universes: measures and σ-algebras"
  (section "Integrals and choice on `R`": `HasTrChoice 0 nat` in a
  section `Context` is rigid, give each lemma its own binder);
  "Universes: diagnosis and sections" (its entry on forcing
  `(mu := circle_measure)`); "Notations" (numerals: `INR`, `2%nat`).

**Split.**

1. (a) Trigonometric derivatives and the weights: `trig_freq` to
   `heat_weight_summable`. Locators: Lebl 11.8.4, 11.8.5, p. 196.
2. (b) The classical solution for bounded coefficients: `heat_sol` to
   `heat_sol_cont2`. H&N (7.15), p. 161; (7.20), p. 162; smoothing,
   p. 163; Lebl 11.2.14, p. 149.
3. (c) `L²` data: `fourier_coef_uniform_sum` to
   `heat_sol_initial_uniform`, and `heat_semigroup`. H&N p. 162
   (contraction), p. 163 (a)–(c).
4. (d) Energy and uniqueness: `heat_energy_deriv` to
   `heat_periodic_wellposed`. H&N p. 161; Hunter's PDE notes 6.5.4,
   pp. 187–188.
5. (e) Optional: smoothness of all orders in `x` and `t` (H&N p. 163;
   Lebl's remark, p. 196), and decay to the mean for `t ≥ t₀ > 0`
   (H&N p. 164, corrected as below).
6. (f) The Dirichlet problem on `[0, π]`: odd extension of `g ∈ L²
   (0, π)` to the circle, its cosine coefficients zero, the solution
   odd in `x` and so zero at `0` and `π`; uniqueness by the energy on
   `[0, π]`, where the boundary term vanishes by the boundary
   condition. Hunter's PDE notes (6.2), p. 177; p. 178. Needs a sine
   system on a half period or integrals of odd functions against
   `circle_measure`; neither exists (`Fourier/CircleReflect` has
   `integral_circle_reflect`, reflection of a periodic integrand, as a
   starting point).

Sub-nodes (a)–(e) and (f1) are present; (f2) is next.

**(a) landed** on 2026-11-21 as `Fourier/TrigDerivative` and
`PDE/HeatWeights`. Departures from the list above: `trig_freq` is a
`nat`, and its bounds are stated in `R` (`trig_freq_twice`:
`n ≤ 2ν ≤ n + 1`; `trig_freq_lower`: `INR (S n) ≤ 4 * INR ν` for
`0 < n`). The derivative is a definition, `trig_deriv`, with its bound
`trig_deriv_bound` (`≤ INR ν * / sqrt pi`) a lemma of its own;
`trig_second_deriv` gives `- pow (INR ν) 2 * trig n x`. `periodic_trig`
and `periodic_trig_deriv` use `Fourier/Periodic.periodic`. The weights
are written `pow (pow (INR ν) 2) j * exp (- (pow (INR ν) 2 * t))`, and
`heat_weight_bound`'s right side is
`16 * pow (INR (S j) / t0) (S j) * / (INR (S n) * INR (S n))`, the shape
of `inverse_squares_summable`; it rests on `heat_decay_pow`
(`s^{j+1} exp (−s t) ≤ ((j + 1)/t₀)^{j+1}` for `s ≥ 0`). (b) should
write `exp (− ν² t)` in the same form.

**(b) landed** on 2026-11-21 as `PDE/HeatSolution` and `PDE/HeatContinuity`, with
two general files, `Analysis/SeriesValue` and `Analysis/JointSeries`. Departures from
the list above: `heat_sol a t x` is `series_value (heat_term a t x)`, where
`series_value f` is the sum when the series converges and `0` otherwise (by `LEM` on
the proposition `{l & infinite_sum f l}`); it takes no bound and no `t > 0`, and
`heat_sol_sum` (for `|a n| ≤ B`, `t > 0`) gives the sum. The partial derivatives are
the series `heat_sol_x`, `heat_sol_xx`, `heat_sol_t` of the terms `heat_term_x`,
`heat_term_xx`, `heat_term_t`; `heat_sol_equation` (`heat_sol_t a t x = heat_sol_xx a t x`)
holds for every `t`, because the terms agree. All four series are dominated for
`t ≥ t₀` by `heat_dom B t₀ n = B exp (−ν² t₀) (1 + ν²)/√π` (`heat_term_bound` and its
three siblings; `heat_dom_summable`). The derivative in `t` is taken on `[t/2, t + 1]`.
`heat_sol_x_cont2` and `heat_sol_xx_cont2` came with `heat_sol_cont2` and
`heat_sol_t_cont2` at no cost. (c) should take `a = fourier_coef f`, bounded by Bessel,
and use `series_value_eq` to identify sums.

**(c) split and (c1) landed** on 2026-11-21. (c1) is `Fourier/UniformTrigSeries`
(`fourier_coef_trig_sum`: the coefficient `n` of `trig_sum b M` is `b n` for `n < M`
and `0` beyond; `trig_series b x = series_value (fun k => b k * trig k x)`, continuous
with coefficients `b` when `|b k| ≤ M k` and `Σ M` converges) and `PDE/HeatCoefficients`
(`heat_sol_coef`, `continuity_pt_heat_sol`, `fourier_coef_bounded`
(`|fourier_coef f n| ≤ 1 + ∫ f²`), `heat_sol_contraction` stated with `l2_inner`,
`heat_sol_shift` (termwise, every `s`, `t`) and `heat_semigroup` for `s > 0`). The
coefficient proof uses `fourier_coef_l1_bound` and `circle_const` on the uniform tail,
not `RiemannInt_cvu`. (c2) remains: `heat_sol_initial_l2` and `heat_sol_initial_uniform`
of the list above. For `heat_sol_initial_l2`, `fourier_coef_minus` with
`heat_sol_coef` gives the coefficients of `f − u (t, ·)`, `trig_parseval` its norm, and
`Parseval.fourier_residual` shows how `lp_norm` squared becomes `l2_inner`
(`lp_norm_square`).

**(e) landed** on 2026-11-21 as `Fourier/TrigIterDeriv`, `PDE/HeatSmooth` and
`PDE/HeatDecay`. Departures from the list above: one family of series serves for all
orders. `trig_iter_deriv n k` is the `k`-th derivative of `trig n` (a `Fixpoint`:
`trig n`, `trig_deriv n`, then `−ν²` times the one two orders lower), bounded by
`(1 + ν^{2k})/√π` (`trig_freq_sq_step`: `s (1 + s^k) ≤ 1 + s^{k+2}` for `s = ν²`, by
`ν = 0` or `ν ≥ 1`). `heat_dsol a k` is the series of `a n exp (−ν² t) trig_iter_deriv n k x`;
its derivative in `x` is order `k + 1` and in `t` order `k + 2` (since `u_t = u_xx`), so a
mixed partial with `j` derivatives in `t` and `i` in `x` is order `2j + i`; order `0` is
`heat_sol` by `idpath`. `heat_sol_smooth` collects these with joint continuity. The decay
bounds each coefficient by `‖f‖₂ = √(∫ f²)` (`fourier_coef_abs_le_norm`, from
`bessel_trig` and `abs_le_sqrt`) instead of H&N's Cauchy–Schwarz, so its constant is
`C (t₀) = e^{t₀} Σ_{n≥1} e^{−ν² t₀}/√π`, larger than the one below; the mean is
`/ (2 * pi) * integral circle_measure f` (`heat_mean`, by `integral_scal`). (f) is next.

**(f) split and (f1) landed** on 2026-11-21 as `Fourier/TrigParity` and `PDE/HeatSine`.
(f1) takes the data's cosine coefficients `a (N + N)` as zero (`nat_double_or_succ`: every
index is `N + N` or `N + N + 1`; `trig_even` and `trig_odd` of `Fourier/KernelProduct` give
the parity), so each `heat_term` is odd in `x`, `heat_sol_odd` follows by `series_value_eq`,
and `heat_sol_ends` gives `u (t, 0) = u (t, π) = 0` through `opp_eq_self_zero` and
`heat_sol_periodic`. `heat_dirichlet_sine` adds `heat_sol_classical`. (f2) remains: the odd
periodic extension `G` of `g ∈ L² (0, π)`, the proof that its cosine coefficients vanish,
and uniqueness by the energy on `[0, π]`. The direct proof of the middle step fails:
`integral_circle_reflect` applied to `G · trig (N + N)` gives `−∫ h = ∫ h` with the two
integrals at strictly ordered universe levels, so `opp_eq_self_zero` does not apply ("has
type T while it is expected to have type T"; `pitfalls/universes-diagnosis.md`, the entry on
`integral_reflect`). That entry's remedy is to compute on the two halves `[−π, 0)` and
`[0, π)`; for an `L²` `G` this needs the reflection on a half interval, which no file has.

**(f2) split and (f2a) landed** on 2026-11-21 as `PDE/HeatDirichlet`. It is `PDE/HeatEnergy`
on `[0, π]` with every hypothesis restricted to `0 ≤ x ≤ π` (two-sided derivatives at the
ends). Integrating `u · u_t` by parts with `u_t` as the derivative of `u_x` (from `heq` on
`[0, π]`) needs only the slice continuity of `u_t` from `cont2_at`, where `u · u_xx` would
need `u_xx` continuous on a neighbourhood of each end; the boundary term is `0` by
`u = 0` at both ends. (f2b) remains: the odd extension and its vanishing cosine
coefficients (blocked as above); with it, `heat_dirichlet_sine` gives existence and
`heat_dirichlet_unique` uniqueness once `L²` attainment on the circle is turned into the
energy of the difference on `[0, π]` tending to `0`.

**Faults in the source.**

- H&N, p. 162, display before "Thus, the solution operator":
  `‖T (t) f‖² = Σ |f_n|² e^{−2n²t} ≤ Σ |f_n|² = ‖f‖²`. With
  `f = Σ f_n e^{inx}` as in (7.16) and the norm of p. 149, both
  equalities are off by the factor `2π`: `‖f‖² = 2π Σ |f_n|²`. The
  citation of (7.9) is for the normalised coefficients
  `f̂_n = ⟨e_n, f⟩` of p. 153, which are `√(2π) f_n`. The inequality
  `‖T (t) f‖ ≤ ‖f‖` is unaffected. Checked by computing
  `∫_T |e^{inx}|² dx = 2π`.
- H&N, p. 164, last line of the decay display: `≤ C ‖f‖_{L²} e^{−t}`,
  with `C` called a suitable constant. No constant works for all
  `t > 0`: for `f_n = |n|^{−0.6}` (`n ≠ 0`), which is square summable,
  the left side at `x = 0` is `Σ_{n≠0} |n|^{−0.6} e^{−n²t}`, which is
  unbounded as `t → 0⁺`. Corrected form: for `t ≥ t₀ > 0`, with
  `C (t₀)² = (1/2π) · 2 Σ_{n≥1} e^{−2 (n² − 1) t₀}`. Checked by the
  example and by factoring `e^{−2t}` out of `2 Σ_{n≥1} e^{−2n²t}`.
- H&N, p. 163: Theorem 7.9 is cited for `u (·, t) ∈ C^{k−1} (T)`. As
  stated on p. 160, Theorem 7.9 gives only `f ∈ C (T)`; the `C^ℓ`
  statement is the unnumbered paragraph after its proof.

**Checked against.** H&N, pp. 149–150, 153, 160–164 (rendered pages);
Hunter, pp. 177–178, 187–188 (rendered pages); Lebl, p. 146 (page text), pp.
149, 196 (rendered pages). Not read: Stein and Shakarchi. The bound on the
weights in the route is this hint's own and was re-derived by hand. The
Quince declarations named were found by `git grep` at `1fdfd005`; nothing
was typechecked.

## The Cauchy–Kowalevski theorem by majorants

The row is no longer blocked as a whole. Three sub-nodes in one
variable are ready now; the scalar majorant equation is ready now; the
rest waits only on section 5's proposed rows "Power series (c)" and
"(d)", and the last sub-node on "(e)". The main source is Gantumur's
Lecture Notes 2; Warnick's handout is the second source; the class
notes are cited where they add something.

Notation. `n = n' + 1` variables `z = (z_1, …, z_{n'}, z_n)`, written
`(z', z_n)`; `m` unknowns `u_1, …, u_m`; each right side `f_j` has
`N = n + m + n' m` arguments in three blocks: `z` (`n` slots), `u`
(`m` slots) and `p` (`n' m` slots, `p_{ik}` standing for `∂_i u_k`,
`i ≤ n'`). Families, degree parts, `≫`, `∂_i a`, `a ∘ g` and the
diamond are those of the section 5 hints,
[05-analysis.md](05-analysis.md).

**Statements.**

Gantumur (over `C`; analytic as in his Definitions 2 and 12):

- Majorants in one variable, p. 5. (12): `G` majorizes `g` at `c` if
  `|g^{(k)} (c)| ≤ G^{(k)} (c)` for `k = 0, 1, …`. (13): for `f`
  analytic at `0` there are `M > 0`, `r > 0` with
  `|f^{(k)} (0)| / k! ≤ M / r^k`. (14): `F (z) = M / (1 − z / r)`
  majorizes `f` at `0`.
- The coefficients, pp. 4–5. (6): `u' = f (u)`, `u (0) = e`, reduced
  to `e = 0`. (8)–(10): `u^{(k)} (0) = Q_k (f (0), …, f^{(k−1)} (0))`
  with `Q_k` a polynomial with non-negative integer coefficients; this
  fixes the Maclaurin coefficients of an analytic solution, so it is
  unique. (15)–(17): for `U' = F (U)`, `U (0) = 0`,
  `|u^{(k)} (0)| ≤ U^{(k)} (0)`.
- Theorem 9, p. 6: the problem (19), `u' = f (u)`, `u (0) = e`, with
  `f : C → C` analytic at `0`, has a unique solution `u` that is
  analytic at `0`. (The hypothesis should read "analytic at `e`";
  fault below.) Its proof solves the majorant problem in closed form,
  (18), which is misprinted (fault below); the class notes, p. 2, have
  it right for their `F (x) = M r / (r − x)`:
  `U (t) = r − √(r² − 2 M r t)`.
- Theorem 15, p. 8: for (34), `u_j' = f_j (z, u)`, `u_j (0) = e_j`,
  `j = 1, …, m`, with each `f_j` analytic at `0`, there exists a
  unique solution `u` that is analytic at `0`. The text proves it for
  zero data, (21); the steps are (26)–(27) (the coefficients as
  polynomials `Q_{j,k}` with non-negative coefficients in the
  derivatives of `f` at `0`), (31)–(32) (comparison with a majorant
  system) and (33) (a closed form with a square root and a
  logarithm). Page 6 notes that the dependence on `z` could be removed
  by a new unknown `u_{m+1}` with `u_{m+1}' = 1`, and keeps it.
- Corollary 16, p. 9: for the system (36), p. 8,
  `u_i^{(q_i)} = f_i (z, u, u', …)`, `i = 1, …, m`, where for each `i`
  and `j` the function `f_i` depends on the derivatives of `u_j` only
  up to order `q_j − 1`, with the initial conditions (39) on
  `u_i^{(k)} (0)`, `k = 0, …, q_i − 1`, and each `f_i` analytic at `0`
  in all its arguments, there exists a unique solution `u` that is
  analytic at `0`. The proof is Exercise 17.
- Theorem 18, p. 9: for the Cauchy problem (40),
  `∂_n u_j = f_j (z, u, ∂_1 u, …, ∂_{n−1} u)`, `u_j (ζ, 0) = 0`,
  `ζ ∈ C`ⁿ⁻¹, `j = 1, …, m`, with
  `f_j : C^{n + m + (n−1) × m} → C` analytic at `0` for all `j`,
  "Then there exists a unique solution u that is analytic at 0." The
  system is of first order, solved for `∂_n u`, and fully nonlinear in
  the other first derivatives; `f_j` may depend on every `z_i`,
  including `z_n`; the data are zero; no neighbourhood is named.
- The proof of Theorem 18, pp. 9–10. The reduction to `f_j (0) = 0`,
  replacing `u (z)` by `u (z) − z_n ∂_n u (0)`. (41): `∂^α u (0) = 0`
  if `α_n = 0`. (42)–(43): for `α_n > 0`,
  `∂^α u_j = q_α (∂^β f_j, ∂^γ u)` with `q_α` a polynomial with
  non-negative coefficients in the `∂^β f_j`, `|β| ≤ |α| − 1`, and the
  `∂^γ u`, `|γ| ≤ |α|`, `γ_n ≤ α_n − 1`; eliminating gives
  `∂^α u_j (0) = Q_{j,α} (∂^β f (0))`. (44)–(45): comparison with a
  system `∂_n U_j = F_j (z, U, ∂_1 U, …, ∂_{n−1} U)` whose `F_j`
  majorize the `f_j`, and the sentence after (45): if in addition
  `U_j` restricted to `z_n = 0` majorizes `0`, then `U_j` majorizes
  `u_j`. (46): the majorant
  `F_j (z, u, p) = M / ((1 − (z_1 + … + z_{n−1} + z_n / ρ + u_1 + …
  + u_m) / r) (1 − (1 / r) Σ_{i,k} p_{ik})) − M`, `ρ ∈ (0, 1]`.
  (47)–(49): with `s = z_1 + … + z_{n−1}`, `t = z_n`,
  `v = U_1 = … = U_m` and `σ = t + ρ s`, the equation
  `(1 − (n − 1) m M ρ / r) ∂_σ v − ((n − 1) m ρ / r) (∂_σ v)²
  = M / (1 − (σ / ρ + m v) / r) − M`, with `ρ` so small that
  `1 − (n − 1) m M ρ / r > 0`. (50)–(51): this is solved for `∂_σ v`
  as `∂_σ v = g (σ / ρ + m v)`, `g` analytic at `0` with `g (0) = 0`
  and non-negative coefficients, and Cauchy's theorem for ordinary
  differential equations gives `v`. (52):
  `U_j (z) = v (ρ (z_1 + … + z_{n−1}) + z_n)`.
- Remark 19, p. 10: "The choice of our majorant in this proof is one
  introduced by Goursat"; an alternative proof differentiates the
  equation and makes it quasilinear.
- Corollary 20, p. 11: for the equations (53),
  `∂_n^{q_i} u_i = f_i (z, u, u', …)`, `i = 1, …, m`, where for each
  `i` and `j` the function `f_i` depends on the derivatives of `u_j`
  only up to order `q_j`, is independent of `∂_n^{q_i} u_i`, and is
  analytic in all its arguments, and the initial values (54),
  `∂_n^k u_i (ζ, 0) = ψ_{i,k} (ζ)`, `ζ ∈ Ω`, `k = 0, …, q_i − 1`,
  with `Ω ⊆ C`ⁿ⁻¹ open and all `ψ_{i,k}` analytic on `Ω`: there
  exists a unique solution `u` of the Cauchy problem that is analytic
  on an open set of `C`ⁿ containing `Ω × {0}`. (The hypothesis on
  `∂_n^{q_i} u_i` is too weak as printed; fault below.) The proof,
  (55)–(57), takes the new unknowns `u_{α,i} = ∂^α u_i`,
  `|α| ≤ q_i − 1`, reduces to Theorem 18 at each point of
  `Ω × {0}`, and glues the local solutions by uniqueness.
- Example 21, p. 11, and Exercise 22, p. 12 (the exercise read in the
  page text): for the heat equation `∂_t u = ∂_x² u` with analytic
  data on `t = 0`, `∂_t^k u (0, 0) = ∂_x^{2k} u (0, 0)`, which can
  grow like `(2k)!`; the equation is not in the form (53) and the
  conclusion fails.

Warnick (over `R`): the problem (1), (2), p. 1,
`u_t = Σ_{j=1}^{n−1} B_j (u, x') · u_{x_j} + c (u, x')` with `u = 0`
on `t = 0`, `B_j` and `c` analytic and independent of `t`;
Theorem 1, p. 2, a unique real analytic `u = Σ_α u_α x^α` for
sufficiently small `r > 0`; steps 2–8, pp. 2–5.

Comparison, and the headline. Warnick's (1) is the case of (40) in
which `f_j` is affine in the `p` slots and does not depend on `z_n`.
Theorem 18 is the more general statement, and both name the same
kind of conclusion: one analytic solution near `0`, zero data, no
radius. Take Theorem 18, over `R`, as the row's headline theorem:

- Corollary 20 reduces higher order and general data to exactly that
  form. From Warnick's quasilinear form the fully nonlinear case needs
  the extra differentiation of Remark 19.
- Theorems 9 and 15 are its cases with `n = 1`; Warnick's Theorem 1
  is its case with `f_j` affine in `p`; no separate treatment of
  dependence on `z_n` is needed (Warnick, p. 1, adds an unknown for
  it).
- Formally it is one substitution, `f_j ∘ (z, u, ∂_1 u, …)`, where
  Warnick's form needs matrix products of series as well.
- Its price is the majorant equation, which is implicit in `∂_σ v`;
  step 6 of the route deals with it.

Forms here (this hint's; over `R`; families in place of functions).

- CK1 (the formal solution). For any families `f_1, …, f_m` in `N`
  variables, there is exactly one tuple `u = (u_1, …, u_m)` of
  families in `n` variables with `(u_j)_α = 0` whenever `α_n = 0` and
  `(α_n + 1) · (u_j)_{α + e_n} = (f_j ∘ I (u))_α` for all `j` and
  `α`, where the inner tuple `I (u)` has the coordinate family `z_i`
  at the `i`-th `z` slot, `u_k` at the `k`-th `u` slot and `∂_i u_k`
  at the slot `p_{ik}`. (Gantumur (41)–(43), on coefficients:
  `(u_j)_α = ∂^α u_j (0) / α!`.)
- CK2 (the theorem; Theorem 18 over `R` with a radius). Let
  `|(f_j)_β| r^{|β|} ≤ M` for all `j` and `β`, with `r > 0`,
  `M > 0`. Then there is `s > 0`, depending on `n'`, `m`, `M`, `r`
  only, such that the `u` of CK1 satisfies: each `u_j` is bounded at
  radius `s`; and for `|z_1| + … + |z_n| < s`, writing `u_j (z)` and
  `∂_i u_j (z)` for the sums of `u_j` and `∂_i u_j` at `z`,
  `u_j (z', 0) = 0`, `u_j` has the partial derivatives `∂_i u_j (z)`,
  the point `(z, u (z), ∂_1 u (z), …, ∂_{n'} u (z))` lies in the
  diamond of radius `r` of `R^N`, and `∂_n u_j (z)` equals the sum of
  `f_j` at that point. When `(f_j)_0 = 0` for all `j`, one may take
  `s = r² / (6 (r + m M (r + 3 n')))`, and then
  `|(u_j)_α| ≤ v_{|α|} · |α|! / α!` with `v` the majorant sequence of
  step 6.
- CK3 (uniqueness). If `ũ_1, …, ũ_m` are families bounded at some
  radius whose sums satisfy the system and vanish on `z_n = 0`, on
  some diamond, then `ũ = u`. As in both sources, uniqueness is among
  analytic solutions.
- The one-variable case (Theorem 9 with a radius): let `|a_k| r^k ≤ M`, `r > 0`, `M > 0`, and
  `f (y) = Σ_k a_k y^k` for `|y| < r`. Then there is `c : nat → R`
  with `c_0 = 0` and `|c_n| τⁿ ≤ r / 2` for `τ = r / (4 M)`, such
  that `u (t) = Σ_n c_n tⁿ` satisfies `u (0) = 0`, `|u (t)| ≤ r / 2`
  and `u' (t) = f (u (t))` for `|t| < τ`; any power series solution
  with positive radius has the same coefficients. The closed form
  gives the radius `r / (2 M)`; this hint's route gives `r / (4 M)`.

**Route.** Steps 1–3 are in one variable. Steps 3, 6 and 7 replace
the sources' closed-form or implicit majorant solutions by a priori
bounds on partial sums, worked out here and tested on small cases in
exact rational arithmetic (see "Checked against"). Neither of Gantumur's proofs avoids the square root: (18) has
one, (33) has a square root of a logarithm, and solving (49) for
`∂_σ v` is the quadratic formula. Quince has `sqrt` but no power
series for it, so the a priori bounds stay. They replace (18) in the
proof of Theorem 9, (33) in the proof of Theorem 15, and the passage
from (49) to (51) together with the appeal to Theorem 15 in the proof
of Theorem 18.

1. Majorants in one variable. For `a, A : nat → R`, `A ≫ a` when
   `|a_k| ≤ A_k`; this is (12) divided by `k!`. It is preserved by
   sums and Cauchy products; if `A ≫ a` and `Σ A_k ρ^k` converges,
   `ρ ≥ 0`, then `Σ a_k x^k` converges absolutely for `|x| ≤ ρ`.
   `(k ↦ M / r^k) ≫ a` when `|a_k| r^k ≤ M`, with sum
   `M / (1 − x / r)` ((13)–(14)).
2. The formal solution of `u' = f (u)`. For `c` with `c_0 = 0` let
   `P c k` be the `k`-th Cauchy power and
   `subst a c n = Σ_{k ≤ n} a_k · P c k n`. The equation reads
   `(n + 1) c_{n+1} = subst a c n`, a recursion for `c`; if `A ≫ a`
   the solution `C` for `A` majorises `c`, since `subst` is a
   polynomial with non-negative coefficients ((8)–(10), (15)–(17)).
3. The a priori bound and the sum. Let `A k ≥ 0`, `C` its formal solution, and
   `S_N (t) = Σ_{n ≤ N} C n tⁿ` for `t ≥ 0`. Then
   (i) `Σ_{n ≤ N} P C k n · tⁿ ≤ S_N (t)^k`, by induction on `k` with
   the regrouping of a truncated Cauchy product;
   (ii) `S_{N+1} (t) ≤ t · Σ_{k ≤ N} A k · S_N (t)^k`, from the
   recursion, `1 / (n + 1) ≤ 1` and (i);
   (iii) if `ρ > 0`, `Σ_k A k ρ^k` converges to `F_ρ` and
   `t · F_ρ ≤ ρ`, then `S_N (t) ≤ ρ` for all `N`, by induction with
   (ii).
   For `A k = M / r^k` and `ρ = r / 2`: `F_ρ = 2 M`, so
   `C n τⁿ ≤ r / 2` at `τ = r / (4 M)`, and `|c n| τⁿ ≤ r / 2`.
   The sum solves the equation. For `|t| < τ` let `u (t) = Σ c n tⁿ`;
   `|u (t)| ≤ r / 2 < r`. By Mertens' theorem and induction,
   `u (t)^k = Σ_n P c k n tⁿ`. The partial sums
   `Σ_{n ≤ N} subst a c n · tⁿ` equal
   `Σ_{k ≤ N} a k Σ_{n ≤ N} P c k n tⁿ`, and they differ from
   `Σ_k a k u (t)^k` by at most
   `(|t| / τ)^{N+1} · F_ρ + Σ_{k > N} A k ρ^k`, which tends to `0`:
   the tail `Σ_{n > N} P C k n |t|ⁿ` is at most
   `(|t| / τ)^{N+1} ρ^k` by (i) at `τ`. So
   `Σ_n subst a c n tⁿ = f (u (t))`. By termwise differentiation the
   left side is `u' (t)`.
   Uniqueness. If `c'` with `c' 0 = 0` has positive radius and its sum
   solves the equation near `0`, the argument just given, run for `c'`
   (majorised by `|c'|` on a small interval), and the identity theorem
   for real power series give the recursion for `c'`, so `c' = c`. Uniqueness among
   all differentiable solutions is Picard–Lindelöf's, since `f` is
   Lipschitz near `0`.
4. The formal solution of (40) (CK1). Define the slices
   `α' ↦ (u_j)_{(α', k)}` by recursion on `k`: slice `0` is zero, and
   slice `k + 1` is `(f_j ∘ I (u))_{(α', k)} / (k + 1)`, which by the
   locality of substitution reads only slices `0, …, k`: `u_k` at
   indices `δ ≤ (α', k)`, and `(∂_i u_k)_δ = (δ_i + 1) (u_k)_{δ + e_i}`
   with `i ≤ n'`, whose last entry is still at most `k`. The inner
   tuple has no constant terms because slice `0` is zero. Uniqueness
   is the same induction.
5. Comparison ((45) and the sentence after it, with the equality
   repaired; fault below). Let `F_j ≫ f_j`, and let `U` be a tuple of
   families with `(α_n + 1) (U_j)_{α + e_n} = (F_j ∘ I (U))_α` for all
   `α` and `(U_j)_α ≥ 0` when `α_n = 0`. Then `U_j ≫ u_j`. By
   induction on `α_n`, from the monotonicity of substitution; `U`
   need not have zero slice.
6. The majorant, for `(f_j)_0 = 0`. Departure from (46): take one
   geometric series in one linear form of all `N` arguments,
   `F (z, u, p) = M / (1 − ℓ / r) − M`,
   `ℓ = z_1 + … + z_{n'} + z_n / ρ + Σ_k u_k + Σ_{i,k} p_{ik}`,
   with `0 < ρ ≤ 1`. Its family is row (c)'s F6 with the constant
   term removed, so `F ≫ f_j`. (Gantumur's (46) is a product of two
   such series. With one series the scalar equation below is a
   polynomial identity, and its formal solution needs Cauchy products
   only.) Seek `U_j (z) = v (ρ (z_1 + … + z_{n'}) + z_n)` as in (52).
   With `w = v'`, `a' = n' m ρ` and `X (σ) = σ / ρ + m v (σ)`, the
   system for `F` becomes `w = M (X + a' w) / (r − X − a' w)`, that
   is `(r − a' M) w = M X + X w + a' w²`. Choose `ρ` with
   `a' M < r`, and put `c_1 = M / (r − a' M)`,
   `c_2 = 1 / (r − a' M)`, `c_3 = a' / (r − a' M)`. Define `v` by
   `v_0 = 0`, `w_k = (k + 1) v_{k+1}`, `w_0 = 0` and, for `k ≥ 1`,
   `w_k = c_1 X_k + c_2 (X · w)_k + c_3 (w · w)_k`, with Cauchy
   products, `X_0 = 0`, `X_1 = 1 / ρ`, `X_k = m v_k` for `k ≥ 2`. The
   right side reads `w_0, …, w_{k−1}` only, and every `v_k`, `w_k`
   is non-negative.
7. The a priori bound for step 6. Let `ω > 0` with `c_3 ω ≤ 1/2` and
   `σ_0 > 0` with `(c_1 + c_2 ω) (1 / ρ + m ω) σ_0 ≤ ω / 2`. Then
   `T_N = Σ_{k ≤ N} w_k σ_0^k ≤ ω` for all `N`, by induction:
   `Σ_{k ≤ N+1} X_k σ_0^k ≤ σ_0 / ρ + m σ_0 T_N`, and
   `T_{N+1} ≤ c_1 ξ + c_2 ξ T_N + c_3 T_N²` with
   `ξ = σ_0 / ρ + m σ_0 ω`, since a truncated Cauchy product of
   non-negative sequences is at most the product of the truncations.
   So `w_k σ_0^k ≤ ω`, the series of `w`, `v` and `X` converge for
   `|σ| < σ_0`, and there, by Mertens, the sums satisfy
   `(r − a' M) w = M X + X w + a' w²`, with
   `|X (σ)| + a' |w (σ)| < r − a' M`, so that
   `w (σ) = M ℓ / (r − ℓ)` at `ℓ = X (σ) + a' w (σ)`. One choice of
   constants: `ρ = r / (r + 3 n' m M)`, `ω = M`,
   `σ_0 = r² / (6 (r + m M (r + 3 n')))`.
8. The majorant solves its system. Put
   `U_j = mlin v λ`, `λ = (ρ, …, ρ, 1)`; its sum at `z` is `v (L (z))`,
   `L (z) = ρ (z_1 + … + z_{n'}) + z_n`, by F6, and `|L (z)| < σ_0` on
   the diamond of radius `σ_0`. There the sums of `∂_i U_j` are
   `ρ w (L (z))` for `i ≤ n'` and `w (L (z))` for `i = n`; the linear
   form `ℓ` at `(z, U (z), ∂' U (z))` is `X (L) + a' w (L)`; so by
   step 7 the sum of `F` there is `w (L (z))`, the sum of `∂_n U_j`.
   Row (d)'s substitution theorem turns the left side into the sum of
   the family `F ∘ I (U)`, and its uniqueness of coefficients turns
   the equality of sums into the formal system of step 5. The slice
   of `U_j` is non-negative, and `(U_j)_0 = (U_j)_{e_i} = 0` because
   `v_0 = v_1 = 0`; that is what `(f_j)_0 = 0` buys: no constant
   terms in `I (U)`.
9. Convergence and the equation, for `(f_j)_0 = 0`. Steps 5 and 8
   give `|(u_j)_α| ≤ (U_j)_α`, so `u_j` converges absolutely on the
   diamond of radius `σ_0`. There `∂_n u_j (z)` is the sum of
   `∂_n u_j` (row (d), G1), which by step 4 is the sum of
   `f_j ∘ I (u)`, which by the substitution theorem with the
   majorants `F ≫ f_j` and `I (U) ≫ I (u)` is the sum of `f_j` at
   `(z, u (z), ∂' u (z))`. The data: `(u_j)_α = 0` for `α_n = 0`, and
   `z^α = 0` when `z_n = 0` and `α_n ≥ 1`.
10. Uniqueness (CK3) and the lemma behind it and step 8: if bounded
    families `ũ_j` without constant terms in `I (ũ)` have sums
    satisfying the system on a diamond, then the families `∂_n ũ_j`
    and `f_j ∘ I (ũ)` have equal sums on a smaller diamond
    (substitution theorem, majorising each family by its absolute
    values), hence are equal (row (d), G2). For CK3 the slice of
    `ũ_j` is zero by G2 in `n'` variables, and step 4's uniqueness
    finishes.
11. General `f_j (0)`. With `c_j = (f_j)_0`, let `f̃_j` be `f_j`
    composed with the tuple that is the coordinate family at every
    slot except `u_k + c_k z_n` at the `u` slots, minus `c_j`. Then
    `(f̃_j)_0 = 0`, `f̃_j` is bounded (row (d), `mps_subst_bounded`),
    and step 9 gives `ũ` for `f̃`. The tuple `u_j = ũ_j + c_j z_n`
    has zero slice and, as functions, solves the system for `f` (the
    substitution theorem for `f̃_j`); by step 10 it satisfies the
    formal system, so it is the `u` of CK1. This is Gantumur's
    replacement of `u (z)` by `u (z) − z_n ∂_n u (0)`, done on sums
    so that no associativity of formal substitution is needed.
12. Corollaries; see the split, (e) and (h).

**Lemmas in build order.** All proposed.

One variable, for sub-nodes (a)–(c):

- `ps_majorises` (definition): `A ≫ a`. `ps_majorises_nonneg`:
  `0 ≤ A k`.
- `ps_majorises_geom`: `|a k| r^k ≤ M` for all `k` and `0 < r` give
  `(k ↦ M / r^k) ≫ a`. `geom_majorant_sum`:
  `Σ_k (M / r^k) x^k = M r / (r − x)` for `|x| < r`.
- `ps_majorises_cauchy`: `A ≫ a` and `B ≫ b` give
  `cauchy_coef A B ≫ cauchy_coef a b`.
- `ps_majorises_cv`: step 1's convergence and bound.
- `ps_power` (definition): `P c k`, by recursion on `k` with
  `cauchy_coef`. `ps_power_low`: `c 0 = 0` gives `ps_power c k n = 0`
  for `n < k`. `ps_power_ext`: `ps_power c k n` depends on
  `c 0, …, c n` only. `ps_power_majorises`: `C ≫ c` gives
  `ps_power C k ≫ ps_power c k`. `ps_power_sum`: if `Σ |c n| |t|ⁿ`
  converges, `Σ_n ps_power c k n · tⁿ = (Σ_n c n tⁿ)^k`.
- `ps_subst` (definition): `subst a c n`. `ps_subst_ext` and
  `ps_subst_majorises`, as for `ps_power`.
- `ode_ps_coef` (definition): the solution `c` of
  `c 0 = 0`, `INR (S n) · c (S n) = ps_subst a c n`.
  `ode_ps_coef_step`: that equation. `ode_ps_coef_majorises`: `A ≫ a`
  gives `ode_ps_coef A ≫ ode_ps_coef a`. Test:
  for `a = (1, 0, 0, …)`, `c = (0, 1, 0, …)`; for `a = (0, 1, 0, …)`,
  `c = 0`; for `a = (1, 0, 1, 0, …)`, `c 1 = 1`, `c 3 = 1/3`.
- `ps_power_trunc_le`: step 3 (i). `ode_ps_partial_step`: (ii).
  `ode_ps_partial_bound`: (iii). `ode_ps_coef_bounded`:
  `|ode_ps_coef a n| τⁿ ≤ r / 2` under the theorem's hypotheses.
- `ps_subst_sum`: step 3's composition statement, in general form: if
  `A ≫ a`, `C ≫ c`, `c 0 = C 0 = 0`, `Σ C n σⁿ ≤ ρ` and
  `Σ A k ρ^k` converges, then for `|t| < σ`,
  `Σ_n ps_subst a c n · tⁿ = Σ_k a k · (Σ_n c n tⁿ)^k`.
- `ps_identity`: if `Σ d n tⁿ = 0` for all `|t| < s`, `s > 0`, then
  `d n = 0` for all `n`.
- `analytic_ode_solution` (theorem): the Cauchy theorem above.
  `analytic_ode_unique`: step 3's uniqueness.
- Optional, sub-node (c'), the sources' closed form: `U (t) = r − √(r² − 2 M r t)`
  solves `U' = M r / (r − U)`, `U (0) = 0` for `t < r / (2 M)`, and
  equals the sum of the majorant series there.

The scalar majorant equation, one variable, for sub-node (f2):

- `ck_major_coef M r ρ m n'` (the sequence `v` of step 6), with
  `ck_major_coef_step` (the recursion for `w_k`, `k ≥ 1`) and
  `ck_major_coef_nonneg`. Test, `n' = 0`, `m = 1`, `ρ = 1`:
  `w_1 = M / r`, `v_2 = M / (2 r)`.
- `cauchy_coef_trunc_le`: for non-negative `a`, `b` and `t ≥ 0`,
  `Σ_{k ≤ N} cauchy_coef a b k · t^k
  ≤ (Σ_{k ≤ N} a_k t^k) (Σ_{k ≤ N} b_k t^k)` (the fact behind
  `ps_power_trunc_le`).
- `ck_major_bound`: step 7's `T_N ≤ ω`. `ck_major_bounded`:
  `w_k σ_0^k ≤ ω` and `v_k σ_0^k ≤ σ_0 ω`.
- `ck_major_identity`: for `|σ| < σ_0`, with `w (σ)`, `v (σ)` the
  sums and `X (σ) = σ / ρ + m v (σ)`:
  `|X (σ)| + a' |w (σ)| < r` and
  `w (σ) · (r − X (σ) − a' w (σ)) = M · (X (σ) + a' w (σ))`; and `v`
  has derivative `w (σ)` at `σ`.

Several variables, over section 5's rows (c) and (d):

- `ck_inner u` (the tuple `I (u)`), with its three slot equations.
  `ck_inner_majorises`: `U_k ≫ u_k` for all `k` gives
  `I (U)_i ≫ I (u)_i` for all `i`.
- `ck_coef f` (the `u` of CK1). `ck_coef_slice`: `(u_j)_α = 0` when
  `α_n = 0`. `ck_coef_step`: the formal system. `ck_coef_unique`.
  Tests, `n = 2`, `m = 1`: `f = 1` gives `u = z_2`; `f = p` (the
  equation `∂_2 u = ∂_1 u`) gives `u = 0`; `f = z_1 + p` gives
  `u = z_1 z_2 + z_2² / 2`.
- `ck_majorises`: step 5.
- `ck_major` (the tuple `U` and the family `F` of step 6).
  `ck_major_majorises`: `F ≫ f_j` when `(f_j)_0 = 0` and
  `|(f_j)_β| r^{|β|} ≤ M`. `ck_major_sum`: step 8's sums.
- `ck_analytic_formal`: step 10's lemma. `ck_major_formal`: `U`
  satisfies the formal system for `F`.
- `ck_coef_bounded`: step 9's bound, for `(f_j)_0 = 0`.
  `cauchy_kowalevski_zero`: CK2 for `(f_j)_0 = 0`.
  `cauchy_kowalevski`: CK2. `cauchy_kowalevski_unique`: CK3.

**Already in Quince.**

- One variable: `Analysis/Radius.ps_bounded`, `abel_lemma`, `abel_cv`,
  `ps_cv_bounded`; `Analysis/PowerSeriesTerms.ps_partial`, `ps_deriv`
  (`ps_deriv a k = INR (S k) * a (S k)`), `coef_bound`, `term_bound`;
  `Analysis/PowerSeries.ps_continuity`, `ps_deriv_cv`,
  `ps_derivative` (under `ExcludedMiddle`);
  `Analysis/CauchyProduct.cauchy_coef`, `cauchy_reindex`,
  `cauchy_product`; `Analysis/GeometricSeries.GP_infinite`;
  `Analysis/Series.infinite_sum`, `infinite_sum_le`,
  `infinite_sum_scal`; `Analysis/AbsoluteSeries.sum_cv_compare`,
  `sum_abs_le`, `infinite_sum_tail`, `sum_range_le_lim`;
  `Analysis/TrigSeries.ps_sum_at_0`.
- `Complex/CPsIdentity.C_ps_identity`: the complex model for
  `ps_identity`; no real version exists.
- `Differential/PicardLindelof.picard_lindelof`,
  `Differential/PicardUnique.ivp_unique`,
  `Differential/PicardDependence.ivp_unique_lipschitz`: existence and
  uniqueness for continuous Lipschitz fields on `R`ⁿ. They give
  uniqueness among differentiable solutions for the ordinary
  equations (Theorems 9 and 15), which the analytic theorem does not.
- `Analysis/PartialIncrement.rpartial`, the partial derivative CK2
  concludes with; `Algebra/FreeModule.fvec`.
- `Analysis/ChainRule.derivable_pt_lim_comp`, for the derivatives of
  `z ↦ v (L (z))` in step 8 if they are taken on functions and not on
  families.

Absent: majorants; substitution of power series; the real identity
theorem; the binomial series for the square root; every declaration
of section 5's proposed rows (c)–(e); formal power series (section
30's first row, in `AnalyticCombinatorics/`, which `PDE/` may not
import). `git grep` finds no `ck_`, `ps_subst`, `ps_power`,
`ps_major`, `ps_identity`, `ode_ps` or `analytic_ode` name; `goursat`
names exist in `Complex/` for Goursat's lemma, so avoid that prefix.
No statement of this row is present.

**Obstacles.**

- Functions or families. Gantumur compares derivatives of functions
  ((12), (28)) and concludes with the identity theorem that the
  series solves the equation (p. 5). State majorants on families,
  build `u` as a sum, and prove the equation by the substitution
  theorem; the identity theorem is then needed only in its local form
  (row (d), G2), for step 8 and for uniqueness.
- Why `(f_j)_0 = 0` first. With `(f_j)_0 ≠ 0` the formal solution has
  `(u_j)_{e_n} ≠ 0`, a majorant of the shape `v (ρ s + t)` then has
  `∂_i U_k (0) ≠ 0` for `i ≤ n'`, and `I (U)` has constant terms, so
  `F ∘ I (U)` is not a finite formal substitution. Do step 11 last.
- The recursion of CK1 is over slices, each a function on
  multi-indices in `n'` variables. Define the sequence of slices by
  course-of-values recursion (through the list or function of earlier
  slices) and prove `ck_coef_step` with `mps_subst_local`. The
  one-variable `ode_ps_coef` and `ck_major_coef` are the same shape
  with numbers for slices.
- The three blocks of slots. `N = n + m + n' m`, and row (d)'s
  substitution is over `Fin N`. Build `ck_inner u : Fin N → …` once,
  from an explicit equivalence of `Fin N` with the three blocks, and
  use only its slot equations afterwards. Which Coq-HoTT equivalence
  for `Fin (a + b)` and `Fin (a · b)` to use was not checked.
- Values, not mere existence. `mps_bounded` is truncated. CK2 should
  take the witness `(M, r)` and return the radius as a value (the
  formula of step 7 when `(f_j)_0 = 0`), so that sub-node (h2) can
  form the union of the local diamonds without choice. The family
  `ck_coef f` does not depend on `(M, r)`.
- Classical steps. `ExcludedMiddle` enters through `ps_derivative` and
  row (d)'s G1 (both through `derivable_pt_lim_cvu`). The formal part
  (steps 2, 4, 5), the a priori bounds (steps 3, 7) and the
  substitution theorem need none: get convergence from `ps_bounded`
  and `abel_lemma`, not from `growing_cv`.
- Where the files go. One-variable majorants, substitution and the
  scalar majorant equation in `Analysis/`; Cauchy's theorem for
  ordinary equations in `Differential/`, beside Picard–Lindelöf; the
  theorem for (40) in `PDE/`. When section 30's formal power series
  land, `ps_power` and `ps_subst` must be reconciled with its product
  and composition ("one name, one statement"); if that row lands in a
  layer `Analysis/` may import, use it and drop the two definitions.
- The one-variable sub-nodes (a)–(c) are a result in their own right
  (Theorem 9 with a radius) and a rehearsal of the proof; the main
  route does not depend on (b) or (c). If the section 5 rows are
  scheduled first, Theorem 9 is the case `n = 1`, `m = 1` of (g) and
  (b)–(c) need not be built separately.
- Uniqueness. CK3 is among analytic solutions, as in Theorem 18.
  Uniqueness among merely differentiable solutions of (40)
  (Holmgren's theorem) is a different theorem and is not in the row.
- Pitfalls: "Notations" (numerals, `INR (S n)`); "Other tactics: cbn,
  rewrite, change and apply" (its entry on `INR (S k)` unfolding to
  `1 + INR k`); "ring_paths and field_paths" (divisions by
  `INR (S n)`, `pow r k`, `r − a' M`); "Other tactics: truncations,
  destruct and induction".

**Split.** Each sub-node's "needs" is in rows or earlier sub-nodes;
none waits on a source.

1. (a) Majorants in one variable. Gantumur (12)–(14), p. 5. Needs
   section 5's Power series (a). Ready.
2. (b) Substitution in one variable and the formal solution of
   `u' = f (u)`. Gantumur (6)–(10), (15)–(17), pp. 4–5. Needs (a).
   Ready.
3. (c) Cauchy's theorem for `u' = f (u)` with the radius `r / (4 M)`.
   Gantumur, Theorem 9, p. 6, by step 3 in place of (18). Needs (a),
   (b), Power series (b). Ready after them.
4. (c') Optional, off the route: the closed form
   `r − √(r² − 2 M r t)` and the radius `r / (2 M)`. Class notes,
   p. 2; Gantumur (18), p. 6, corrected. Needs a power series for the
   square root, which has no row.
5. Power series in several variables are section 5's rows "Power
   series (c)", "(d)" and "(e)", not a sub-node of this row.
6. (f1) The formal solution of (40), its uniqueness, the comparison:
   `ck_inner` to `ck_majorises`. Gantumur (40)–(45), pp. 9–10;
   Warnick, steps 2–6, pp. 2–4. Needs Power series (c) and (d)
   (sub-nodes (c3), (c4), (d1) lemma 1, (d3)).
7. (f2) The scalar majorant equation: `ck_major_coef` to
   `ck_major_identity`. Gantumur (46)–(51), p. 10, by steps 6–7.
   Needs Power series (a), (b) only. Ready.
8. (g) The theorem: `ck_major` to `cauchy_kowalevski_unique`; split in the map into
   (g1)–(g4), below.
   Gantumur, Theorem 18, p. 9, and (52), p. 10; Warnick, Theorem 1,
   p. 2, steps 7–8. Needs (f1), (f2), Power series (c), (d).
9. (e) Systems of ordinary equations, with dependence on `z`:
   Gantumur, Theorem 15, p. 8. It is (g) at `n' = 0`, where there are
   no `p` slots, `a' = 0`, `ρ = 1`; data `e ≠ 0` by taking the series
   of `f_j` at `(0, e)` and the unknown `u − e`. Theorem 9 is its
   case `m = 1` with `f` independent of `z`. Needs (g). (A session
   that wants a rehearsal may prove it before (g) from the same
   lemmas.)
10. (h1) The reductions at one point. Needs (g) and Power series (d1)–(d3).
    - Warnick's Theorem 1: (40) with
      `f_j = Σ_{i,l} b_i^{jl} (u, z') · p_{il} + c^j (u, z')`, a
      family built by products with coordinate families.
    - General data at one point. Given data families `ψ_k` in `n'`
      variables and the series of `f_j` at the point
      `(0, ψ (0), ∂' ψ (0))`, the unknown `w = u − ψ (z')` has zero
      data and solves (40) for `f_j` composed with the tuple that
      adds `ψ_k − ψ_k (0)` at the `u` slots and
      `∂_i ψ_k − ∂_i ψ_k (0)` at the `p` slots; no constant terms.
      Warnick, p. 1, and Gantumur's proof of Corollary 20 assume this
      step silently.
    - Higher order, Corollary 16 and Corollary 20 at one point:
      Gantumur (55)–(57), p. 11. The unknowns are
      `u_{α,i}`, `|α| ≤ q_i − 1`; the equations are (55) for
      `α = (0, …, 0, q_i − 1)`, (56)
      `∂_n u_{α,i} = u_{α + e_n, i}` for `|α| ≤ q_i − 2`, and (57)
      `∂_n u_{α,i} = ∂_l u_{α − e_l + e_n, i}` for `|α| = q_i − 1`,
      `α_n < q_i − 1`, with some `l ≠ n`, `α_l > 0`; the data of
      `u_{α,i}` are the spatial derivative `∂_1^{α_1} ⋯
      ∂_{n−1}^{α_{n−1}}` of `ψ_{i,α_n}`. An argument `∂^β u_j` of
      `f_i`, `|β| ≤ q_j`, `β ≠ q_j e_n`, is `u_{β,j}` if
      `|β| ≤ q_j − 1` and `∂_l u_{β − e_l, j}` otherwise. The proof
      does not show that a solution of the first-order system has
      `u_{α,i} = ∂^α u_{0,i}`; on families it is short (worked out
      here): `D_α = u_{α,i} − ∂^{α'} u_{(0, α_n), i}` has zero slice,
      and `∂_n D_α` is `D_{α + e_n}` or `∂_l D_{α − e_l + e_n}`, so
      `D = 0` by induction on the spatial order of `α` and, inside
      it, downward induction on `|α|`.
11. (h2) Corollary 20 on an open set `Ω` of initial points: the local
    solutions agree where their diamonds meet, so they define one
    function analytic near `Ω × {0}`. Needs (h1) and Power series
    (e): recentring, to expand the solution at `ζ` around another
    point `ζ''` of `Ω × {0}`; and the identity theorem on a convex
    set, on the intersection of two diamonds centred on `z_n = 0`
    (convex, and symmetric in `z_n`, so it meets `z_n = 0` whenever
    it is not empty). Choose each diamond so small that its points
    with `z_n = 0` lie in `Ω × {0}`.
12. (i) Optional: Kovalevskaya's example, Gantumur, Example 21, p. 11.
    For `∂_t u = ∂_x² u` the formal solution with data `ψ` has
    `∂_t^k u (0, 0) = ψ^{(2k)} (0)`; for a suitable analytic `ψ` it
    has radius `0` in `t`. A companion to the heat equation row.

**Split in the map and (a) landed** on 2026-11-21. The map carries the sub-nodes above as
rows (a) to (i), in this list's order. (a) is `Analysis/Majorant`: `ps_majorises`,
`ps_majorises_nonneg`, `ps_majorises_plus`, `ps_majorises_cauchy` (on `cauchy_coef`),
`ps_majorises_geom`, `ps_majorant_of_cv` ((13) from convergence at one `x₀ ≠ 0`, by
`Radius.ps_cv_bounded`), `geom_majorant_sum` (`Σ (M / r^k) x^k = M r / (r − x)`),
`ps_majorises_abs_cv` and `ps_majorises_cv` (convergence at `|x| ≤ ρ` with the sum bounded
by the majorant's). The proposed `ps_power`, `ps_subst` and `ode_ps_coef` are (b)'s.

**(b) landed** on 2026-11-21 as `Analysis/MajorantSubst`: `ps_power` (by recursion on `k`
with `cauchy_coef`, `ps_power c 0 = (1, 0, 0, …)`), `ps_power_ext` (for every `m ≤ n` at
once, as the induction needs), `ps_power_low`, `ps_power_majorises`; `ps_subst`,
`ps_subst_ext`, `ps_subst_majorises`; `ode_ps_coef`, defined through the truncations
`ode_ps_upto a n` (the first `n + 1` coefficients, `0` beyond), with `ode_ps_coef_succ`
(`c (n + 1) = ps_subst a c n / (n + 1)`), `ode_ps_coef_step`, `ode_ps_coef_majorises`
(by strong induction, comparing truncations so that the global `ps_subst_majorises`
applies) and `ode_ps_coef_nonneg`. Tested: `a = (1, 0, …)` gives `c 1 = 1`; for
`u' = 1 + u²`, `c 1 = 1`, `c 2 = 0`, `3 c 3 = 1`. The division by `n + 1` puts
`ExcludedMiddle` on section 3 (Quince's `Inv R` needs it). `ps_power_sum`, `ps_subst_sum`,
`ps_power_trunc_le` and the bounds of step 3 are left to (c).

**(c) landed** on 2026-11-21, by step 3 as planned. `Analysis/MajorantBound`:
`cauchy_coef_trunc_le`, `ps_power_trunc_le`, `ode_ps_partial_step`, `ode_ps_partial_bound`,
`ode_ps_geom_partial_le` (partial sums of the geometric majorant's solution at
`r / (4 M)` are at most `r / 2`) and `ode_ps_coef_bounded`. `Analysis/MajorantSubstSum`:
`ps_power_sum` (Mertens and induction) and `ps_subst_sum` in the general form above, with
`Σ C_n yⁿ = ρ` and `|t| ≤ θ y`, `θ < 1`, on the route of section 5's `mps_subst_sum`.
`Differential/AnalyticOde`: `analytic_ode_cv`, `analytic_ode_zero`,
`analytic_ode_solution` (`|u (t)| ≤ r / 2` and `u' (t) = f (u (t))` for `|t| < r / (4 M)`,
with `u` and `f` given as functions with their series) and `analytic_ode_unique`
(among power series `c'` with `c'_0 = 0`, `ps_bounded c' s` and `v' = f (v)` on
`|t| < s`). Uniqueness takes the majorant `|c'|` at `y = s q`, `q = r / (8 K + 2 r)`, so
that `Σ |c'_n| yⁿ ≤ 4 K q < r`, and gets the derived series' sum as a function with
`LEM` on `|x| < s`, for `ps_derivative`.

**(f1) landed** on 2026-11-21, by steps 4 and 5 as planned, in `PDE/` since it is (40)'s
own. The argument slots of `f_j` are named by any map `σ : Fin N → ck_slot n' m`
(constructors `ck_z i`, `ck_u k`, `ck_p i k`), so no bijection `Fin N ≃ slots` is needed
yet; (g) may fix one. `PDE/CauchyKowalevskiFormal`: `ck_inner σ u`, `ck_inner_local`,
`ck_subst_local`; `ck_coef` through the truncations `ck_upto` (as `ode_ps_upto`), with
`ck_coef_slice`, `ck_coef_succ`, `ck_coef_step` (stated as
`mps_deriv (S n') (inr tt) (ck_coef σ f j) = mps_subst … (ck_inner σ (ck_coef σ f))`
pointwise) and `ck_coef_unique` (zero slice plus the system). Tests at `n' = 1`, `m = 1`:
`f = 1` gives coefficient `1` at `(0, 1)`; `f = z_1 + p` gives `1` at `(1, 1)` and
`2 u_(0,2) = 1`. The last test uses `cbn -[ck_coef]` and rewrites the computed
coefficients: a plain `cbn` there takes 20 s, and `lazy` ran out of memory.
`PDE/CauchyKowalevskiMajorant`: `mps_deriv_abs_le`, `mdelta_nonneg`, `ck_inner_le`,
`ck_inner_majorises`, `ck_majorises` (hypotheses: `F_j ≫ f_j`, `U_j ≥ 0` where
`α_n = 0`, and `U` solves the system for `F`).

**(f2) split and (f2a) landed** on 2026-11-21. The map splits (f2) into (f2a), the
coefficients and step 7's bound, and (f2b), the sums (`ck_major_identity` and the
derivative), which (g) now needs. `Analysis/MajorantScalar` works for any constants
`c_1, c_2, c_3, x_1 (= 1 / ρ), m ≥ 0`: `ck_major_vof`, `ck_major_Xof`, `ck_major_rhs`
(the right side for any sequence `W`), `ck_major_rhs_local` (reads `W` below `k` when
`W_0 = 0`), `ck_major_w` through the truncations `ck_major_upto`, `ck_major_v`,
`ck_major_X`, `ck_major_formal` (`w_k = c_1 X_k + c_2 (X w)_k + c_3 (w w)_k` at every
`k`, `k = 0` included), `ck_major_v_succ`, `ck_major_trunc` (`w` cut after `N`),
`ck_major_w_trunc`, `ck_major_w_nonneg`. `Analysis/MajorantScalarBound`:
`ck_major_Xof_partial` (`Σ_(k ≤ N+1) X_k s^k ≤ s (x_1 + m Σ_(k ≤ N) W_k s^k)`),
`ck_major_bound` (hypotheses `2 c_3 ω ≤ 1` and `2 (c_1 + c_2 ω) (x_1 + m ω) s ≤ ω`,
written without division), `ck_major_bounded`, and `ck_major_coef M r ρ m n'` (the
constants of step 6; test `2 v_2 = M / r` at `n' = 0`, `m = 1`, `ρ = 1`). For (f2b): the
series of `w`, `v`, `X` converge for `|σ| < s` by `ck_major_bounded` and
`Radius.abel_cv`; Mertens (`CauchyProduct.cauchy_product`) turns `ck_major_formal` into
the identity of sums; `ps_derivative` gives `v' = w` from `ck_major_v_succ`.

**(f2b) landed** on 2026-11-21 as `Analysis/MajorantScalarSum` and
`Analysis/MajorantScalarCoefSum`. The first, for any constants under
`ck_major_bound`'s hypotheses: `ck_major_w_bounded`, `ck_major_v_bounded`,
`ck_major_X_bounded` (`ps_bounded` at `s`); with functions `w`, `v` given as the sums
on `|σ| < s` (the pattern of `Differential/AnalyticOde`), `ck_major_X_sum` (the series
of `X` sums to `x_1 σ + m v (σ)`), `ck_major_identity`, `ck_major_sum_abs`
(`|w| ≤ ω`, `|X| ≤ s (x_1 + m ω)`), `ck_major_deriv` (`v' = w`). The second, for
`ck_major_coef M r ρ m n'`, with `w` the sum of `ps_deriv (ck_major_coef …)`, the
hypotheses `0 < M`, `0 < ρ`, `a' M < r`, `2 a' ω ≤ r − a' M` and
`2 (M + ω) (1 / ρ + m ω) s ≤ ω (r − a' M)`: `ck_major_coef_identity`,
`ck_major_coef_lt`, `ck_major_coef_solves` (`w (r − X − a' w) = M (X + a' w)`),
`ck_major_coef_deriv`. Not proved: that step 7's one choice of `ρ`, `ω = M`, `σ_0`
meets these hypotheses; (g) proves it or picks its own. (g) also has to build `w`
and `v` as functions on the disc, for instance from `Radius.abel_cv` by cases on
`|σ| < s`.

**(g) split and (g1) landed** on 2026-11-21. The map splits (g) into (g1) (step 6's
majorant on families and step 8's sums), (g2) (`U` solves the formal system for `F`:
the rest of step 8, with step 10's lemma), (g3) (step 9, CK2 for `(f_j)_0 = 0`) and (g4)
(steps 10–11, CK2 and CK3). (g1): `Analysis/MlinSum`: `sum_fin_mline`,
`mhom_deriv_mlin` (the degree-`d` part of `∂_i (mlin v λ)` is `λ_i (d + 1) v_(d+1) (λ ·
y)ᵈ`, by uniqueness of the derivative along `y + t e_i` from `mhom_deriv`, so no
multinomial identity), `mlin_sum`, `mlin_deriv_sum`, `mlin_nonneg`.
`PDE/CauchyKowalevskiMajorantFamily`: `ck_weight σ ρ` (`1 / ρ` at a slot `ck_z (inr
tt)`, else `1`), `ck_major_geom` (`M / r^k`, `0` at `k = 0`), `ck_major_F`,
`ck_major_majorises` (hypotheses `0 < ρ ≤ 1`, `f_β = 0` at `|β| = 0`), `ck_major_F_sum`
(`M ℓ / (r − ℓ)` for `|ℓ| < r`), `ck_uweight`, `ck_major_U = mlin (ck_major_coef M r ρ
m n') (ρ, …, ρ, 1)`, `ck_major_U_sum`, `ck_major_dU_sum` (from the scalar sums `v`,
`w` as hypotheses, the shape of `MajorantScalarCoefSum`). For (g2):
- ℓ at `(z, U (z), ∂' U (z))` is `X (L) + a' w (L)` only when every slot occurs once:
  take `σ` an equivalence `Fin N ≃ ck_slot n' m`, or state (g2) with hypotheses that
  count the slots of each kind (`n'` slots `z_i`, `i ≤ n'`, one `z_n`, `m` slots `u_k`,
  `n' m` slots `p_ik`), and reindex `sum_fin N` by the counts.
- Then `ck_major_coef_solves` gives `w (L) = M ℓ / (r − ℓ)`, `ck_major_F_sum` the sum
  of `F` at the sums of `I (U)`, `MultiSubstSum.mps_subst_sum` (with `A = F`,
  `G = I (U)`, both non-negative: `mlin_nonneg`, `ck_major_v_nonneg`, and
  `CauchyKowalevskiMajorant.mps_deriv_abs_le` against `0`) the sum of `F ∘ I (U)`, and
  `MultiIdentity.mps_unique` the equality of coefficients with `∂_n U`.
- `hG0` of `mps_subst_sum` needs `I (U)` zero in degree 0: `v_0 = 0` (as
  `ck_major_U_zero` computes) and `v_1 = w_0 = 0` (`MajorantScalar.ck_major_w_0` with
  `ck_major_v_succ`).
- The name `ck_major_formal` proposed below is taken by `Analysis/MajorantScalar`;
  call (g2)'s theorem `ck_major_system`.

**Faults in the source.** Each was read on the rendered page; the
method of each check is given. Checks marked "script" were run in
exact rational arithmetic when the hint was written.

Gantumur:

- (18), p. 6, is printed `U (z) = r (1 − √(1 − M z / r)) = M z / 2 +
  …`. For (15) with `F (z) = M / (1 − z / r)` the solution is
  `r (1 − √(1 − 2 M z / r)) = M z + …`: the printed function has
  `U' = F (U) / 2` (script, by differentiation; and `U' (0)` must be
  `F (0) = M`). The radius estimate after Theorem 9, printed
  `R ≥ r / M`, should be `R ≥ r / (2 M)`: for `f = F` the solution is
  `U` itself, with radius exactly `r / (2 M)`. The class notes, p. 2,
  have the correct closed form.
- Theorem 9, p. 6: "analytic at 0" with data `u (0) = e`; the
  hypothesis needed is that `f` is analytic at `e`, as the text of
  p. 4 says before reducing to `e = 0`. The same in Theorem 15, p. 8,
  with data `e_j`: `f_j` should be analytic at `(0, e)`. Theorem 15
  also prints `f_j : C^{n+m} → C`; with one independent variable `z`
  it is `C^{1+m}`.
- (14), p. 5: the general term is printed `(M / r^k) x^k`; `z^k`.
  (26), p. 7: `∂^β f_j (u)` for `∂^β f_j (z, u)`. (32), p. 8:
  `∂^α u_j (0)` and `∂^α U_j (0)` beside `Q_{j,k}`; `u_j` is a
  function of one variable and the `k`-th derivatives are meant.
  (39), p. 9: `e_{j,k}` for `e_{i,k}`.
- (45), p. 10: the last step is printed as the equality
  `Q_{j,α} (∂^β F (0)) = ∂^α U_j (0)`. That holds only when `U` has
  zero data, by (43); the `U` of (52) has data `v (ρ s)`, not zero.
  For such `U`, `∂^α U_j (0) = q_α (∂^β F_j (0), ∂^γ U (0))` with
  non-negative `∂^γ U (0)` at `γ_n = 0`, so the step is `≤`, by the
  monotonicity of `q_α`. The conclusion, and the sentence after (45),
  stand. Checked by the induction of route step 5 and on an example
  (script, check 4: `n = 2`, `m = 1`, total degree at most `5`).
- Corollary 20, p. 11: the hypothesis that `f_i` is independent of
  `∂_n^{q_i} u_i` is too weak; `f_i` must be independent of
  `∂_n^{q_j} u_j` for every `j`.
  Counterexample to the printed hypothesis: `m = 2`,
  `q_1 = q_2 = 1`, `∂_n u_1 = ∂_n u_2`, `∂_n u_2 = ∂_n u_1 + 1`; each
  `f_i` involves `u_j` to order `q_j` only and not `∂_n u_i`, and the
  system has no solution. The proof's (55) uses the stronger
  hypothesis. (Corollary 16's condition, order at most `q_j − 1`, is
  right.)
- Corollary 20, proof, p. 11, three steps left out, none an error:
  the reduction to zero data and to the origin before Theorem 18 is
  applied; that a solution of the first-order system gives a solution
  of (53) (sub-node (h1)); and, in the gluing, that
  `B_ζ ∩ B_ζ'` meets `Ω × {0}`, which holds if each ball's points
  with `z_n = 0` lie in `Ω × {0}`, and that agreement near one point
  spreads over `B_ζ ∩ B_ζ'` by Theorem 13.
- The proof of Theorem 9, p. 5, says `v = u' − f (u)` is analytic at
  `0`; that a composite of analytic functions is analytic is nowhere
  stated in the notes (Exercise 3 has products and quotients).

The class notes against the typed version:

- "therefore u(t) analytic", class notes p. 2, concluded from
  `u ≪ U` alone. The typed version repairs it: p. 5 sums the
  Maclaurin series (11) with the coefficients (10), observes that if
  it converges then `v = u' − f (u)` has zero Maclaurin series and
  vanishes by the identity theorem, and p. 6 gets the convergence
  from the majorant. The repair uses the composite statement of the
  last item above.
- Definition 1, class notes p. 1, had no quantifier over `k`; (12)
  has `k = 0, 1, …`.
- The wrong expansion `r √(1 − a) = r (1 − a/2 − a² − …)`, class
  notes p. 2, is not in the typed version; the typed version has the
  new misprint in (18) instead.
- The slips of the class notes' pp. 2–3 (`|a_n|` for `|a_α|`, a
  missing absolute value, `U_j' = F (U)`) are absent from the typed
  pp. 6–8: the bounds there read `|a_α| ≤ M r^{−|α|}` and (31) has
  `F_j (z, U)`.
- Theorem 1 of the class notes, p. 3, stated without proof, with
  general data: the typed version proves the zero-data case
  (Theorem 18) and derives general data inside Corollary 20.

Warnick:

- Warnick, p. 5, the formula for `v*`: the term under the root is
  printed `2 m n C r x_n`; it should be `2 m n C ρ x_n`. Checked by
  substitution: with `s = x_1 + … + x_{n−1}`,
  `Q = √((ρ − s)² − 2 m n C ρ x_n)` and `v = (ρ − s − Q) / (n m)`,
  `v_t = C ρ / Q`, and the right side of (9) is
  `C ρ / (ρ − s − m v) · (m (n − 1) v_s + 1) = C ρ / Q`; with `r` in
  place of `ρ` the two sides differ by the factor `r / ρ`.
- Warnick, p. 5, step 8: `F` is printed with `+ c (u, x')`; by (1) it
  should be `− c (u, x')`. The next line has `V*` for `v*`.
- Warnick, p. 2, step 2: `δ ∈ N`ⁿ should be `δ ∈ N`ⁿ⁻¹, since
  `x' ∈ R`ⁿ⁻¹. Pp. 3–4, step 5: `B*_j (z, x)` and the condition
  printed `|x| + |x'| < s` should be `B*_j (z, x')` and
  `|z| + |x'| < s`, as in step 2 and step 7. Checked against those
  steps.

**Checked against.** Gantumur, pp. 1, 4–6, 8–11 (rendered pages), p. 12
(page text); Warnick, pp. 1–5 (rendered pages); the class notes, pp. 1–3
(rendered pages). Not read: Evans. Each fault listed above was confirmed on
the rendered page. Route steps 6, 7 and 11 were re-derived by hand. Tested
in exact rational arithmetic on small cases: step 3's bound (`M = 3`, `r =
2`, to degree 19); step 7's bound and identity (four parameter sets) and its
stated constants (five), each to degree 30 or 40; the closed forms (18) as
printed and as corrected, (33), and the class notes'; and, for one equation
with `n = 2`, `m = 1`, `M = 3`, `r = 1`, `ρ = 1/4`, that `U = v (ρ x + t)`
solves the majorant equation and majorises the formal solution up to total
degree 5. Not tested by any computation: route steps 10 and 11 and sub-nodes
(h1) and (h2). The Quince declarations named were found by `git grep` at
`1fdfd005`; nothing was typechecked.

## Sobolev spaces on domains

A far target: statements, missing prerequisites and a split, no route. No
statement of it exists in Quince.

**Statements.**

- Sobolev spaces on an open `Ω ⊂ Rⁿ`. Hunter, Definition 3.1 (p. 47) and
  Definition 3.23 (p. 58), as in row 1; van Neerven, Definition 11.4 (p. 379)
  and Definition 11.18 (p. 388), which also proves `W^{k,p} (D)` complete.
  Density: Hunter, Theorem 3.24 (p. 59): for `k ∈ N` and `1 ≤ p < ∞`,
  `C_c^∞ (Rⁿ)` is dense in `W^{k,p} (Rⁿ)`.
- Gagliardo–Nirenberg–Sobolev. Hunter, Definition 3.25 (p. 60):
  `p* = n p / (n − p)` for `1 ≤ p < n`; Theorem 3.27, (3.10) (p. 61): for
  `n ≥ 2` and nonnegative `g_i ∈ C_c^∞ (R^{n−1})`, `1 ≤ i ≤ n`, with
  `g (x) = Π g_i (x'_i)`, `∫ g dx ≤ Π ‖g_i‖_{n−1}`; Theorem 3.28, (3.11)
  (p. 63): for `1 ≤ p < n`, `n ≥ 2`, `‖f‖_{p*} ≤ C ‖Df‖_p` for all
  `f ∈ C_c^∞ (Rⁿ)`, with `C (n, p) = (p / 2n) ((n − 1) / (n − p))`. Van
  Neerven, Lemma 11.38 (Gagliardo) and Theorem 11.39 (p. 405): for
  `1 ≤ p < d`, every `f ∈ W^{1,p} (R^d)` is in `L^{p*} (R^d)` with
  `‖f‖_{p*} ≤ C ‖∇f‖_p`. For shapes: van Doorn and Macbeth, Theorem 11
  (p. 37:13): for a real normed space `E` of finite dimension `n ≥ 2` with
  Haar measure and real `1 ≤ p < n`, there is a nonnegative `C` with
  `‖u‖_{L^{p*}} ≤ C ‖Du‖_{L^p}` for all compactly supported `C¹` functions
  `u : E → R`; their Lean statement is `lintegral_pow_le_pow_lintegral_fderiv`
  on the same page.
- Morrey. Hunter, Theorem 3.36, (3.12)–(3.13) (p. 68): for `n < p < ∞` and
  `α = 1 − n / p`, `[f]_α ≤ C ‖Df‖_p` and `sup |f| ≤ C ‖f‖_{W^{1,p}}` for all
  `f ∈ C_c^∞ (Rⁿ)`. (The statement also sets `α = 1` at `p = ∞`, outside the
  range it has just given.) Van Neerven, Theorem 11.39 (2) (p. 405).
- Elliptic regularity. Hunter, Theorem 4.27, (4.39) (p. 112): for
  `a_ij ∈ C¹ (Ω)` and `f ∈ L² (Ω)`, a weak solution `u ∈ H¹ (Ω)` of his
  (4.34)–(4.35) is in `H² (Ω')` for every `Ω' ⋐ Ω`, with
  `‖u‖_{H² (Ω')} ≤ C (‖f‖_{L² (Ω)} + ‖u‖_{L² (Ω)})`; Theorem 4.31 (p. 116),
  up to the boundary: for bounded `Ω` with `C^{k+2}` boundary,
  `a_ij ∈ C^{k+1} (Ω̄)` and `f ∈ H^k (Ω)`, a weak solution `u ∈ H¹₀ (Ω)` is in
  `H^{k+2} (Ω)` with `‖u‖_{H^{k+2}} ≤ C (‖f‖_{H^k} + ‖u‖_{L²})`. Van Neerven,
  Lemma 11.45 (p. 412) and Theorem 11.46 (p. 413). For shapes, with bounded
  measurable coefficients: Armstrong and Kempe, Theorems 2.1–2.5 (p. 4), for
  `d ≥ 3` on the unit ball: local
  boundedness of subsolutions, the weak Harnack inequality, a crossover
  estimate, the Harnack inequality, and interior Hölder regularity.
- Semigroups. Hunter, Definition 5.26 (p. 142): a strongly continuous
  semigroup on a Banach space `X` is a family `T (t)`, `t ≥ 0`, of bounded
  operators with `T (0) = I`, `T (s) T (t) = T (s + t)`, and `T (h) f → f` as
  `h → 0⁺` for every `f`; Theorem 5.35, (5.24)–(5.25) (p. 146), Hille–Yosida
  (he gives no proof): `A` generates such a semigroup exactly when, for some
  `M ≥ 1` and real `a`, `D (A)` is dense and `A` closed, every real `λ > a` is
  in the resolvent set, and `‖R (λ, A)ⁿ‖ ≤ M / (λ − a)ⁿ` for `λ > a`,
  `n ∈ N`; then `‖T (t)‖ ≤ M e^{at}`. Corollary 5.36 (p. 146) is the
  contraction case, `‖R (λ, A)‖ ≤ 1 / λ`. Van Neerven, Definition 13.1
  (p. 476) and Theorem 13.18 (p. 488), which proves the contraction case.

Evans, from memory, not read: the Gagliardo–Nirenberg–Sobolev and Morrey
inequalities are in his section 5.6, interior and boundary regularity in
section 6.3, and the Hille–Yosida theorem in section 7.4.

**Missing prerequisites.**

- Partial weak derivatives on an open subset of `Rⁿ`: needs test functions
  `C_c^∞ (Ω)` in several variables and integration by parts on boxes by
  Fubini. `Measure/LebesgueVec`, `Fubini`, `Tonelli` and
  `Analysis/SmoothStep` exist; smooth bump functions on `Rⁿ`, mollifiers and
  convolution on `Rⁿ` do not.
- For Gagliardo–Nirenberg–Sobolev: the generalised Hölder inequality for `n`
  factors and iterated integrals over all but one coordinate (van Doorn and
  Macbeth's "marginal" construction, sections 4–5). `Measure/Holder` has two
  factors.
- For elliptic regularity: difference quotients (Hunter, appendix 4.C,
  p. 124),
  cut-off functions, and `H²`.
- For semigroups: unbounded closed operators, resolvents, and Banach-valued
  integrals or limits of exponentials of bounded operators. Section 27 has
  bounded operators only (`Functional/BoundedLinearSpace`,
  `Functional/Neumann`); its spectral rows are absent.

**Split.** In build order, each still several batches:

- (a) `W^{1,p} (Ω)` and `H¹ (Ω)` on open `Ω ⊂ Rⁿ` by weak partial
  derivatives; Banach and Hilbert (van Neerven, Definition 11.18, p. 388).
- (b) Mollifiers; density of smooth functions (Hunter, Theorem 3.24, p. 59).
- (c) The inequality of Hunter's Theorem 3.27 (p. 61), then
  Gagliardo–Nirenberg–Sobolev for `C¹` functions of compact support (Hunter,
  Theorem 3.28, p. 63; van Doorn and Macbeth, Theorem 11), then on
  `W^{1,p} (Rⁿ)` by (b).
- (d) Poincaré on `H¹₀ (Ω)` for `Ω` bounded in one direction and the Dirichlet
  problem on `Ω` (Hunter, Theorems 4.9 and 4.11, pp. 98–99), generalising
  rows 1 and 2.
- (e) Interior `H²` regularity by difference quotients (Hunter, Theorem 4.27,
  p. 112).
- (f) Strongly continuous semigroups, generators, and Hille–Yosida for
  contractions (van Neerven, Theorem 13.18, p. 488), after section 27's
  operator rows.

De Giorgi–Nash–Moser (Armstrong and Kempe) is beyond all of these.

**Checked against.** Hunter, pp. 47, 58–61, 63, 68, 98–99, 112, 116, 142,
146 (rendered pages), p. 124 (page text); van Neerven, pp. 379, 388, 405,
412, 476, 488 (rendered pages), p. 413 (page text); van Doorn and Macbeth,
pp. 13, 37 (rendered pages), pp. 5–37 (page text); Armstrong and Kempe, p. 4
(rendered pages). Not read: Evans, sections 5.6, 6.3, 7.4. The Quince
declarations named were found by `git grep` at `1fdfd005`; nothing was
typechecked.
