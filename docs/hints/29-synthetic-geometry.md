# Hints: 29. Synthetic and categorical differential geometry

Hints for the nine absent original nodes of section 29 of the concept map,
[29-synthetic-differential-geometry.md](../concept-map/29-synthetic-differential-geometry.md);
[README.md](README.md) says what a hint holds. **Nothing below was
typechecked.** No built tree was available when these hints were written
(2026-11-16), so every lemma is a mathematical statement with a proposed
name, not a Rocq statement; the first batch on a node turns its lemmas
into Rocq and fixes whatever does not typecheck. The Quince declarations
named were read at `e7e53031` and found again by `git grep` at
`1fdfd005`. Coq-HoTT was read at Quince's pin `fd312335`. Declarations
marked "proposed" do not exist yet. The SDG hints' proposed names were checked for
collisions with `git grep -w` over `theories/`. The prefix `kl_` is taken
(Kullback–Leibler lemmas in `Probability/` and `StatsBook/`, for example
`kl_unique`), so the proposals use `sdg_`, `nilsq` and `dualnum`.

Works read for these hints, each cited by printed page:

- Kock, *Synthetic Differential Geometry*, 2nd ed., the author's PDF
  ("SDG, version of March 2006"). PDF page = printed page + 12.
- Brasca and Clemente, "Synthetic Differential Geometry in Lean", arXiv
  2603.17457v3.
- Cherubini, Coquand and Hutzler, "A Foundation for Synthetic Algebraic
  Geometry", arXiv 2307.00073v2. Row (e) cites the MSCS 34 (2024)
  version, which was not available; its numbering may differ.
- Myers, "Orbifolds as Microlinear Types in Synthetic Differential
  Cohesive Homotopy Type Theory", arXiv 2205.15887v1.
- Wellen, *Formalizing Cartan Geometry in Modal Homotopy Type Theory*,
  PhD thesis, KIT, 2017 (KITopen copy), cited as "thesis". Its mark (✓)
  on a result means the thesis has it formalized in Agda.
- Cherubini (formerly Wellen), "Synthetic G-Jet-Structures in Modal
  Homotopy Type Theory", arXiv 1806.05966v4, cited as "article". It
  restates the thesis's sections 4.2 and 4.4 with later additions; where
  the two agree, both locators are given.
- Cherubini and Rijke, "Modal Descent", arXiv 2003.09713v1, cited as
  "Modal descent". It writes `○` for the modality and `η` for its unit.
- Blute, Cockett and Seely, "Cartesian differential categories", TAC 22
  (2009), no. 23, pp. 622–672, cited as "BCS". Printed page = PDF page +
  621.
- Cockett and Cruttwell, "Differential structure, tangent structure, and
  SDG", authors' preprint dated April 12, 2013, cited as "CC preprint".
  The tangent-categories row cites the published version, Appl. Categ.
  Struct. 22 (2014) 331–417, which was not available; result numbers and
  pages are the preprint's and may differ.
- Cockett, Cruttwell, Gallagher, Lemay, MacAdam, Plotkin and Pronk,
  "Reverse derivative categories", arXiv 1910.07065v1, cited as
  "CCGLMPP", the paper's running head. Its pages are printed `XX:n`;
  `n` is the page cited.

Moerdijk and Reyes, *Models for Smooth Infinitesimal Analysis* (1991),
was not available. What the hint of row (d) says of it is from memory and
is marked so.

The hints quote no source except where quotation marks say so: statements
are restated in the source's notation, and each place where a hint
changes the form (a constructive restatement, a division-free form, a
corrected misprint) says so next to the statement or is marked
"Departure". Each formula attributed to a source was read on the rendered
page or in the page text; each hint's "Checked against" says which.

Conventions for the six SDG hints: `R` is a commutative ring
(`IsCommutativeRing R`); `D` is the type of `d : R` with `d * d = 0`
(proposed `nilsq R`); `D_k` is the type of `d` with `d^(k+1) = 0`
(proposed `nilsq_nbhd R k`); `D(n)` is the type of `x : Fin n → R` with
`x i * x j = 0` for all `i, j` (proposed `nilsq_cross R n`).

Notation for the modal hint, for the kernel's `O : Modality`: `ι_A` is
`to O A`, `Of` is `O_functor O f`, and `η_f` is `to_O_natural O f`, which
the kernel states as `Of ∘ ι_A == ι_B ∘ f`, the same direction as the
article's `η_f(x) : If(ι_A(x)) = ι_B(f(x))` (Remark 3.2, p. 16). In the
two categorical hints composition is written in diagrammatic order, `fg`
= `f` then `g`, as BCS and CC write it; this is Quince's `cat_comp f g`.
`π0`, `π1` are Quince's `bp_pr1`, `bp_pr2`, and `⟨f, g⟩` is `bp_pair`.

## SDG (0)

Ready. No prerequisite is missing: section 2's cut reals and section 9's
constructive field are present.

**Statements.** The row has no source. Made precise, it says:

1. In a constructive field with a tight apartness, a nilsquare is zero:
   `x * x = 0` gives `¬ (x ≶ 0)`, and then `x = 0`.
2. The same for nilpotents: `x^(n+1) = 0` gives `x = 0`.
3. The cut reals are an instance, under `Univalence`.
4. A commutative ring with `1 ≠ 0` in which every nilsquare is `0` does
   not satisfy the Kock–Lawvere axiom; so the cut reals do not.
5. (Optional; a precise form of the row's last clause.) If `R`
   satisfies the Kock–Lawvere axiom and `1 ≠ 0` in `R`, no ring
   homomorphism from `R` to a field as in 1 is injective.

Statement 4 uses the constructive half of Kock's Exercise 1.1 (2nd ed.,
pp. 4–5: under Axiom 1, `D = {0}` is impossible), which Brasca and
Clemente isolate in the proof of their Lemma 2.3.1 (v3, p. 16:
`¬(∀d ∈ D, d = 0)` holds without excluded middle).

**Route.**

1. Statement 1. Assume `a : x ≶ 0`. Then `field_mult_apart_zero x x a a`
   is a proof of `x * x ≶ 0`. Transport it along `x * x = 0` to `0 ≶ 0`,
   which irreflexivity refutes. So `¬ (x ≶ 0)`, and `tight_apart x 0`
   gives `x = 0`.
2. Statement 2. First show `x ≶ 0 → npow x n ≶ 0` by induction on `n`:
   `npow x 0` is `1` by computation and `field_nontrivial : 1 ≶ 0`;
   `npow x (S n)` is `x * npow x n` by computation, and
   `field_mult_apart_zero` closes the step. Then argue as in step 1.
3. Statement 3. Apply 1 and 2 with `isfield_cut` and `istightapart_cut`.
4. Statement 4. Take `g` the zero function on `D`. If every `d : D` is
   `0`, then `b = 0` and `b = 1` both satisfy `g d = g 0 + d * b`, so the
   uniqueness clause gives `0 = 1`. For the cuts, `1 ≠ 0` is
   `apart_ne 1 0 field_nontrivial`.
5. Statement 5. A ring homomorphism `h` sends `d : D` to a nilsquare,
   which is `0` by statement 1. If `h` were injective every `d : D` would
   be `0`, against step 4.

**Lemmas in build order** (proposed names).

- `field_nilsquare_not_apart`: in a field, `x * x = 0 → ¬ (x ≶ 0)`.
- `field_npow_apart_zero`: in a field, `x ≶ 0 → npow x n ≶ 0`.
- `field_nilsquare_zero`: in a field with tight apartness,
  `x * x = 0 → x = 0`.
- `field_nilpotent_zero`: in a field with tight apartness,
  `npow x (S n) = 0 → x = 0`.
- `cut_nilsquare_zero`, `cut_nilpotent_zero`: the two instances at `Cut`,
  under `Univalence`.
- `sdg_reduced_not_kock_lawvere`: if `1 ≠ 0` in `R` and every nilsquare
  of `R` is `0`, then `R` does not satisfy `IsKockLawvere` (row (a)'s
  class). A corollary of row (a)'s `sdg_nilsq_not_all_zero`.
- `cut_not_kock_lawvere`: `¬ IsKockLawvere Cut`, under `Univalence`.
- `sdg_hom_field_not_injective` (optional): statement 5.

**Already in Quince.**

- `Hierarchy/Field.v`: `IsField A`, over the operations `Plus`, `Mult`,
  `Zero`, `One`, `Neg`, `Apart` and `Recip`, with fields `field_cring`
  (a commutative ring), `field_apartring`, `field_nontrivial : 1 ≶ 0`
  and `field_mult_recip`. It does not include tightness.
- `Hierarchy/ConstructiveField.v`: `field_mult_apart_zero (x y : A)
  (a : x ≶ 0) (b : y ≶ 0) : x * y ≶ 0`, in a section over `IsField A`.
- `Hierarchy/Apartness.v`: `IsApart` with the field `apart_irreflexive`;
  `apart_ne : x ≶ y → x <> y`; `IsTightApart` with the field
  `tight_apart : forall x y, ~ (x ≶ y) -> x = y`.
- `Hierarchy/ApartRing.v`: `IsApartRing`; its `mult_apart_zero_l` goes
  the other way (`x * y ≶ 0 → x ≶ 0`) and is not the lemma needed.
- `Hierarchy/Power.v`: `npow x n`, a fixpoint with `npow x 0 = 1` and
  `npow x (S n) = x * npow x n` by computation (`npow_succ` is `idpath`).
- `Numbers/Cuts.v`: `Cut`. `Numbers/CutsConstructiveField.v`:
  `isfield_cut`, `isconstructiveorderedfield_cut`.
  `Numbers/CutsApart.v`: `apart_cut` (the apartness operation),
  `istightapart_cut`. The instances `isfield_cut`,
  `isconstructiveorderedfield_cut` and `istightapart_cut` sit in
  sections with `Univalence`.
- Missing: nothing for statements 1 to 3. Statements 4 and 5 need row
  (a)'s class `IsKockLawvere`.

**Obstacles.**

- `IsField A` and `IsTightApart A` each give an `IsApart A` instance
  (through `field_apartring` and through `tight_apart_apart`). Both are
  over the same `Apart A` operation and the lemmas mention only the
  operation, so no transport is needed; take `IsTightApart A` as an
  extra hypothesis next to `IsField A`.
- Every step is constructive; no `ExcludedMiddle`, no choice. The `Cut`
  instances need `Univalence` only because Quince's field and tightness
  instances for `Cut` do.
- The row's last clause, that the line of the axiom is a larger ring,
  is not a theorem as worded. Statements 4 and 5 are the provable
  forms.
- Layers: `Synthetic/` may import `Hierarchy/`, `Numbers/` and
  `Algebra/`, so the `Cut` corollaries can live there; the two generic
  lemmas fit `Hierarchy/ConstructiveField.v`, beside
  `field_mult_apart_zero`.

**Split.**

- (0a) Statements 1 to 3: the four `field_…` lemmas and the two `cut_…`
  instances. One short file or an addition to
  `Hierarchy/ConstructiveField.v` plus one file in `Synthetic/`. No
  dependency on row (a).
- (0b) Statements 4 and 5, after sub-node (a1) of row (a).

**Faults in the source.** None; the row has no source.

**Checked against.** Kock, pp. 4–5 (rendered pages); Brasca and Clemente, p.
16 (rendered pages). The Quince declarations named were found by `git grep`
at `1fdfd005`; nothing was typechecked.

## SDG (a)

Ready. Every prerequisite the row names is present.

**Statements.** Kock, 2nd ed., part I:

- I.1, p. 2: `D := [[x ∈ R | x² = 0]] ⊆ R`. Axiom 1, p. 2: for any
  `g : D → R` there exists a unique `b ∈ R` such that
  `∀d ∈ D : g(d) = g(0) + d·b`.
- p. 3: `(∀d ∈ D : d·b₁ = d·b₂) ⇒ (b₁ = b₂)`.
- (1.1), p. 3: the map `α : R × R → R^D`, `(a, b) ↦ [d ↦ a + d·b]`;
  Axiom 1 says `α` is bijective. Proposition 1.1, pp. 3–4: `α` is an
  `R`-algebra homomorphism when `R × R` has the multiplication (1.2),
  `(a₁, b₁)·(a₂, b₂) := (a₁·a₂, a₁·b₂ + a₂·b₁)`. Corollary 1.2, p. 4:
  `α` is an `R`-algebra isomorphism `R[ε] → R^D`.
- Exercise 1.1 (Schanuel), pp. 4–5: with excluded middle, `g(d) = 1` if
  `d ≠ 0` and `g(d) = 0` if `d = 0` defines `g : D → R`; under Axiom 1,
  `D = {0}` is impossible, so there is `d₀ ∈ D` with `d₀ ≠ 0`, and
  `1 = g(d₀) = 0 + d₀·b` squares to `1 = 0`.
- Exercise 1.3, p. 6: `d ∈ D` and `r ∈ R` give `d·r ∈ D`; for
  `d₁, d₂ ∈ D`, `d₁ + d₂ ∈ D` iff `d₁·d₂ = 0`, the direction ⇒ using
  that 2 is invertible.
- I.2, p. 6, standing assumption: `R` satisfies Axiom 1 and `2 ∈ R` is
  invertible.
- Theorem 2.1 with (2.2), p. 7: for any `f : R → R` and `x ∈ R`,
  `f(x + d) = f(x) + d·f′(x) ∀d ∈ D`; (2.2) characterizes `f′(x)`.
- (2.3), p. 7: the theorem below is for subsets `U, V ⊆ R` with
  `x ∈ U ∧ d ∈ D ⇒ x + d ∈ U`.
- Theorem 2.2, pp. 7–8: for `f, g : U → R` and `r ∈ R`,
  (i) `(f + g)′ = f′ + g′`, (ii) `(r·f)′ = r·f′`,
  (iii) `(f·g)′ = f′·g + f·g′`; for `g : V → U` and `f : U → R`,
  (iv) `(f ∘ g)′ = (f′ ∘ g)·g′`; (v) `id′ = 1`; (vi) `r′ ≡ 0`.
- Proposition 2.3, p. 8: for `δ = d₁ + d₂` with `d₁, d₂ ∈ D`,
  `f(x + δ) = f(x) + δ·f′(x) + (δ²/2!) f″(x)`.
- I.3, p. 9, standing assumption: 2, 3, … are invertible in `R` (`R` is
  a ℚ-algebra). P. 10: `D_k := [[x ∈ R | x^{k+1} = 0]]`. Axiom 1′,
  p. 10: for any `k = 1, 2, …` and any `g : D_k → R` there exist unique
  `b₁, …, b_k ∈ R` such that
  `∀d ∈ D_k : g(d) = g(0) + Σ_{i=1}^{k} dⁱ·b_i`. Theorem 3.1, p. 10:
  for any `f : R → R` and `x ∈ R`,
  `f(x + δ) = f(x) + δ·f′(x) + … + (δᵏ/k!) f^{(k)}(x) ∀δ ∈ D_k`. Kock
  proves it for `k = 2` only and refers to the exercises and to his
  reference [32] for larger `k`.
- Exercise 3.1, p. 11: for `d₁, …, d_k ∈ D`, `(d₁ + … + d_k)^q` is `0`
  if `q ≥ k + 1` and `q!·σ_q(d₁, …, d_k)` if `q ≤ k`, with `σ_q` the
  `q`th elementary symmetric polynomial.

Brasca and Clemente, v3, whose statements are the shapes to follow where
Kock leaves a proof out:

- Definition 3.1.1, p. 16: `D_k = {r ∈ R such that r^{k+1} = 0}` for any
  natural number `k`; `D := D₁`.
- Lemma 3.1.5, p. 17: for `x, y ∈ D`, `(x + y)² = 2xy`. Lemma 3.1.6,
  p. 17: for any `k`, `x ∈ D` and `y ∈ R`,
  `(x + y)^{k+1} = (k + 1)xy^k + y^{k+1}`. Lemma 3.1.7, p. 17: for
  `b₀, …, b_{k−1} ∈ D`, `(Σ_{i<k} b_i)^{k+1} = 0`. Lemma 3.1.8, p. 18:
  `(Σ_{i<k} b_i)^k = k!·Π_{i<k} b_i`.
- Definition 3.1.9, p. 18: `R` is 1-Kock–Lawvere if it is nontrivial and
  Kock's Axiom 1 holds; `R` is Kock–Lawvere if it is nontrivial and for
  all `k` and all `g : D_k → R` there exist unique
  `b₀, …, b_{k−1} ∈ R` with `g(d) = g(0) + Σ_{i<k} b_i d^{i+1}` for all
  `d ∈ D_k`. This is Kock's Axiom 1′ with the index shifted by one and
  nontriviality added.
- Definition 4.1.1, p. 19: `∂f(x)` is the unique `b_x` with
  `f_x(d) = f_x(0) + b_x d`, `f_x(d) = f(x + d)`. Proposition 4.1.4,
  p. 19: `b₁d = b₂d` for all `d ∈ D` gives `b₁ = b₂`. Theorem 4.1.5,
  p. 19: `f(x + d) = f(x) + ∂f(x)d`, and `∂f(x)` is characterized by
  this property.
- P. 20: `∂(f·g) = ∂f·g + f·∂g`. Lemma 4.1.6, p. 20: (1) `∂c = 0` for a
  constant `c`; (2) `∂ id = 1`; (3) `∂(f ∘ g)(x) = ∂f(g(x))∂g(x)`;
  (4) `∂(xⁿ) = nx^{n−1}`.
- Lemma 4.1.7, p. 22: for `d₀, d₁ ∈ D`,
  `f(x + d₀ + d₁) = f(x) + ∂f(x)(d₀ + d₁) + ∂²f(x)d₀d₁`.
- Proposition 4.2.2, p. 23, with `R` a ℚ-algebra: for `d₀, …, d_{k−1} ∈ D`
  and `δ = d₀ + ⋯ + d_{k−1}`,
  `f(x + δ) = Σ_{n<k+1} ∂ⁿf(x) δⁿ/n!`.
- Theorem 4.2.3, p. 24, with `R` Kock–Lawvere and a ℚ-algebra: for all
  `x ∈ R` and `δ ∈ D_k`, `f(x + δ) = Σ_{n<k+1} ∂ⁿf(x) δⁿ/n!`. The proof
  runs to p. 26.
- Lemma 2.3.1, p. 16: the existence of a 1-Kock–Lawvere ring contradicts
  excluded middle; its proof first shows `¬(∀d ∈ D, d = 0)` without
  excluded middle.

**Route.**

1. State Axiom 1 as contractibility: for each `g : D → R`, the type of
   `b : R` with `g d = g 0 + d * b` for all `d : D` is contractible. The
   derivative is then the centre of contraction, with no choice axiom.
   This departs from Brasca and Clemente, who need the axiom of unique
   choice in Lean (their Definition 4.1.1 and Remark 4.1.2, p. 19).
2. Cancellation: apply uniqueness to `g d = d * b₁`.
3. Dual numbers as their own type; `α` multiplicative pointwise because
   `d * d = 0`; `α` an equivalence iff Axiom 1.
4. The derivative and (2.2) from the axiom at `g d = f (x + d)`. Each
   rule: expand both sides with (2.2), drop the `d * d` term, cancel `d`.
   The chain rule also uses `d * r ∈ D`.
5. Second order without division: apply (2.2) to `f` and to `f′`
   (Brasca–Clemente's Lemma 4.1.7).
6. The nilpotent identities (Lemmas 3.1.5 to 3.1.8) by induction on `k`.
7. Taylor on sums of `k` nilsquares (Proposition 4.2.2) by induction on
   `k`, from step 4 applied to `f` and `f′` and Lemma 3.1.6.
8. Taylor on `D_k` (Theorem 3.1). Axiom 1′ gives coefficients `b_n` for
   `δ ↦ f(x + δ)` on `D_k`. Show `b_n = f^{(n)}(x)/n!` by strong
   induction on `n`: restrict to `δ` a sum of `n` nilsquares, which lies
   in `D_n ⊆ D_k`; compare with step 7; the lower terms agree by the
   induction hypothesis and the higher powers of `δ` vanish; what is
   left is `b_n·n!·Π d_i = f^{(n)}(x)·Π d_i` by Lemma 3.1.8; cancel the
   `d_i` one at a time and then `n!`. This follows Brasca and Clemente's
   proof (pp. 24–26; p. 24 was read on the rendered page, pp. 25–26 in
   the page text), which needs no symmetric polynomials.
9. Excluded middle. From the axiom and `1 ≠ 0`: not every `d : D` is `0`
   (SDG (0), route step 4). Then: if `d = 0` were decidable on `D`, the
   function `g` of Exercise 1.1 exists, the axiom gives `g d = d * b`,
   and any `d ≠ 0` gives `1 = d * b`, whose square is `1 = 0`; so no
   `d` is `≠ 0`, so by the decision every `d` is `0`, a contradiction.

**Lemmas in build order** (proposed names; all for a commutative ring
`R`).

Sub-node (a1), the axiom:

- `nilsq R`: the type of `d : R` with `d * d = 0`. `nilsq_zero`: `0 ∈ D`.
  `nilsq_mult`: `d ∈ D` gives `d * r ∈ D` (Kock Ex. 1.3). `nilsq_neg`.
  `nilsq_plus`: `d₁, d₂ ∈ D` with `d₁ * d₂ = 0` give `d₁ + d₂ ∈ D`.
- `dualnum A`: pairs `(a, b)` with componentwise addition, the
  multiplication (1.2) and unit `(1, 0)`. `iscommutativering_dualnum`.
  `dualnum_iota a = (a, 0)`, a ring homomorphism;
  `dualnum_eps = (0, 1)`, with `ε * ε = 0`; every element is
  `ι a + ε * ι b`. `dualnum_rec`: for a ring homomorphism `f : A → B`
  and `d : B` with `d * d = 0`, `(a, b) ↦ f a + d * f b` is a ring
  homomorphism; `dualnum_rec_unique`: it is the only one `h` with
  `h ∘ ι = f` and `h ε = d`. (Rows (c) and (e) reuse this file.)
- `IsKockLawvere R`: as in route step 1 (Kock Axiom 1).
- `sdg_cancel`: `(∀ d : D, d * b₁ = d * b₂) → b₁ = b₂`.
- `sdg_alpha : dualnum R → (D → R)`, `(a, b) ↦ (d ↦ a + d * b)`.
  `sdg_alpha_mult`, `sdg_alpha_plus`, `sdg_alpha_one`: `α` preserves the
  operations pointwise (Proposition 1.1; no axiom needed).
  `isequiv_sdg_alpha`: under `IsKockLawvere R` and `Funext`, `α` is an
  equivalence (Corollary 1.2). `iskocklawvere_isequiv_alpha`: the
  converse.
- `sdg_nilsq_not_all_zero`: under the axiom and `1 ≠ 0`,
  `¬ (∀ d : D, d = 0)`.
- `sdg_nilsq_not_decidable`: under the axiom and `1 ≠ 0`,
  `¬ (∀ d : D, (d = 0) + (d ≠ 0))`. This form is not in either source;
  it is the constructive content of Exercise 1.1.
- `sdg_not_excluded_middle`: under the axiom and `1 ≠ 0`, the negation
  of Coq-HoTT's `ExcludedMiddle_type` (Exercise 1.1; Lemma 2.3.1).

Sub-node (a2), the derivative, under `IsKockLawvere R`:

- `sdg_deriv f x`: the centre of the contraction at `g d = f (x + d)`.
- `sdg_taylor_one`: `f (x + d) = f x + d * sdg_deriv f x` for `d : D`
  (Theorem 2.1).
- `sdg_deriv_unique`: if `f (x + d) = f x + d * r` for all `d : D` then
  `r = sdg_deriv f x`.
- `sdg_deriv_plus`, `sdg_deriv_scalar`, `sdg_deriv_mult`,
  `sdg_deriv_compose`, `sdg_deriv_id`, `sdg_deriv_const`: Theorem 2.2
  (i) to (vi), for functions `R → R`.
- `sdg_deriv_npow`: the derivative of `x ↦ x^(n+1)` at `x` is
  `of_nat (n + 1) * x^n` (Lemma 4.1.6 (4), written without `n − 1`).
- Later, if wanted: the same rules for `f : U → R` with `U` closed under
  `x ↦ x + d` (Kock's (2.3)).

Sub-node (a3), second order and nilpotent arithmetic:

- `nilsq_plus_sq`: for `x, y ∈ D`, `(x + y)² = 2xy` (3.1.5).
- `nilsq_plus_npow`: for `x ∈ D`,
  `(x + y)^(k+1) = of_nat (k + 1) * (x * y^k) + y^(k+1)` (3.1.6).
- `nilsq_sum_npow_zero`: for `b : nat → R` with every `b i ∈ D`,
  `(Σ_{i<k} b i)^(k+1) = 0` (3.1.7).
- `nilsq_sum_npow`: `(Σ_{i<k} b i)^k = of_nat (k!) * Π_{i<k} b i`
  (3.1.8).
- `sdg_deriv_iter n f`: the `n`th derivative, by recursion on `n`.
- `sdg_taylor_two_add`: `f (x + d₀ + d₁) = f x + f′ x * (d₀ + d₁) +
  f″ x * (d₀ * d₁)` (Lemma 4.1.7; no division).
- `sdg_cancel_prod`: if `(Π_{i<n} d i) * a = (Π_{i<n} d i) * b` for all
  families `d` of nilsquares, then `a = b`.
- `sdg_taylor_sum`: under `∀ n, ring_unit (of_nat (n + 1))`, for `δ` a
  sum of `k` nilsquares,
  `f (x + δ) = Σ_{n<k+1} f^{(n)} x * δ^n / n!` (Proposition 4.2.2). Read
  from the proof on p. 23: it uses only Axiom 1 and the inverses of
  `n!`, not Axiom 1′.

Sub-node (a4), Axiom 1′ and Theorem 3.1:

- `nilsq_nbhd R k`: the type of `d` with `d^(k+1) = 0`.
  `nilsq_nbhd_incl`: `D_k ⊆ D_l` for `k ≤ l` (Lemma 3.1.4, p. 17). A sum
  of `k` nilsquares is in `D_k` (from `nilsq_sum_npow_zero`).
- `IsKockLawvereAll R`: for every `k` and `g : D_k → R`, the type of
  coefficient families `b` with `g d = g 0 + Σ_{i<k} b i * d^(i+1)` for
  all `d : D_k` is contractible (Axiom 1′, in Brasca and Clemente's
  indexing).
- `iskocklawvere_all`: `IsKockLawvereAll R → IsKockLawvere R` (the case
  `k = 1`).
- `sdg_taylor`: under `IsKockLawvereAll R` and
  `∀ n, ring_unit (of_nat (n + 1))`, for `δ : D_k`,
  `f (x + δ) = Σ_{n<k+1} f^{(n)} x * δ^n / n!` (Kock Theorem 3.1;
  Brasca–Clemente Theorem 4.2.3).

**Already in Quince.**

- `Hierarchy/Ring.v`: `IsRing`, `IsCommutativeRing`, `ring_mult_0_l`,
  `ring_mult_0_r`, `ring_neg_mult_l`. `Hierarchy/Monoid.v`:
  `IsSemiGroup` carries `sg_set : IsHSet A`, so the carrier of a ring is
  a set, and `d * d = 0` is a proposition.
- `Hierarchy/Power.v`: `npow`, `npow_succ`, `npow_add`,
  `npow_mult_distrib`. `Hierarchy/OrderedRing.v`: `of_nat` (a fixpoint
  over `Plus`, `Zero`, `One`), `of_nat_add`, `of_nat_mul`.
- `Hierarchy/RangeSum.v`: `sum_range f n` and `prod_range f n` over
  `f : nat → A`, with `sum_range_mult_l`, `sum_range_plus`,
  `sum_range_ext`. `Combinatorics/Factorial.v`: `factorial`.
  `Combinatorics/Binomial.v`: `binomial_theorem` with `binom_term`; the
  identities of sub-node (a3) are shorter by direct induction than
  through it.
- `Algebra/RingUnits.v`: `ring_unit x := {u : A & u * x = 1}` and
  `ishprop_ring_unit`. Use `ring_unit (of_nat 2)` for "2 is invertible"
  and `∀ n, ring_unit (of_nat (n + 1))` for "`R` is a ℚ-algebra".
- `Hierarchy/CRingTactic.v`: the tactic `cring_paths` for the ring
  identities. `Algebra/RingHom.v`: `IsRingHom`, `ringhom_zero`,
  `ringhom_npow`, `isringhom_compose`.
- `Algebra/ProductRing.v`: `mult_prod` is the componentwise product on
  `A * B`. The multiplication (1.2) is a different one on the same
  carrier, so `dualnum A` must be its own record, not `A * A`.
- `Algebra/Module.v`: `plus_pointwise` on function types. No pointwise
  ring instance on `X → R` was found (`isring_pointwise` does not
  exist), so state Proposition 1.1 pointwise.
- Coq-HoTT's `ExcludedMiddle_type` is what Quince uses in statements
  about excluded middle (`Hierarchy/UniverseAutomorphismsLEM.v`).
- `Algebra/Nilpotent.v`: `IsNilpotent` is taken, for groups. Do not use
  that name for ring elements.
- Missing: `nilsq`, dual numbers, the class. Nothing in `theories/` or
  the other sections' map files states any of this row
  (`theories/Synthetic/` holds only a README).

**Obstacles.**

- The trivial ring satisfies Kock's Axiom 1. Brasca and Clemente put
  nontriviality into their definition (3.1.9); Quince's `IsRing` allows
  the trivial ring. Keep the class as Kock's axiom and take `1 ≠ 0` as a
  separate hypothesis in the three lemmas that need it.
- The section's preamble says no file here takes `ExcludedMiddle`.
  `sdg_not_excluded_middle` names excluded middle only to refute it. If
  that is unwanted, `sdg_nilsq_not_decidable` says the same without the
  name.
- Which results need division. Kock assumes 2 invertible throughout I.2,
  but Theorems 2.1 and 2.2 do not use it, and Brasca and Clemente prove
  them for a 1-Kock–Lawvere ring alone (their section 4.1). Division
  enters at Proposition 2.3 (`δ²/2!`) and Theorem 3.1. Lemma 4.1.7 is
  the division-free form of Proposition 2.3.
- Proposition 4.2.2 also has a division-free form:
  `f (x + d₀ + ⋯ + d_{k−1})` is the sum over subsets `S` of the indices
  of `f^{(|S|)} x * Π_{i∈S} d_i`, by the same induction; Kock's
  Exercise 3.1 turns it into the form with factorials. Neither source
  states it; build it only if the factorial form proves awkward.
- `IsKockLawvere R` is a proposition under `Funext`. Proving and using
  it needs no `Funext`; `isequiv_sdg_alpha` does, to compare functions
  on `D`.
- For `IsKockLawvereAll`, uniqueness of a coefficient family is equality
  of functions. Either index the family by `Fin k` and accept `Funext`,
  or state uniqueness pointwise.
- Pitfalls that apply: `universes-diagnosis.md`, "Where a statement is
  written fixes its levels" (a class hypothesis in a section `Context`
  fixes universes for the section; if a later lemma fails to unify, take
  the hypothesis as an argument of each lemma); `ring-paths.md`
  (`cring_paths` treats a `set` name and its body as different atoms, so
  rewrite `d * d = 0` before calling it).

**Split.**

- (a1) `Algebra/DualNumbers.v` and the axiom: `nilsq`, `dualnum`,
  `IsKockLawvere`, cancellation, `α`, the three excluded-middle lemmas.
  Kock I.1, pp. 2–6; Brasca–Clemente Lemma 2.3.1, p. 16, and Remark
  3.1.10, p. 18. Row (0)'s sub-node (0b) follows it.
- (a2) The derivative and its rules. Kock Theorems 2.1 and 2.2, pp. 7–8;
  Brasca–Clemente Definition 4.1.1 to Lemma 4.1.6, pp. 19–22.
- (a3) Nilpotent arithmetic, second order, Taylor on sums of nilsquares.
  Brasca–Clemente Lemmas 3.1.5 to 3.1.8, pp. 17–18, Lemma 4.1.7, p. 22,
  Proposition 4.2.2, pp. 23–24; Kock Proposition 2.3, p. 8, Exercise
  3.1, p. 11.
- (a4) `D_k`, Axiom 1′, Theorem 3.1. Kock p. 10; Brasca–Clemente
  Definition 3.1.9, p. 18, Theorem 4.2.3, pp. 24–26.
- Not in the row, a possible (a5): several variables, Kock I.4 and I.5
  (pp. 12–17), Brasca–Clemente section 5 (pp. 26–31). These pages were
  read in the page text only.

**Faults in the source.** None that affects a statement. Two things a
session should know, both read on the rendered pages:

- Kock's standing assumption in I.2 (2 invertible, p. 6) is stronger
  than Theorems 2.1 and 2.2 need; see Obstacles.
- Kock proves Theorem 3.1 only for `k = 2` (p. 10). His reference [32]
  for the general case was not available; Brasca and Clemente's proof
  covers it.

**Checked against.** Kock, pp. 2–8, 10–11 (rendered pages), pp. 9, 12–17
(page text); Brasca and Clemente, pp. 16–20, 22–24 (rendered pages), pp.
25–31 (page text). The Quince declarations named were found by `git grep` at
`1fdfd005`; nothing was typechecked.

## SDG (b)

Ready after (a1) for tangent vectors, infinitesimal linearity and vector
fields. Microlinearity needs section 9's row "Weil algebras" for its
definitions.

**Statements.** Kock, 2nd ed., part I:

- I.6, p. 18: `D(n) = [[(x₁, …, xₙ) ∈ Rⁿ | x_i·x_j = 0 ∀i, j = 1, …, n]]`
  and `D_k(n) = [[(x₁, …, xₙ) ∈ Rⁿ | the product of any k + 1 of the x_i
  is zero]]`; `D(n) = D₁(n)`.
- (6.2) and (6.3), p. 19: `incl_i : D → D(n)`, `d ↦ (0, …, d, …, 0)`
  with `d` in the `i`th place; `Δ : D → D(n)`, `d ↦ (d, d, …, d)`.
- Axiom 1″, p. 20: for any `k = 1, 2, …` and any `n = 1, 2, …`, any map
  `D_k(n) → R` is uniquely given by a polynomial with coefficients from
  `R` in `n` variables and of total degree `≤ k`.
- Definition 6.3, p. 20: `M` is infinitesimally linear if for each
  `n = 2, 3, …` and each `n`-tuple of maps `t_i : D → M` with
  `t₁(0) = … = t_n(0)` there exists a unique `l : D(n) → M` with
  `l ∘ incl_i = t_i` (`i = 1, …, n`).
- Proposition 6.4, p. 20 (proof p. 21): Axiom 1″ implies that `R` is
  infinitesimally linear.
- Exercise 6.5, p. 23: infinitesimally linear objects are closed under
  finite inverse limits, and `M^X` is infinitesimally linear if `M` is.
- Definition 7.1, p. 24: a tangent vector to `M` with base point
  `x ∈ M` is a map `t : D → M` with `t(0) = x`. Same page: the tangent
  bundle is `M^D` with `π : M^D → M`, `π(t) = t(0)`; its fibre over `x`
  is the tangent space `T_xM`; `f : M → N` gives `f^D : M^D → N^D`,
  `f^D(t) = f ∘ t`; and `(r·t)(d) := t(r·d)` for `r ∈ R`.
- (7.1), p. 25: for `M` infinitesimally linear and `t₁, t₂` tangent at
  `x`, with `l : D(2) → M` the unique map such that `l ∘ incl_i = t_i`,
  `(t₁ + t₂)(d) = l(d, d)`. Proposition 7.2, p. 25: with this addition
  and the multiplication by scalars each `T_xM` is an `R`-module, and
  for `f : M → N` between infinitesimally linear objects `f^D`
  restricts to an `R`-linear map `T_xM → T_{f(x)}N`.
- I.8, p. 28: a vector field on `M` is any of the three equivalent data
  (8.1) `ξ̂ : M → M^D` with `ξ̂(m)(0) = m ∀m ∈ M`; (8.2)
  `ξ : M × D → M` with `ξ(m, 0) = m ∀m ∈ M`; (8.3) `ξ̌ : D → M^M` with
  `ξ̌(0) = id_M`.
- Proposition 8.1 with (8.4), p. 29: for `M` infinitesimally linear, a
  vector field `X : M × D → M` and `m ∈ M`,
  `∀(d₁, d₂) ∈ D(2) : X(X(m, d₁), d₂) = X(m, d₁ + d₂)`. P. 30: the proof
  uses only the uniqueness clause of infinitesimal linearity.
- Corollary 8.2, p. 30: `∀d ∈ D : X(X(m, d), −d) = m`; each
  infinitesimal transformation `X̌(d) : M → M` is invertible with
  inverse `X̌(−d)`.
- P. 30: `(f·X)(m, d) := X(m, f(m)·d)` for `f : M → R`. Proposition
  8.3: for `M` infinitesimally linear, the vector fields on `M` form a
  module over the ring `R^M`.
- Appendix D, pp. 216–217: `M` perceives a cocone `X_i → X` as a colimit
  diagram if `M^X → M^{X_i}` is a limit cone; `M` is micro-linear if it
  perceives as colimits all cocones that arise by `Spec_R` from finite
  limit diagrams of Weil algebras. Proposition D.1, p. 217: for `k` a
  field, Axiom 1^W_k, or Axiom 2_k, imply that `R` is microlinear.

Myers, v1, for the same notions in homotopy type theory:

- Definition 4.1.8, p. 32: `T_xX :≡ (v : D → X) × (v(0) = x)`.
- Definition 4.1.1, p. 31: a Weil algebra over `R` is an augmented
  finitely presented `R`-algebra `π : W → R` whose augmentation ideal is
  finitely generated and nilpotent.
- Definition 4.2.10, p. 34: a commuting square of types with corners
  `A, C, B, D` is an `X`-pushout if the square of `X^D, X^C, X^B, X^A`
  given by precomposition is a pullback. Definitions 4.2.11 and 4.2.12,
  p. 35: an infinitesimal `R`-pushout is a crisp commuting square of
  pointed maps between infinitesimal varieties that is an `R`-pushout;
  `X` is microlinear if every infinitesimal `R`-pushout is an
  `X`-pushout.
- Definition 4.2.16, p. 36: `X` is infinitesimally linear if the squares
  from `X^{D(n+m)}` to `X^{D(n)}` and `X^{D(m)}` over `X` are pullbacks
  for all `n` and `m`. Remark 4.2.17: microlinear types are
  infinitesimally linear. Theorem 4.2.19: for `X` infinitesimally
  linear, each `T_xX` has the structure of an `R`-module, even if `X`
  is not a set.

**Route.**

1. `D(n)`, the inclusions and the diagonal. Sums: for `x ∈ D(n)`,
   `Σ x_i ∈ D`; in particular `d₁ + d₂ ∈ D` for `(d₁, d₂) ∈ D(2)`, with
   no division.
2. Tangent vectors as pointed maps `D → M`; the bundle equivalence
   `(D → M) ≃ {x : M & T_x M}`; `f ∘ t`; the scalar action, which needs
   `r * d ∈ D`. None of this needs the axiom.
3. Infinitesimal linearity in equivalence form: for every `n`, the map
   from `D(n) → M` to `{x : M & Fin n → T_x M}`, `l ↦ (l 0, i ↦ l ∘
   incl_i)`, is an equivalence. For a set `M` and `n ≥ 2` this unfolds
   to Kock's Definition 6.3. It departs from Kock's wording so that it
   also makes sense for a type that is not a set, as Myers's Definition
   4.2.16 does; the two should agree by induction on `n`, which was not
   proved here.
4. Addition by gluing and diagonalising. The module laws for a set `M`,
   each by uniqueness of a glued map: commutativity by swapping the two
   coordinates of `D(2)`; associativity through `D(3)` (Kock's proof,
   pp. 25–26); zero the constant map; `(r + s)·t = r·t + s·t` from
   `l(d₁, d₂) = t(r·d₁ + s·d₂)`, which is defined because
   `(r·d₁ + s·d₂)² = 0` on `D(2)`; `r·(t₁ + t₂)` from
   `l(r·d₁, r·d₂)`.
5. Vector fields as sections `∀ m, T_m M`, Kock's (8.1); (8.2) and (8.3)
   by currying. Proposition 8.1: both sides are maps on `D(2)` with the
   same restrictions along `incl₁` and `incl₂`. Corollary 8.2 from
   `(d, −d) ∈ D(2)`.
6. `R` itself: under the case `k = 1` of Axiom 1″ (every map `D(n) → R`
   is `x ↦ a + Σ x_i·b_i` for unique `a` and `b_i`), `R` is
   infinitesimally linear and `T_x R ≃ R`. Kock states Proposition 6.4
   with the whole of Axiom 1″; that `k = 1` suffices is a reading of the
   argument, not his statement.
7. Microlinearity: after Weil algebras exist, define it following Myers
   and show it implies infinitesimal linearity.

**Lemmas in build order** (proposed names).

Sub-node (b1), no axiom:

- `nilsq_cross R n`, `nilsq_cross_incl i`, `nilsq_cross_diag`,
  `nilsq_cross_sum` (`Σ x_i ∈ D`).
- `sdg_tangent M x`: maps `t : D → M` with `t 0 = x`.
  `sdg_tangent_bundle_equiv`: `(D → M) ≃ {x : M & sdg_tangent M x}`.
  `sdg_tangent_map f`: `t ↦ f ∘ t`, from `T_x M` to `T_{f x} N`,
  functorial. `sdg_tangent_scale r t`: `d ↦ t (r * d)`, with
  `1·t = t`, `(r * s)·t = r·(s·t)` and `0·t` the constant map.
- `sdg_vector_field M`: `∀ m : M, sdg_tangent M m`.
  `sdg_vector_field_uncurry`, `sdg_vector_field_flow`: the equivalences
  with (8.2) and (8.3). `sdg_vector_field_scale f X`:
  `(f·X)(m, d) = X(m, f m * d)`.

Sub-node (b2), infinitesimal linearity, for a set `M`:

- `IsInfLinear M`: route step 3.
- `sdg_glue`: the inverse of the restriction map; `sdg_glue_incl`,
  `sdg_glue_unique`.
- `sdg_tangent_plus`: `(t₁ + t₂)(d) = l(d, d)`.
  `isleftmodule_sdg_tangent`: `T_x M` is a left `R`-module (Proposition
  7.2). `ismodulehom_sdg_tangent_map`: `f ∘ −` is linear on tangent
  spaces.
- `isinflinear_prod`, `isinflinear_arrow`: closure under products and
  under `X → M` (Exercise 6.5).
- `sdg_flow_add`: Proposition 8.1. `sdg_flow_neg`: Corollary 8.2.
  `isequiv_sdg_flow`: `m ↦ X(m, d)` is an equivalence.
- `isleftmodule_sdg_vector_field`: Proposition 8.3, over the ring of
  functions `M → R` if a pointwise ring instance is added, or else as
  the stated laws.

Sub-node (b3), the line:

- `IsKockLawvereCross R`: for every `n` and `g : D(n) → R`, the type of
  `b : Fin n → R` with `g x = g 0 + Σ_i x_i * b_i` for all `x : D(n)` is
  contractible (Axiom 1″ at `k = 1`).
- `iskocklawvere_cross`: it implies `IsKockLawvere R`.
- `isinflinear_line`: `IsKockLawvereCross R → IsInfLinear R`
  (Proposition 6.4).
- `sdg_tangent_line_equiv`: `T_x R ≃ R`, `t ↦` its coefficient, linear.

Sub-node (b4), microlinearity, after section 9's row "Weil algebras":

- **The definition.** Myers's Definition 4.2.11 (p. 35) asks for a
  *crisp* square, which Quince cannot state. Take the squares' data from
  a coefficient ring `k` with a ring map `φ : k → R`, and fix `k` to be
  the integers. A `WeilSquare` over `k` holds four Weil presentations
  over `k` (section 9's `IsWeilPresentation`), four homomorphisms
  between them that preserve the augmentations, and the fact that the
  two composites agree on generators. `weil_spec_square φ w` is its
  square of spectra in `R`, the solutions through `φ`. `IsXPushout X s`
  is Definition 4.2.10 (p. 34): the gap map from `X^{V₄}` to the
  pullback of `X^{V₂}` and `X^{V₃}` over `X^{V₁}` is an equivalence. The
  pullback is stated with a pointwise homotopy, so the map needs no
  `Funext`. `IsMicrolinearOver φ X`: `X` sees as a pushout every Weil
  square over `k` that `R` sees as a pushout. `IsMicrolinear R X` is
  that at `k := int_cring` and `φ := of_int`.
- **Why the integers.** Kock's Weil algebras have structure constants in
  a ring `k` given from outside the theory (pp. 61–62), and his suitable
  cocones are `Spec_R` of diagrams of such algebras (p. 217). "Crisp"
  plays that part in Myers's type theory. In Rocq, a presentation over
  the integers is such data: its coefficients are numerals. Dropping
  "crisp" gives the condition over `R` itself (`k := R`, `φ := idmap`).
  That condition asks more of `X` and implies the integer one
  (`ismicrolinear_int_of_line`). Nothing in this row or section 29
  needs it.
- **What the integer form keeps.** `R` is microlinear, because the
  definition asks nothing of it (`ismicrolinear_line`, proved). The
  class is closed under products, function types and dependent
  products, as Kock says of inverse limits and exponentials (p. 218).
  The square of Lemma 4.2.15 has integer data: `dpres n` is
  `weil_pres (weil_zero_consts int_cring n)`, whose points are `D(n)`
  (`weil_zero_spec_iff`), and `cross_square n m` is the square of
  `*`, `D(n)`, `D(m)` and `D(n + m)`. So Remark 4.2.17 holds
  (`isinflinear_microlinear`, proved from Lemma 4.2.15 as a
  hypothesis). Lemma 4.2.15's proof uses only the Kock–Lawvere axiom
  for `D(n)`, `D(m)` and `D(n + m)` (p. 35), which is (b3)'s
  `IsKockLawvereCross`; it needs nothing of row (e).
- **What it loses.** Squares whose constants are crisp reals that are not
  integers, such as Weil algebras with irrational structure constants.
  Myers also uses crispness for his descent theorems: crisp
  infinitesimal varieties are `ℑ`-connected (Lemma 4.3.4, p. 37), which
  Lemma 4.3.11 and Theorem 4.3.13 (pp. 39–40) use. Those need the
  modality `ℑ` and his Axiom 4, which Quince does not have.
- **When `R` contains `Q`.** A square of Weil algebras over `Q` is
  isomorphic over `R` to one over the integers (argued here; no work
  read says it). Multiply each algebra's generators by a whole number
  that clears the denominators: first the corner `V₁`, then `V₂` and
  `V₃`, then `V₄`, so that each map's images become integral. So for
  squares the integer form is Kock's Appendix D at `k = Q`, with
  Myers's clause that `R` sees the square as a pushout. Myers states
  the definition for squares only; Kock takes all finite limit
  diagrams.

```coq
Record Square := {
  sq_V1 : Type ; sq_V2 : Type ; sq_V3 : Type ; sq_V4 : Type ;
  sq_f12 : sq_V1 -> sq_V2 ; sq_f13 : sq_V1 -> sq_V3 ;
  sq_g24 : sq_V2 -> sq_V4 ; sq_g34 : sq_V3 -> sq_V4 ;
  sq_comm : forall v, sq_g24 (sq_f12 v) = sq_g34 (sq_f13 v) }.
Definition sq_gap (s : Square) (X : Type)
  : (sq_V4 s -> X)
    -> {a : sq_V2 s -> X & {b : sq_V3 s -> X & forall v, a (sq_f12 s v) = b (sq_f13 s v)}}
  := fun h => (h o sq_g24 s; (h o sq_g34 s; fun v => ap h (sq_comm s v))).
Definition IsXPushout (X : Type) (s : Square) : Type := IsEquiv (sq_gap s X).

Section WeilSquares.
  Context {k R : CommutativeRing} (phi : k -> R) `{!IsRingHom phi}.
  (* A homomorphism eta -> xi, as a solution of eta in xi's ring, maps
     the points of xi in R to points of eta; defined, no axiom. *)
  Definition weil_spec_map {xi eta : RingPresentation k}
    (b : rpres_sol eta (rpres_const xi)) : rpres_sol xi phi -> rpres_sol eta phi.
  Record WeilSquare := {
    ws1 : RingPresentation k ; ws2 : RingPresentation k ;
    ws3 : RingPresentation k ; ws4 : RingPresentation k ;
    ws_weil1 : IsWeilPresentation ws1 ; ws_weil2 : IsWeilPresentation ws2 ;
    ws_weil3 : IsWeilPresentation ws3 ; ws_weil4 : IsWeilPresentation ws4 ;
    ws_h21 : rpres_sol ws2 (rpres_const ws1) ; ws_h31 : rpres_sol ws3 (rpres_const ws1) ;
    ws_h42 : rpres_sol ws4 (rpres_const ws2) ; ws_h43 : rpres_sol ws4 (rpres_const ws3) ;
    ws_pt21 : forall i, @rpres_aug k ws1 ws_weil1 (ws_h21.1 i) = 0 ;
    ws_pt31 : forall i, @rpres_aug k ws1 ws_weil1 (ws_h31.1 i) = 0 ;
    ws_pt42 : forall i, @rpres_aug k ws2 ws_weil2 (ws_h42.1 i) = 0 ;
    ws_pt43 : forall i, @rpres_aug k ws3 ws_weil3 (ws_h43.1 i) = 0 ;
    ws_comm : forall i, rpres_rec ws2 (rpres_const ws1) ws_h21 (ws_h42.1 i)
                        = rpres_rec ws3 (rpres_const ws1) ws_h31 (ws_h43.1 i) }.
  Lemma weil_spec_comm `{Funext} (w : WeilSquare) (c : rpres_sol (ws1 w) phi)
    : weil_spec_map (ws_h42 w) (weil_spec_map (ws_h21 w) c)
      = weil_spec_map (ws_h43 w) (weil_spec_map (ws_h31 w) c).
  Definition weil_spec_square `{Funext} (w : WeilSquare) : Square
    := {| sq_V1 := rpres_sol (ws1 w) phi ; sq_V2 := rpres_sol (ws2 w) phi ;
          sq_V3 := rpres_sol (ws3 w) phi ; sq_V4 := rpres_sol (ws4 w) phi ;
          sq_f12 := weil_spec_map (ws_h21 w) ; sq_f13 := weil_spec_map (ws_h31 w) ;
          sq_g24 := weil_spec_map (ws_h42 w) ; sq_g34 := weil_spec_map (ws_h43 w) ;
          sq_comm := weil_spec_comm w |}.
  Definition IsMicrolinearOver `{Funext} (X : Type) : Type
    := forall w : WeilSquare,
         IsXPushout R (weil_spec_square w) -> IsXPushout X (weil_spec_square w).
  Theorem ismicrolinear_line `{Funext} : IsMicrolinearOver R.
  Proof. intros w h. exact h. Qed.
  Theorem ismicrolinear_arrow `{Funext} (A X : Type)
    : IsMicrolinearOver X -> IsMicrolinearOver (A -> X).
  Theorem ismicrolinear_prod `{Funext} (X Y : Type)
    : IsMicrolinearOver X -> IsMicrolinearOver Y -> IsMicrolinearOver (X * Y).
  Theorem ismicrolinear_forall `{Funext} (A : Type) (X : A -> Type)
    : (forall a, IsMicrolinearOver (X a)) -> IsMicrolinearOver (forall a, X a).
  Definition dpres (n : nat) : RingPresentation k := weil_pres (weil_zero_consts k n).
  (* D(n + m) -> D(n) on algebras: the first n generators to the
     generators, the rest to 0, through equiv_fin_add n m. *)
  Definition dpres_proj_l (n m : nat) : rpres_sol (dpres (n + m)) (rpres_const (dpres n)).
  Definition dpres_proj_r (n m : nat) : rpres_sol (dpres (n + m)) (rpres_const (dpres m)).
  Definition cross_square `{Funext} (n m : nat) : WeilSquare.
  Definition IsInfLinearSq `{Funext} (X : Type) : Type
    := forall n m, IsXPushout X (weil_spec_square (cross_square n m)).
  Theorem isinflinear_microlinear `{Funext} (X : Type)
    (hR : forall n m, IsXPushout R (weil_spec_square (cross_square n m)))
    : IsMicrolinearOver X -> IsInfLinearSq X.
  Proof. intros hX n m. exact (hX _ (hR n m)). Qed.
End WeilSquares.

Definition weil_square_base `{Funext} {k k' : CommutativeRing} (psi : k -> k') `{!IsRingHom psi}
  : @WeilSquare k -> @WeilSquare k'.
Theorem ixpushout_weil_square_base `{Funext} {k k' R : CommutativeRing} (psi : k -> k')
  `{!IsRingHom psi} (phi : k' -> R) `{!IsRingHom phi} (X : Type) (w : @WeilSquare k)
  : IsXPushout X (@weil_spec_square k R (phi o psi) (isringhom_compose psi phi) _ w)
    <-> IsXPushout X (weil_spec_square phi (weil_square_base psi w)).
Theorem ismicrolinear_int_of_line `{Funext} (R : CommutativeRing) (X : Type)
  : IsMicrolinearOver (R := R) idmap X
    -> IsMicrolinearOver (k := int_cring) (R := R) (of_int (A := R)) X.
Definition IsMicrolinear `{Funext} (R : CommutativeRing) (X : Type) : Type
  := IsMicrolinearOver (k := int_cring) (R := R) (of_int (A := R)) X.
```

`weil_square_base` sends each presentation to section 9's
`rpres_base ψ ξ`; `rpres_base_sol` gives the equivalence of spectra
behind `ixpushout_weil_square_base`. That `IsInfLinearSq X` agrees with
(b2)'s `IsInfLinear` for a set `X` should follow by induction on `n`; it
was not proved here.

**Already in Quince.**

- From row (a): `nilsq`, `nilsq_mult`, `nilsq_neg` (proposed there).
- `Hierarchy/Fin.v`: `Fin n`. `Combinatorics/ListSum.v`: `sum_fin n f`
  for `f : Fin n → A`. `Algebra/FreeModule.v`: `fvec` (`Fin n → R`).
- `Algebra/Module.v`: `IsLeftModule R M` over a `Scalar R M` operation.
  `Algebra/ModuleHom.v`: `IsModuleHom`.
- `Differential/Tangent.v`: `tangent_space` is the classical tangent
  space of a manifold with an atlas. The name is taken and the notion
  is different; the proposals above use `sdg_tangent`.
- Missing: everything in this row. Weil algebras and presented rings
  are section 9's rows "Weil algebras" and "Presented commutative
  rings".

**Obstacles.**

- With `D(n)` as functions `Fin n → R`, `incl_i 0` equals the zero
  family only up to `Funext`. Either accept `Funext` in `IsInfLinear`
  or define `D(n)` by recursion as nested pairs.
- For a type `M` that is not a set, "the same restrictions" must
  include the base-point paths, and `T_x M` need not be a set, so
  `IsLeftModule` does not apply. State sub-node (b2) for sets `M`;
  Myers's Theorem 4.2.19 is the general statement and is out of reach
  without Lawvere theories.
- Kock's Definition 6.3 starts at `n = 2`. In the equivalence form
  `n = 0` and `n = 1` hold trivially, so quantify over all `n`.
- Axiom 1 alone is not shown to make `R` infinitesimally linear: Kock's
  Proposition 4.1 (p. 12, read in the page text only) treats maps on
  `Dⁿ`, and `D(n)` is a proper subobject of `Dⁿ`. Hence the separate
  hypothesis `IsKockLawvereCross`.
- Myers's Definition 4.2.11 asks for a crisp square, a notion of
  cohesive type theory that Quince cannot state. Sub-node (b4) takes
  the squares' data from the integers instead, and says why.
- No file takes `ExcludedMiddle`.

**Split.** (b1), (b2), (b3), (b4) as above, in that order. (b1) and (b2)
need only (a1)'s `nilsq`; (b3) needs (a1)'s class; (b4) needs section
9's row "Weil algebras".
Locators: (b1) Kock pp. 18–19, 24, 28; (b2) Kock pp. 20, 23, 25–26,
29–30; (b3) Kock pp. 20–21; (b4) Kock pp. 216–218, Myers pp. 31–36.

**Faults in the source.**

- Not a fault in Kock, but in the row's citation: the row cites "Kock,
  part I" for microlinear types. Part I has only infinitesimal linearity
  (Definition I.6.3, p. 20). Microlinearity is Appendix D, pp. 216–218,
  added in 2006. The definition and the appendix were read on the
  rendered pp. 20, 216 and 217; Kock's note 8 to Definition 6.3 (p. 93,
  page text) says the notion was subsumed into microlinearity and points
  to Appendix D.
- Myers, proof of Theorem 4.2.19, p. 36: the last sentence says the
  construction makes `T_xX` a model of the Lawvere theory of
  `R`-algebras; the theorem and the introduction (p. 7) say
  `R`-modules. Read on the rendered p. 36; the corrected word is
  "modules".
- Myers, proof of Lemma 4.2.14, p. 35: "If `x ∈ 𝔻(n)`, we will show
  that `f(x) ∈ ℝᵐ`"; the corrected claim is `f(x) ∈ 𝔻(m)`, which the
  next lines prove. The lemma's statement prints `fgFreeMod)ℝ` with a
  stray parenthesis. Read on the rendered p. 35.

**Checked against.** Kock, pp. 18–20, 24–25, 28–30, 216–217 (rendered
pages), pp. 12, 21, 23, 26, 93, 218 (page text); Myers, pp. 31–32, 34–36
(rendered pages), pp. 7, 24, 33, 37, 39–40 (page text); for sub-node (b4),
also Kock, pp. 61–62 (page text). The Quince declarations named were found
by `git grep` at `1fdfd005`. Sub-node (b4)'s statements typecheck, with
their proofs `Admitted` unless shown, against `2c4ebfcd` and section 9's
proposed declarations, in a scratch file outside the repository; nothing
else was typechecked.

## SDG (c)

Blocked on section 9's rows "Presented commutative rings", "Finitely
presented algebras" and "Weil algebras". The categorical side
(presheaves, exponentials, the Yoneda lemma) is present, and a first
model over all commutative rings of a universe needs only (a1)'s dual
numbers.

**Statements.** The row's own statement: in presheaves on the opposite
of finitely presented commutative rings, with `R` the forgetful presheaf
and `D` the representable of `Z[ε]`, `R × R ≅ R^D`, and likewise for
every Weil algebra. Its sources:

Kock, 2nd ed., part III, section 1:

- Pp. 129–130 (page text): the models are categories `Set^𝓡` for a
  small category `𝓡` of rings, with `R` the forgetful functor
  `𝓡 → Set`, a ring object argumentwise.
- Pp. 130–131: `B ∈ FGT_k` is stable with respect to `𝓡` if `B′ ∈ 𝓡`
  implies `B′ ⊗_k B ∈ 𝓡`, where `⊗_k` is the coproduct of `k`-algebras.
- Lemma 1.1, p. 131: if `B` is stable, then for any `B′ ∈ 𝓡`,
  `y(B′) × Spec_R(B) ≅ y(B′ ⊗_k B)`.
- (1.1) and Theorem 1.2, p. 131: for `B ∈ FGT_k` stable with respect to
  `𝓡`, the map `ν_{B,C} : Hom_{R-Alg}(R^{Spec_R(B)}, C) → Spec_C(B)` is
  an isomorphism for all `C ∈ R-Alg`.
- Corollary 1.3, p. 133: with `𝓡 = FPT_k` (finitely presented
  `k`-algebras), `Set^𝓡` with `R` the forgetful functor satisfies
  Axiom 2_k and in particular Axiom 1^W_k.
- Proposition 1.4 with (1.5), p. 133: if a coproduct `B + B′` exists in
  `𝓡` for every `B′ ∈ 𝓡`, then `(F^{yB})(B′) = F(B + B′)` for any
  `F ∈ Set^𝓡`.

Kock, part I, section 16, for Weil algebras:

- P. 61: a Weil algebra structure on `kⁿ` is a `k`-bilinear
  `μ : kⁿ × kⁿ → kⁿ` making `kⁿ` a commutative `k`-algebra with unit
  `(1, 0, …, 0)`, such that the set `I` of elements with first
  coordinate zero is an ideal with `Iⁿ = 0`. Its structure constants are
  given by `μ(e_j, e_k) = Σ_{i=1}^{n} γ_ijk e_i`.
- P. 62: `R ⊗ W := (Rⁿ, μ_R)`, with `μ_R` given by the same constants
  (16.1). (16.3): `hom_{R-Alg}(R ⊗ W, C) ≅ Spec_C(W)`.
- P. 64: Axiom 1^W_k: for any Weil algebra `W` over `k`, the
  `R`-algebra homomorphism `α : R ⊗ W → R^{Spec_R(W)}` is an
  isomorphism. It implies Axiom 1 (take `W = k[ε]`) and Axiom 1′ (take
  `W = k[X]/(X^{k+1})`).

Cherubini, Coquand and Hutzler, v2, section 8.1.2, p. 31, the same
argument for presentations: for a presentation `ξ = (n, m, q₁, …, q_m)`
over `L`, with `ι : L → L_ξ = L[X₁, …, Xₙ]/(q₁, …, q_m)` and the
solution `s_ξ` in `L_ξ`, every `f : L → M` and solution `s` in `Mⁿ`
have a unique `i(f, s) : L_ξ → M` with `i(f, s) s_ξ = s` and
`i(f, s) ∘ ι = f`; the maps `(φ u)_{f,s} = i(f, s) u` and
`ψ l = l_{ι, s_ξ}` are inverse to each other.

**Route.**

1. Fix a family `j : X → cring_precategory` and let the ring category be
   `induced_precategory cring_precategory j`; presheaves are functors on
   it, that is, presheaves on its opposite. `R` is the forgetful functor
   and `D(B)` the nilsquares of `B`.
2. Stability under dual numbers: for each `x : X` an object whose ring
   is isomorphic to `dualnum (j x)`. This is Kock's stability of `Z[ε]`.
3. The map `α_A : A × A → (R^D)(A)`. By `exp_presheaf_set`, an element
   of `(R^D)(A)` is a natural family `φ_B : hom(A, B) → D(B) → B`. Put
   `α_A(a, b)_B(f, d) = f a + d * f b`.
4. Its inverse evaluates at the universal nilsquare:
   `φ ↦ φ_{A[ε]}(ι, ε)`, read as a pair. One round trip is
   `ι a + ε * ι b = (a, b)`. The other is naturality of `φ` along
   `dualnum_rec f d : A[ε] → B`. This is the Yoneda argument unfolded,
   and is the argument of Cherubini–Coquand–Hutzler's section 8.1.2 for
   the presentation `X² = 0`.
5. `α` is natural in `A`, so `iso_functor_hset_pointwise` gives the
   isomorphism of presheaves `R × R ≅ R^D`.
6. First instance, with no new algebra: `X` all commutative rings of a
   universe and `j` the identity.
7. The row's instance: `X` is `RingPresentation int_cring`, and `j`
   sends `ξ` to `rpres_cring ξ` (section 9's row "Presented commutative
   rings"). The presentation with one more generator `ε` and the
   relation `ε²` is `rpres_sum ξ (rpres_trunc int_cring 1)`; its ring is
   `dualnum` of `rpres_cring ξ`, by `weil_sum_equiv` at
   `weil_zero_consts _ 1` and the isomorphism of `dualnum` with that
   Weil algebra. That gives step 2. `D` is the representable of
   `rpres_trunc int_cring 1`.
8. Every Weil algebra: `rpres_sum` is the coproduct
   (`rpres_sum_hom_equiv`), Kock's (1.5) is a general lemma about
   exponentials by representables, and `weil_sum_equiv` gives
   `A ⊗ W ≅ (Aⁿ, μ_A)`. Here `A ⊗ W` is `rpres_sum`, not a tensor
   product from `Tensor/`, which `Synthetic/` may not import.

**Lemmas in build order** (proposed names).

Sub-node (c1), the model over a stable family:

- `IsDualStable j`: for each `x`, an object `x′` with a ring
  isomorphism `j x′ ≅ dualnum (j x)`.
- `line_psh j`: the forgetful presheaf. `nilsq_psh j`: `B ↦ nilsq B`,
  a functor because ring homomorphisms preserve `d * d = 0`.
- `sdg_alpha_psh`: the natural transformation of route step 3, from
  the product presheaf `line_psh × line_psh` to the exponential
  `exp_presheaf nilsq_psh line_psh`.
- `isequiv_sdg_alpha_psh`: each component is an equivalence, under
  `IsDualStable j`.
- `sdg_psh_kock_lawvere`: the isomorphism `R × R ≅ R^D` in the presheaf
  precategory.
- `isdualstable_cring`: the family of all commutative rings is stable.

Sub-node (c2), multivariate polynomials over a commutative ring `k`, is
section 9's row "Polynomials over a commutative ring (c)". Its hint has
the statements: `mpoly k n`, `mpoly_const`, `mpoly_var`, `mpoly_eval`
with `mpoly_eval_unique`, and `mpoly_int_hom_ext` for `k = Int`.

Sub-node (c3), presentations and the row's first statement:

- From section 9's row "Presented commutative rings", at
  `k := int_cring`: `RingPresentation`, `rpres_cring ξ`,
  `rpres_rec ξ f b` with `rpres_rec_unique`, and `rpres_hom_equiv`. So
  homomorphisms `rpres_cring ξ → B` are the solutions of the relations
  in `B`.
- `ring_pres_dual ξ := rpres_sum ξ (rpres_trunc int_cring 1)`: the
  presentation with one more variable `ε`, the relations of `ξ` and the
  relation `ε * ε`.
  `ring_pres_dual_iso`: its ring is isomorphic to
  `dualnum (rpres_cring ξ)`, by the two universal properties.
- `fp_ring_site`: the induced precategory on
  `RingPresentation int_cring`. Under `Funext`,
  `induced_precategory cring_precategory (fun ξ : RingPresentation int_cring => cring_object (rpres_cring ξ))`
  typechecks.
  `isdualstable_ring_pres`. The row's statement is then
  `sdg_psh_kock_lawvere` at this family.
- `nilsq_psh_representable`: `nilsq_psh` is represented by the
  presentation `(1, 1, X²)`.

Sub-node (c4), all finitely presented algebras:

- `rpres_sum ξ η`, section 9's, with `rpres_inl`, `rpres_inr`,
  `rpres_copair` and `rpres_sum_hom_equiv`: the coproduct of rings.
- `exp_representable_equiv`: in presheaves on a precategory where the
  product `c × b` exists, `(F^{y b})(c) ≃ F(c × b)` (Kock's (1.5), in
  `Categories/`).
- `spec_psh ξ`: `B ↦ rpres_sol ξ f`, the solutions of `ξ` in `B`,
  represented by `ξ`.
- `sqc_psh`: `(R^{spec_psh ξ})(A) ≃ A ⊗ rpres_cring ξ`, naturally, where
  `A ⊗ rpres_cring ξ` is `rpres_cring (rpres_sum η ξ)` for
  `A = rpres_cring η` (Kock Theorem 1.2 at `C = R` and Corollary 1.3;
  Cherubini–Coquand–Hutzler 8.1.2).

Sub-node (c5), Weil algebras, after section 9's row "Weil algebras":

- `IsWeilStructure γ`, `weil_pres γ` and `weil_sum_equiv`
  (`A ⊗ W ≅ (Aⁿ, μ_A)`) are that row's. Its `γ` is Kock's on the
  indices `2, …, n`, so `weil_pres γ` has `n − 1` generators and no
  relation `X₁ − 1` (see Faults).
- The model satisfies Axiom 1^W: `R ⊗ W ≅ R^{Spec_R W}`.

**Already in Quince.**

- `Categories/Category.v`: `PreCategory`, `opposite`,
  `induced_precategory (C : PreCategory) {X : Type} (j : X -> C)`.
  `Categories/Functor.v`: `Functor`.
  `Categories/NaturalTransformation.v`: `NatTrans`.
- `Categories/Presheaf.v` (under `Funext`): `presheaf_precategory C`,
  which is `functor_precategory (opposite C) hset_precategory`;
  `prod_presheaf`; `iso_functor_hset_pointwise`, which turns a natural
  transformation of set-valued functors with every component an
  equivalence into an isomorphism.
- `Categories/PresheafExponential.v` (under `Funext`):
  `exp_presheaf_set A B c`, the set of families
  `phi : forall d, hom d c -> A d -> B d` with `IsNaturalFamily`;
  `exp_presheaf_fmor`, `path_exp_presheaf`, `exp_presheaf`,
  `isexponential_presheaf`.
- `Categories/Yoneda.v`: `yoneda_obj`, `yoneda_lemma (F) (a : C) :
  NatTrans (yoneda_obj a) F <~> F a`. `Categories/Representable.v`:
  `Representation`.
- `Algebra/RingPrecategory.v`: `ring_precategory`, `cring_precategory`
  (the full subcategory of commutative rings), `cring_object`,
  `object_cring`. `Hierarchy/AlgebraStructures.v`: the record
  `CommutativeRing`.
- `Algebra/Polynomial.v`: `poly` (one variable, a quotient of lists),
  `const`, `var`. `Algebra/PolyRing.v`: `iscommutativering_poly`,
  `isringhom_const`; its `poly_ring` is a bundled `Ring`, not a
  `CommutativeRing`. `Algebra/PolyEval.v`: `peval`, `isringhom_peval`,
  `peval_const`, `peval_var`, `peval_unique`.
- `Algebra/Ideal.v`: `IsIdeal`. `Algebra/IdealGenerated.v`:
  `ideal_generated`, `ideal_generated_in`, `ideal_generated_rec`.
  `Algebra/QuotientRing.v`: `quotient_ring`, `qr_class`,
  `qr_class_ideal`, `qr_rec`, `isringhom_qr_rec`, `qr_rec_unique`,
  `iscommutativering_qr`; `kernel_qr_class` needs `Univalence` and the
  route above does not use it.
- `Algebra/IntInitial.v`: `isringhom_of_int`, `ringhom_int_unique`.
  `Numbers/OfInt.v`: `of_int`.
- Missing, and needed: polynomial rings in several variables, presented
  rings, their sums and Weil algebras, which are section 9's rows
  "Polynomials over a commutative ring (c)", "Presented commutative
  rings", "Finitely presented algebras" and "Weil algebras"; and dual
  numbers, which are (a1)'s.

What a category of presentations needs, in one list: `mpoly` with its
universal property; the type `RingPresentation`; `rpres_cring` with
`rpres_rec` and its uniqueness; `induced_precategory` on it. The
objects then form a set (`RingPresentation int_cring : Set`
typechecks), so the site is small and no resizing or univalence is
needed; it is a precategory, not a univalent category, because one ring
has many presentations.

**Obstacles.**

- The statement is about a ring object in a presheaf category. It is
  not an instance of row (a)'s class, which is about a ring that is a
  type. Kock's own form of the axiom for a model is that `α` is
  invertible (p. 3), which is what `sdg_psh_kock_lawvere` says.
- Variance. Quince's presheaves on `C` are functors on `opposite C`.
  With `C` the opposite of the ring category, the forgetful functor has
  type `Functor (opposite (opposite S)) hset_precategory`; its action
  on `f : hom S A B` is by conversion, not by a rewrite. Check early
  that this elaborates.
- Universes. The instance over all commutative rings of a universe is a
  large site, and `exp_presheaf_set` quantifies over its objects.
  `mpoly int_cring n : Set` and `RingPresentation int_cring : Set`
  typecheck at `2c4ebfcd`.
- `ring_pres_dual_iso` should go through universal properties; a normal
  form for elements of a presented ring is not available.
- No file takes `ExcludedMiddle`; `Funext` is needed throughout, as in
  `Categories/Presheaf.v`.

**Split.** (c1) to (c5) as above. (c1) needs `Algebra/DualNumbers.v`
from (a1) and nothing else; Kock pp. 2–4 and 129–131. (c2) is section
9's row "Polynomials over a commutative ring (c)". (c3) is the row's
first statement, after section 9's "Presented commutative rings"; Kock
Corollary 1.3, p. 133. (c4), after "Finitely presented algebras": Kock
pp. 131–133; Cherubini–Coquand–Hutzler p. 31. (c5), after "Weil
algebras": Kock pp. 61–64. Each is at most a handful of files.

**Faults in the source.**

- Kock, I.16, p. 63. The text gives
  `hom_{R-Alg}(R ⊗ W, C)` as the set of `(c₁, …, cₙ) ∈ Cⁿ` with
  `c_j c_k = Σ γ_ijk c_i` for all `j, k`, and presents `W` as
  `k[X₁, …, Xₙ]` modulo the ideal generated by the
  `X_j X_k − Σ_i γ_ijk X_i`. Both omit the unit. Since `e₁` is the unit
  of `W`, an algebra homomorphism has `c₁ = 1`, and `X₁ − 1` is in the
  kernel of `X_i ↦ e_i`. It is not in the stated ideal: every stated
  generator vanishes at `X = 0` and `X₁ − 1` does not. Check: for
  `n = 1`, `W = k`, the stated presentation is `k[X]/(X² − X)`, which
  is `k × k`, and the stated set is the idempotents of `C`. Corrected
  form: section 9's row "Weil algebras" leaves out the index `1`, which
  is equivalent to adding the condition `c₁ = 1` and the generator
  `X₁ − 1`. Read on
  the rendered p. 63.

**Checked against.** Kock, pp. 129–131 (page text), pp. 3, 61–64, 131, 133
(rendered pages); Cherubini, Coquand and Hutzler, p. 31 (rendered pages).
The Quince declarations named were found by `git grep` at `1fdfd005`;
nothing was typechecked.

## SDG (d)

A far target. Three first pieces can be stated in Quince today; the
models themselves wait for Weil algebras, sheaves and row (c).

Works read, each cited by printed page:

- Dubuc, "Sur les modèles de la géométrie différentielle synthétique",
  Cahiers de topologie et géométrie différentielle catégoriques 20, no. 3
  (1979), 231–279, the Numdam scan, cited as "Dubuc". In French; every
  statement below is a paraphrase. PDF page = printed page − 229.
- Bunge and Dubuc, "Archimedian local C^∞-rings and models of synthetic
  differential geometry", Cahiers 27, no. 3 (1986), 3–22, the Numdam
  scan, cited as "Bunge–Dubuc". PDF page = printed page − 1.
- Joyce, "Algebraic Geometry over C^∞-rings", arXiv 1001.0023v7, cited as
  "Joyce". PDF page = printed page.
- Kock, *Synthetic Differential Geometry*, 2nd ed., the author's PDF
  (2006), part III, cited as "Kock". PDF page = printed page + 12. Kock
  writes `T_∞`-algebra for C^∞-ring and `Mf` for the category of
  manifolds.

Not read: Moerdijk and Reyes, *Models for Smooth Infinitesimal Analysis*
(1991), and their paper "Smooth spaces versus continuous spaces in models
for synthetic differential geometry", J. Pure Appl. Algebra 32 (1984).
Neither was stored. Anything said of them is marked "from memory" or is
a citation that an open work makes of them.

Notation: `ℝ` is the classical real line of the sources; in Rocq it is
Quince's `R` of `Reals/Axioms`. `R` in a mathematical statement is the
line of a model, a ring object. `R_E` is the object of Dedekind reals of
a topos `E`. `W` is a Weil algebra over `ℝ`, and `𝒲` their category.

**Statements.**

C^∞-rings.

- Joyce, Definition 2.1, p. 6: a C^∞-ring is a set `C` with an operation
  `Φ_f : Cⁿ → C` for every `n ≥ 0` and every smooth `f : ℝⁿ → ℝ`, such
  that `Φ_h(c) = Φ_g(Φ_{f₁}(c), …, Φ_{f_m}(c))` whenever
  `h = g ∘ (f₁, …, f_m)`, and `Φ_{π_j}(c₁, …, cₙ) = c_j` for the
  projections. A morphism is a map `φ` with
  `Ψ_f(φ(c₁), …, φ(cₙ)) = φ(Φ_f(c₁, …, cₙ))`.
- Dubuc, section 1, p. 241; Bunge–Dubuc, p. 4; Kock, III.5, pp. 152–153:
  the same notion as an algebra for the Lawvere theory with
  `T(n, k) = C^∞(ℝⁿ, ℝᵏ)`. Joyce, Definition 2.4, p. 7: the same as a
  product-preserving functor from Euclidean spaces to sets.
- Joyce, Examples 2.2 and 2.3, p. 6; Dubuc, Exemple 1.1, p. 241:
  `C^∞(X)` for a manifold `X`, with `Φ_f(c₁, …, cₙ)(x) = f(c₁(x), …,
  cₙ(x))`; `ℝ` itself, the initial C^∞-ring.
- Kock, Proposition 5.1, p. 153; Dubuc, Exemple 1.1, p. 241: `C^∞(ℝⁿ)`
  is the free C^∞-ring on `n` generators, the projections.
- Joyce, Definition 2.6, p. 8: the commutative `ℝ`-algebra under a
  C^∞-ring: `c + c′ = Φ_{(x,y) ↦ x+y}(c, c′)`, `c · c′ = Φ_{(x,y) ↦
  xy}(c, c′)`, `λc = Φ_{x ↦ λx}(c)`, and `0`, `1` from the constant maps
  `ℝ⁰ → ℝ`.

Hadamard's lemma, in the forms the theory uses.

- Joyce, Definition 2.7, p. 8: for smooth `f : ℝⁿ → ℝ` there are smooth
  `g_i : ℝ²ⁿ → ℝ` with `f(y) − f(x) = Σ_{i=1}^{n} (y_i − x_i) g_i(x, y)`.
  Bunge–Dubuc, (L.H.L.), p. 6: the same on a product `U` of open
  intervals, with `g_i : U × U → ℝ`.
- Dubuc, Proposition 0.9, p. 240: for a manifold `M` and smooth
  `h : M × ℝ → ℝ` there is a unique smooth `g : M × ℝ × ℝ → ℝ` with
  `h(p, x + y) = h(p, x) + g(p, x, y) y`; then `h′(p, x) = g(p, x, 0)`.
- Kock, (3.1), p. 143: for smooth `f : ℝ → ℝ`,
  `f(x + t) = f(x) + t · f′(x) + t² · g(t, x)` for a uniquely determined
  smooth `g : ℝ × ℝ → ℝ`.
- Kock, Proposition 5.2 with (5.1), p. 154: for smooth `φ : ℝⁿ → ℝ` and
  an integer `k ≥ 0` there exist unique `φ_α ∈ T_∞(n, 1)` and there
  exist `ψ_β ∈ T_∞(2n, 1)` with
  `φ(x + y) = Σ_{|α|≤k} φ_α(x) · y^α + Σ_{|β|=k+1} ψ_β(x, y) · y^β`;
  `φ₀ = φ`. Dubuc, Corollaire of 0.9, p. 240, is the same statement with
  `m` for `k`; see Faults for its uniqueness clause.

Ideals, quotients and finiteness.

- Joyce, Definition 2.7, p. 8; Kock, Proposition 5.4, p. 155; Dubuc,
  Remarque 1.3, p. 242: for an ideal `I` of the underlying ring, `C/I`
  is a C^∞-ring with `Φ_f(c₁ + I, …, cₙ + I) = Φ_f(c₁, …, cₙ) + I`. The
  two-point form of Hadamard's lemma shows it is well defined.
- Joyce, Definition 2.8, pp. 8–9: `C` is finitely generated if
  `C ≅ C^∞(ℝⁿ)/I`, and finitely presented if moreover `I` is a finitely
  generated ideal. `C^∞(ℝⁿ)` is not noetherian, so the two differ.
- Joyce, Proposition 2.5 and the paragraph after it, p. 7: all limits
  and all small colimits of C^∞-rings exist; the coproduct is written
  `⊗_∞`, and
  `C^∞(ℝᵐ) ⊗_∞ C^∞(ℝⁿ) ≅ C^∞(ℝ^{m+n})`. Example 2.23, p. 15:
  `(C^∞(ℝᵐ)/J) ⊗_∞ (C^∞(ℝⁿ)/K) ≅ C^∞(ℝ^{m+n})/(J, K)`. Dubuc, p. 241:
  `C^∞(ℝ) ⨿ C^∞(ℝ) = C^∞(ℝ²) ≠ C^∞(ℝ) ⊗ C^∞(ℝ)`.
- Joyce, Definition 2.10, p. 9: a C^∞-ring is local if its `ℝ`-algebra
  has a unique maximal ideal with residue field `ℝ`. Remark 2.11, p. 9:
  Moerdijk and Reyes use "local" without the residue field condition;
  Joyce's notion is "pointed local" in their book and "Archimedean
  local" in Moerdijk, van Quê and Reyes (1987). Proposition
  2.14, p. 10: for an `ℝ`-point `x : C → ℝ` the localization `C_x` is
  `C/I` with `I = {c : ∃d, x(d) ≠ 0 and c · d = 0}`. Example 2.15,
  p. 11: the germs `C^∞_p(ℝⁿ)`.
- Kock, Definitions 6.1 and 6.2, p. 162, and p. 163: the germ-radical of
  an ideal `I ⊆ B` is `{f : f_p ∈ I_p for all points p of B}`; `I` is
  germ-determined (of local character) if it equals its germ-radical;
  `𝔹` is the full subcategory of finitely generated, germ-determined
  C^∞-rings. Joyce, Definition 2.16, p. 12: the same for ideals of
  `C^∞(ℝⁿ)`, under the name "fair"; every finitely generated ideal is
  fair, so finitely presented implies fair. Joyce, Definition 2.20,
  p. 13: `C ↦ C/I_C` reflects finitely generated C^∞-rings onto fair
  ones.
- Kock, Theorem 5.7 and Corollary 5.8, p. 158 (page text): every
  `ℝ`-algebra map `C^∞(M) → ℝ` is evaluation at a point, and
  `C^∞(−) : Mf → (T_∞-Alg)^op` is full and faithful. Dubuc, Proposition
  0.7, p. 238, is the first statement, for paracompact `M`. Joyce,
  Corollary 3.4, p. 19, is the second.
- Kock, Theorem 6.6, p. 167; Joyce, Proposition 3.1 (a), p. 18:
  `C^∞(M)` is finitely presented. Kock, Theorem 8.1, p. 173; Joyce,
  Theorem 3.5, p. 19; Bunge–Dubuc, Theorem 1.4, p. 10 (for open subsets
  of the `ℝⁿ`): `C^∞(−)` preserves transversal pullbacks, as a functor
  into the opposite of `𝔹` (Kock), of all C^∞-rings (Joyce), or of the
  finitely presented ones (Bunge–Dubuc).

Weil algebras as C^∞-rings.

- Dubuc, Définition 1.4, p. 243: a Weil algebra is a unital `ℝ`-algebra
  `X` that is local with maximal ideal `I` and `X/I ≅ ℝ`, of finite
  dimension, with `I^{m+1} = 0` for some `m`; the least such `m` is its
  height. Then `X = ℝ ⊕ I` and `π₀ : X → ℝ`. Joyce, Example 2.9, p. 9,
  is the same definition. (Kock's definition by structure constants,
  p. 61, is in the hint of row (c).)
- Dubuc, Proposition 1.5, pp. 243–244: a Weil algebra has a unique
  C^∞-ring structure for which every `ℝ`-algebra map to or from a
  C^∞-ring is a C^∞-morphism. The structure evaluates `h` at
  `x₀ + x₁` by the Taylor polynomial of `h` at `x₀` of degree `≤ m`,
  applied to the nilpotent parts. For the dual numbers:
  `h(a + bε) = h(a) + h′(a) b ε` (p. 244).
- Kock, Theorem 5.3, p. 154: for a C^∞-ring `B` there is a unique
  C^∞-ring structure on `B ⊗_ℝ W` extending its `ℝ`-algebra structure
  and making `B → B ⊗_ℝ W` a C^∞-morphism; `B ⊗_ℝ W` is the coproduct
  of `B` and `W` among C^∞-rings; and
  `hom_{ℝ-Alg}(W, C) = hom_{T_∞-Alg}(W, C)` for every C^∞-ring `C`. Its
  formula (5.2), p. 155:
  `φ(j(x) + y) = Σ_{|α|≤k} j(φ_α(x)) · y^α`. Dubuc, Observation 1.9,
  p. 246, is the case `B = C^∞(M)`: `C^∞(M) ⊗ X ≅ C^∞(M, X)`.
- Dubuc, Proposition 1.6, p. 244: `ℝ[ε]` is the coequalizer, among
  C^∞-rings, of the two maps `C^∞(ℝ) → C^∞(ℝ)`, `f ↦ f(x²)` and
  `f ↦ f(0)`, by `f ↦ f(0) + f′(0)ε`. Kock, Proposition 5.11, p. 159: a
  Weil algebra presented by polynomials `f₁, …, f_k` in `n` variables
  is `C^∞(ℝⁿ)/(f₁, …, f_k)`, so it is finitely presented as a C^∞-ring.
- Dubuc, Proposition 1.8, p. 245: a quotient of a Weil algebra is one;
  the tensor product of Weil algebras of heights `m` and `n` is a Weil
  algebra of height `m + n`. Proposition 1.11, p. 247: every morphism
  `φ : C^∞(M) → X`, for `M` paracompact, has a unique point `p` with
  `φ(f) = f(p) + φ₁(f)`, and `φ(f)` depends only on the germ of `f` at
  `p`.

The axioms of a model.

- Dubuc, Définition 0, pp. 231–232: a category with finite limits and a
  ring object `A` is a model of synthetic differential geometry if `D`
  is exponentiable, `α : A × A → A^D`, `α(x, y)(d) = x + y d`, is an
  isomorphism, and exponentiation by `D` preserves colimits.
- Dubuc, Définition I, pp. 232–233: the model is "pleinement bien
  adaptée" (fully well adapted) if (1) there is a full and faithful
  finite-limit-preserving `𝒲^op → E` taking `ℝ[ε]` to `D`, with every
  Weil algebra exponentiable and small; (2) there is a full and
  faithful `𝔐 → E` from paracompact manifolds taking `ℝ` to `A`, taking
  open submanifolds to `w`-étale subobjects, open covers to universal
  effective epimorphic families, and preserving transversal pullbacks;
  (3) the prolongation `ˣM` is the exponential `M^X̄`. It is "bien
  adapté" (well adapted) if `𝔐 → E` is only faithful and the points
  `1 → M` in `E` are the points of `M`. Every well-adapted category is
  a model in the sense of Définition 0 (p. 233).
- Kock, III.3, pp. 142–143, and III.4, pp. 147 and 151: a cartesian
  closed `E` with finite limits and `i : Mf → E`. Axiom A: `i`
  preserves transversal pullbacks; then `R := i(ℝ)` is an `ℝ`-algebra
  object. Axiom B: `α : R ⊗ W → R^{Spec_R(W)}` is an isomorphism for
  every Weil algebra `W` over `ℝ`. Axiom C: `E` is a topos and `i`
  takes open coverings to coverings. Axiom D: `Spec_R(W)` is an atom.
- Kock, Theorem 3.2, p. 143: `(i(f))′ = i(f′)` for smooth
  `f : ℝ → ℝ`. Proposition 4.2, p. 149: `α : R[ε] → R^D` is a morphism
  of C^∞-rings. Proposition 4.4, p. 151: Axioms A and C make `R` a
  local ring object.
- Bunge–Dubuc, Theorem 1.6, p. 11: for `E` with finite limits, the
  C^∞-rings in `E` are the functors `C → E` that preserve transversal
  pullbacks and `1`, where `C` is the category of open subsets of the
  `ℝⁿ` and smooth maps. Theorem 3.1, p. 19: for a Grothendieck topos
  `E`, the functors `Mf → E` that preserve transversal pullbacks, `1`
  and open coverings are the Archimedean local C^∞-rings in `E`.

Three toposes and their lines.

- The Weil topos. Dubuc, section 2, p. 248: `Set^𝒲`, presheaves on the
  dual of the category of Weil algebras, with the forgetful functor
  `𝒲 → Set` as ring object `A`; a manifold `M` goes to
  `X ↦ hom(C^∞(M), X)`. Observation 2.1, p. 248: the image of `ℝ` is
  `A`, as C^∞-ring objects, and `D` is represented by `ℝ[ε]`, while `A`
  is not representable. Observation 2.3, p. 249: `F^X̄(Y) = F(X ⊗ Y)`.
  Proposition 2.4, p. 249: `TM = M^D`. Propositions 2.2, 2.5 and 2.7,
  Théorème 2.16 (pp. 248–258) and Théorème 3.2 (p. 262): the Weil
  topos is well adapted. It is not fully so: Proposition 2.18, p. 259,
  `Set^𝒲(A, A) ≅ ℝ^ℝ[[X]]`, power series whose coefficients are
  arbitrary functions `ℝ → ℝ`. Kock, Exercise 9.9, p. 189: the same
  model satisfies Axioms A, B, C and D, is faithful and not full, needs
  no sheaves, and satisfies `∀x ∈ R : (x invertible) ∨ (x nilpotent)`.
- The Cahiers topos. Dubuc, 4.1, p. 267, and Théorème 4.10, p. 276: let
  `𝔞` be the dual of the category of C^∞-rings `C^∞(M) ⊗ X`, for `M` a
  paracompact manifold and `X` a Weil algebra; the sheaves on `𝔞` for
  the topology of open covers of `M` form a fully well-adapted model,
  and a topos (pp. 277–278). Kock, III.9, p. 179, Example 2, names it
  the Cahiers topos; Theorem 9.4, p. 183: it satisfies Axioms A to D
  with `i` full and faithful, and `i(ℝ)` is the forgetful functor.
- The Dubuc topos. Kock, III.8, p. 175, with (8.3): the sheaves on
  `𝔹^op` for the open-cover topology of III.7; `i` is `C^∞(−)` followed
  by the Yoneda embedding, and `i(ℝ)` is the forgetful functor
  `𝔹 → Set`. Theorem 8.4, p. 176: `i` is full and faithful and Axioms A
  to D hold. Proposition 8.5 and Lemma 8.6, p. 176: Axiom B holds
  because `B ⊗_∞ W` is germ-determined when `B` is. Kock's note 6,
  p. 203, gives the name.
- For contrast, the Smooth Topos. Kock, Exercise 8.1, p. 178, and
  III.9, p. 179, Example 1: sheaves on `Mf` for open covers. It
  satisfies Axioms A, C and D, and Axiom B fails: `Spec_R(W) = 1`, so
  its line has no nilpotents.

**The line and the Dedekind reals.** What the open works prove:

1. A map goes from the line to the Dedekind reals. Bunge–Dubuc,
   Theorem 2.8, p. 18: in a Grothendieck topos `E`, an Archimedean
   local C^∞-ring `A` is the same as a C^∞-ring `A` with a morphism of
   C^∞-rings `π : A → R_E` that is local as a map of rings,
   `∀x ∈ A [x ∈ A* ⇔ π(x) ∈ R_E*]` (Proposition 2.5 (c), p. 17).
   `R_E` is itself an Archimedean local C^∞-ring (p. 16). With Theorem
   3.1, p. 19, the line `R = i(ℝ)` of every model that satisfies Kock's
   Axioms A and C in a Grothendieck topos has such a `π`. That covers
   the Weil topos, the Cahiers topos, the Dubuc topos and the Smooth
   Topos. Bunge–Dubuc call `π` a "standard map" and cite Moerdijk and
   Reyes (1984) for the notion (p. 16).
2. What "archimedian" and "local" mean there. Bunge–Dubuc, pp. 13–14:
   positivity is the subobject `A_{>0} = A(ℝ_{>0}) ↪ A`; `A` is local
   if `∀x ∈ A [x ∈ A* ∨ (1 − x) ∈ A*]`, and Archimedean if every `x`
   lies between `−n` and `n` for some `n` in the natural numbers
   object (see Faults for the printed formula). Proposition 2.1,
   pp. 14–15: `A` is Archimedean local iff, as a functor, it preserves
   the two coverings `ℝ = ℝ* ∪ (1 − ℝ*)` and `ℝ = ⋃_{n∈ℕ} (−n, n)`.
   Proposition 2.2, p. 15: these two generate every open covering.
   Kock, Exercise 4.1, p. 152, has the one-sided form
   `∀x ∈ R : (x < 0) ∨ (x < 1) ∨ (x < 2) ∨ …`, from Axioms A and C.
   This internal notion is not the "Archimedean local" of Joyce's
   Remark 2.11, which is about a C^∞-ring in sets.
3. In the Smooth Topos the map is an inclusion. Kock, p. 189, remark
   after Exercise 9.4: `R_ded` is there "represented from the outside"
   by `C⁰(ℝ)`, the ring of continuous functions on `ℝ`, and the
   inclusion `C^∞(ℝ) ⊆ C⁰(ℝ)` gives a comparison map `R → R_ded`,
   which Kock says Reyes and Veit studied; he gives no reference. See
   Faults for how to read the phrase. This topos fails Axiom B.

What no stored work states: that `π` is injective or surjective; its
kernel; any map `R_E → R`; anything about Cauchy reals (the word does
not occur in Dubuc or Bunge–Dubuc); that Kock's comparison map is
Bunge–Dubuc's `π`.

What this hint argues itself, from the statements above. None of it is
in a stored work, and each step should be read as a claim to check:

- Under Axiom B, `π` is not injective. A ring map sends a nilsquare `d`
  to a nilsquare of `R_E`, which is `0` by row (0)'s statement 1, read
  in the internal logic; Axiom B gives Axiom 1, so not every `d ∈ D` is
  `0` (row (0), statement 4). That the Dedekind reals of a topos are a
  field with tight apartness in row (0)'s sense is from memory.
- In the Weil topos the line does contain the Dedekind reals. In a
  presheaf topos `∃` and `∨` are forced stagewise, so a Dedekind cut at
  any stage is a classical cut and `R_E` is the constant presheaf `Δℝ`.
  Then `π` is `π₀ : X → ℝ`, and the scalars `ℝ → X` give a ring
  monomorphism `Δℝ → R` that splits it. Kock's Exercise 9.9 agrees:
  each element is invertible or nilpotent.
- In the Smooth Topos no ring map goes from `R_ded` to `R`. Such a map
  would give ring maps `σ_M : C⁰(M) → C^∞(M)`, natural in smooth maps.
  At a point `σ` is a ring endomorphism of `ℝ`, the identity; by
  naturality `σ_M(f) = f` pointwise; so every continuous `f` would be
  smooth. The same argument applies to the Cahiers and Dubuc toposes
  if `R_E(M) = C⁰(M)` at the manifold stages there, which is from
  memory.

So the row's clause "whose line contains the Dedekind reals" is
supported by no open work. In the two full models the map goes the
other way and has a kernel. The clause holds, in the sense of the
second item, only in the Weil topos.

**Route.** Short, as for a far target.

1. C^∞-rings as a class over an explicit carrier, with the operation
   indexed by Quince's smooth maps on all of `ℝⁿ` (`IsSmoothOn` on the
   full set). `R` and `C^∞(ℝᵐ)` are instances; `C^∞(ℝᵐ)` is free.
2. The dual numbers as a C^∞-ring by Dubuc's formula. The composition
   axiom is the chain rule for first partials; no Hadamard lemma is
   needed.
3. Hadamard's lemma with the centre as a variable (the two-point form
   and the second-order form). Quince's `hadamard` fixes the centre,
   and its `g_j` are smooth in `x` only, so these do not follow from it
   as stated; they need the same integral with the centre as a
   parameter (see Obstacles).
4. From step 3: quotients by ideals; `f(c + d) = f(c) + Σ_j ∂_jf(c) d_j`
   for nilsquare `d` in any C^∞-ring; the universal property of `ℝ[ε]`;
   then Weil algebras in general by Kock's (5.2).
5. The Weil topos by row (c)'s Yoneda argument with C^∞-rings in place
   of rings (Dubuc's Observation 2.3): `R^D(X) = R(X ⊗ ℝ[ε])`.
6. Germ-determined rings, the open-cover topology and sheaves; then
   Axioms A to D for the Dubuc or Cahiers topos.
7. The Dedekind reals of the model and Bunge–Dubuc's `π`.

**Lemmas in build order.**

Piece (d1), C^∞-rings. A C^∞-ring is a carrier with an operation for
every smooth `f : ℝⁿ → ℝ`, compatible with projections and composition
(Joyce's Definition 2.1). The operation takes the proof of smoothness
as an argument and the two laws hold for every proof, so the class
itself needs neither `ExcludedMiddle` nor `Funext`.

```coq
(* proposed shapes; every proof compiled in a scratch file *)
Definition full_vec (n : nat) : fvec (R := R) n -> HProp := fun _ => Build_HProp Unit.
Definition IsSmoothFun {n : nat} (f : fvec (R := R) n -> R) : Type := IsSmoothOn (full_vec n) f.

Class CInfOp (C : Type)
  := cinf_op : forall {n : nat} (f : fvec (R := R) n -> R), IsSmoothFun f -> (Fin n -> C) -> C.

Class IsCInfRing (C : Type) `{CInfOp C} := {
  cinf_set :: IsHSet C ;
  cinf_proj : forall {n : nat} (i : Fin n) (h : IsSmoothFun (fun y : fvec (R := R) n => y i))
                (c : Fin n -> C), cinf_op _ h c = c i ;
  cinf_comp : forall {n m : nat} (g : fvec (R := R) m -> R) (hg : IsSmoothFun g)
                (f : Fin m -> fvec (R := R) n -> R) (hf : forall i, IsSmoothFun (f i))
                (h : IsSmoothFun (fun y => g (fun i => f i y))) (c : Fin n -> C),
                cinf_op _ h c = cinf_op g hg (fun i => cinf_op (f i) (hf i) c) }.

Class IsCInfHom {C D : Type} `{CInfOp C} `{CInfOp D} (phi : C -> D)
  := cinfhom_op : forall {n : nat} (f : fvec (R := R) n -> R) (hf : IsSmoothFun f) (c : Fin n -> C),
       phi (cinf_op f hf c) = cinf_op f hf (fun i => phi (c i)).

Lemma cinf_op_irrel {C : Type} `{CInfOp C} {n : nat} (f : fvec (R := R) n -> R)
  (h h' : IsSmoothFun f) (c : Fin n -> C) : cinf_op f h c = cinf_op f h' c.
Lemma iscinfhom_idmap {C : Type} `{CInfOp C} : IsCInfHom (fun x : C => x).
Lemma iscinfhom_compose {C D E : Type} `{CInfOp C} `{CInfOp D} `{CInfOp E}
  (phi : C -> D) (psi : D -> E) `{!IsCInfHom phi} `{!IsCInfHom psi}
  : IsCInfHom (fun x => psi (phi x)).

(* Joyce's Example 2.3; no hypothesis, both laws by reflexivity *)
Global Instance cinfop_R : CInfOp R := fun n f _ c => f c.
Global Instance iscinfring_R : IsCInfRing R.

(* Joyce's Example 2.2 at X = R^m *)
Definition SmoothFun (m : nat) : Type := {f : fvec (R := R) m -> R & IsSmoothFun f}.

(* in a section over ExcludedMiddle and Funext *)
Global Instance cinfop_smoothfun (m : nat) : CInfOp (SmoothFun m)
  := fun n f hf c
     => (fun y => f (fun i => (c i).1 y);
         issmoothon_compose (full_vec m) isopenvec_full (full_vec n) isopenvec_full
           (fun y i => (c i).1 y) f (fun _ _ => tt) (fun i => (c i).2) hf).
Global Instance iscinfring_smoothfun (m : nat) : IsCInfRing (SmoothFun m).
Definition smooth_coord (m : nat) (i : Fin m) : SmoothFun m
  := (fun y => y i; issmoothon_coord (full_vec m) isopenvec_full i).
Lemma iscinfhom_smooth_at (m : nat) (p : fvec (R := R) m)
  : IsCInfHom (fun f : SmoothFun m => f.1 p).

(* then over a C^∞-ring: Context {C : Type} `{IsCInfRing C}. *)
Definition cinf_eval {m : nat} (c : Fin m -> C) : SmoothFun m -> C
  := fun f => cinf_op f.1 f.2 c.
Lemma cinf_eval_coord {m : nat} (c : Fin m -> C) (i : Fin m)
  : cinf_eval c (smooth_coord m i) = c i.
Global Instance iscinfhom_cinf_eval {m : nat} (c : Fin m -> C) : IsCInfHom (cinf_eval c).
(* Kock's Proposition 5.1 *)
Theorem cinf_eval_unique {m : nat} (c : Fin m -> C) (phi : SmoothFun m -> C)
  `{!IsCInfHom phi} (h : forall i, phi (smooth_coord m i) = c i)
  : forall f, phi f = cinf_eval c f.
```

The ring under a C^∞-ring (Joyce's Definition 2.6). The operations are
definitions, not instances, so that they do not compete with the ring
instances a carrier already has.

```coq
(* proposed shapes; proofs Admitted; in a section
   over ExcludedMiddle and Funext *)
Definition vec2 {V : Type} (a b : V) : Fin 2 -> V
  := fun i => match i with
              | inl (inl e) => Empty_rec e
              | inl (inr _) => a
              | inr _ => b
              end.
Definition issmoothfun_const (n : nat) (r : R) : IsSmoothFun (fun _ : fvec (R := R) n => r)
  := issmoothon_const (full_vec n) isopenvec_full r.
Definition issmoothfun_plus2 : IsSmoothFun (fun y : fvec (R := R) 2 => y fin_zero + y fin_last)
  := issmoothon_plus (full_vec 2) isopenvec_full _ _
       (issmoothon_coord (full_vec 2) isopenvec_full fin_zero)
       (issmoothon_coord (full_vec 2) isopenvec_full fin_last).
Definition issmoothfun_mult2 : IsSmoothFun (fun y : fvec (R := R) 2 => y fin_zero * y fin_last)
  := issmoothon_mult (full_vec 2) isopenvec_full _ _
       (issmoothon_coord (full_vec 2) isopenvec_full fin_zero)
       (issmoothon_coord (full_vec 2) isopenvec_full fin_last).
Definition issmoothfun_neg1 : IsSmoothFun (fun y : fvec (R := R) 1 => (- (1 : R)) * y fin_last)
  := issmoothon_mult (full_vec 1) isopenvec_full _ _ (issmoothfun_const 1 (- (1 : R)))
       (issmoothon_coord (full_vec 1) isopenvec_full fin_last).

(* over Context (C : Type) `{IsCInfRing C}. *)
Definition cinf_const (r : R) : C
  := cinf_op (n := 0) (fun _ => r) (issmoothfun_const 0 r) (fun e => Empty_rec e).
Definition cinf_plus : Plus C := fun a b => cinf_op _ issmoothfun_plus2 (vec2 a b).
Definition cinf_mult : Mult C := fun a b => cinf_op _ issmoothfun_mult2 (vec2 a b).
Definition cinf_zero : Zero C := cinf_const 0.
Definition cinf_one : One C := cinf_const 1.
Definition cinf_neg : Neg C := fun a => cinf_op _ issmoothfun_neg1 (fun _ => a).
Theorem iscommutativering_cinf
  : @IsCommutativeRing C cinf_plus cinf_mult cinf_zero cinf_one cinf_neg.
Theorem isringhom_cinf_const
  : @IsRingHom R C _ _ _ cinf_plus cinf_mult cinf_one cinf_const.

(* after it, C explicit *)
Theorem isringhom_cinfhom {C D : Type} `{IsCInfRing C} `{IsCInfRing D} (phi : C -> D)
  `{!IsCInfHom phi}
  : @IsRingHom C D (cinf_plus C) (cinf_mult C) (cinf_one C)
      (cinf_plus D) (cinf_mult D) (cinf_one D) phi.
Example cinf_plus_R (a b : R) : cinf_plus R a b = a + b := idpath.
Example cinf_mult_R (a b : R) : cinf_mult R a b = a * b := idpath.
Example cinf_const_R (r : R) : cinf_const R r = r := idpath.
```

Piece (d3), the dual numbers. `(a, b)` stands for `a + bε`, and a
smooth `f` acts by `f(a + bε) = f(a) + (Σ_j ∂_jf(a) b_j) ε` (Dubuc,
p. 244, in several variables).

```coq
(* proposed shapes; proofs Admitted; same section *)
Definition smooth_partial {n : nat} (f : fvec (R := R) n -> R) (hf : IsSmoothFun f) (j : Fin n)
  : fvec (R := R) n -> R
  := smooth_family (full_vec n) isopenvec_full f (issmoothon_isckon (full_vec n) f hf) [j].
Lemma smooth_partial_spec {n : nat} (f : fvec (R := R) n -> R) (hf : IsSmoothFun f) (j : Fin n)
  (y : fvec (R := R) n) : rpartial f y j (smooth_partial f hf j y).
Lemma issmoothfun_partial {n : nat} (f : fvec (R := R) n -> R) (hf : IsSmoothFun f)
  (j : Fin n) : IsSmoothFun (smooth_partial f hf j).

Record DualR := mkdual { du_re : R ; du_eps : R }.
Global Instance cinfop_dual : CInfOp DualR
  := fun n f hf c
     => mkdual (f (fun i => du_re (c i)))
          (sum_fin n (fun j => smooth_partial f hf j (fun i => du_re (c i)) * du_eps (c j))).
Global Instance iscinfring_dual : IsCInfRing DualR.
Lemma dual_op_one (h h' : R -> R) (hh : IsSmoothFun (fun y : fvec (R := R) 1 => h (y fin_last)))
  (hd : forall a, derivable_pt_lim h a (h' a)) (a b : R)
  : cinf_op _ hh (fun _ => mkdual a b) = mkdual (h a) (h' a * b).
Lemma dual_mult (a b a' b' : R)
  : cinf_mult DualR (mkdual a b) (mkdual a' b') = mkdual (a * a') (a * b' + a' * b).
Lemma dual_plus (a b a' b' : R)
  : cinf_plus DualR (mkdual a b) (mkdual a' b') = mkdual (a + a') (b + b').
Lemma dual_const (r : R) : cinf_const DualR r = mkdual r 0.
Global Instance iscinfhom_du_re : IsCInfHom du_re.
Global Instance iscinfhom_dual_iota : IsCInfHom (fun r : R => mkdual r 0).
```

`issmoothfun_partial` is proved in a scratch file from
`issmoothon_partial`, and `iscinfhom_du_re` by reflexivity. The others
are `Admitted`.

Piece (d2), Hadamard's lemma with the centre as a variable, and what
rests on it.

```coq
(* proposed statements; proofs Admitted; same section *)
(* Joyce, Definition 2.7; Bunge–Dubuc's (L.H.L.) on all of Rⁿ *)
Theorem hadamard_two_point {n : nat} (f : fvec (R := R) n -> R) (hf : IsSmoothFun f)
  : merely {g : Fin n -> fvec (R := R) (n + n) -> R
            & prod (forall j, IsSmoothFun (g j))
                (forall x y : fvec (R := R) n,
                   f y - f x = sum_fin n (fun j => (y j - x j) * g j (vec_append (x, y))))}.
(* Kock's (3.1) *)
Theorem hadamard_order_two_line (f f' : R -> R)
  (hf : IsSmoothFun (fun y : fvec (R := R) 1 => f (y fin_last)))
  (hd : forall x, derivable_pt_lim f x (f' x))
  : merely {g : fvec (R := R) 2 -> R
            & prod (IsSmoothFun g)
                (forall x t : R, f (x + t) = f x + t * f' x + t * t * g (vec2 t x))}.
(* Kock's (5.1) at k = 1 *)
Theorem hadamard_order_two {n : nat} (f : fvec (R := R) n -> R) (hf : IsSmoothFun f)
  : merely {g : Fin n -> Fin n -> fvec (R := R) (n + n) -> R
            & prod (forall i j, IsSmoothFun (g i j))
                (forall x y : fvec (R := R) n,
                   f (x + y) = f x + sum_fin n (fun j => smooth_partial f hf j x * y j)
                     + sum_fin n (fun i => sum_fin n (fun j =>
                         y i * y j * g i j (vec_append (x, y)))))}.

(* Kock's (5.2) at k = 1, in any C^∞-ring *)
Theorem cinf_taylor_nilsq {C : Type} `{IsCInfRing C} {n : nat} (f : fvec (R := R) n -> R)
  (hf : IsSmoothFun f) (c d : Fin n -> C)
  (hd : forall i j, cinf_mult C (d i) (d j) = cinf_zero C)
  : cinf_op f hf (fun i => cinf_plus C (c i) (d i))
    = cinf_plus C (cinf_op f hf c)
        (@sum_fin C (cinf_plus C) (cinf_zero C) n
           (fun j => cinf_mult C (cinf_op _ (issmoothfun_partial f hf j) c) (d j))).
(* Dubuc's Proposition 1.6; Kock's Theorem 5.3 at B = R, W = R[ε] *)
Theorem iscinfhom_dual_rec {C : Type} `{IsCInfRing C} (d : C)
  (hd : cinf_mult C d d = cinf_zero C)
  : IsCInfHom (fun x : DualR => cinf_plus C (cinf_const C (du_re x))
                                (cinf_mult C (cinf_const C (du_eps x)) d)).
Theorem dual_rec_unique {C : Type} `{IsCInfRing C} (phi : DualR -> C) `{!IsCInfHom phi}
  (x : DualR)
  : phi x = cinf_plus C (cinf_const C (du_re x))
              (cinf_mult C (cinf_const C (du_eps x)) (phi (mkdual 0 1))).
```

Departures from the sources, all in notation. `hadamard_two_point`
states Joyce's formula with `g_j` on `ℝ^{n+n}` read through
`vec_append (x, y)`. `hadamard_order_two` sums over ordered pairs
`(i, j)` where Kock's (5.1) sums over multi-indices `β` of weight 2;
the two forms give each other. `hadamard_order_two_line` takes `f′` as
a second function with `derivable_pt_lim`, since Quince has no
derivative operator on `R → R`.

Tests by hand. `hadamard_two_point` at `n = 1`, `f = x²`:
`y² − x² = (y − x)(x + y)`, `g = x + y`. `hadamard_order_two_line` at
`f = x³`: `(x + t)³ = x³ + 3x²t + t²(3x + t)`, `g(t, x) = 3x + t`.
`hadamard_order_two` at `n = 1`, `f = x²`: `g = 1`. `dual_mult`: the
partials of `xy` at `(a, a′)` are `a′` and `a`, so the `ε`-part is
`a′b + ab′`, Kock's (1.2). `cinf_taylor_nilsq` in `DualR` at `n = 1`,
`c = (a, 0)`, `d = (0, b)`: both sides are `(f(a), f′(a)b)`. The
three `Example`s on `R` hold by `idpath`.

What can be stated and proved now:

- (d1): all of it. The class, the homomorphisms, `R` and `C^∞(ℝᵐ)` with
  its freeness are proved in a scratch file. The ring under a
  C^∞-ring needs only `cinf_comp` and smoothness of `+` and `×`.
- (d3), existence: `iscinfring_dual`, `dual_op_one`, `dual_mult`,
  `dual_plus`, `dual_const` and the two homomorphisms need the chain
  rule for partials, which Quince has (`rpartial_compose_value`), and
  uniqueness of partials. They need no Hadamard lemma.
- (d2): the statements typecheck, but the proofs wait for Hadamard's
  lemma with the centre as a variable, which Quince lacks.
  `cinf_taylor_nilsq`, `iscinfhom_dual_rec` and `dual_rec_unique` (the
  uniqueness half of Dubuc's Proposition 1.5 for `ℝ[ε]`), quotients by
  ideals and general Weil algebras wait with it.

**Already in Quince.**

- `Differential/CkOn.v`: `IsSmoothOn U f`, for `U : fvec n → HProp` and
  `f : fvec n → R`: merely a family `P : list (Fin n) → fvec n → R` of
  iterated partials, continuous on `U`, good for every order;
  `IsSmoothMapOn` coordinatewise; `issmoothon_isckon`. `fvec n` is
  `Fin n → R` (`Algebra/FreeModule.v`), and `R` is the axiomatic
  Archimedean ordered field of `Reals/Axioms.v`, a set by `R_ishset`.
  This is what "smooth map `ℝⁿ → ℝ`" can mean in Quince today.
- `Analysis/OpenVec.v`: `IsOpenVec`, and `isopenvec_full`, the full
  subset `fun _ => Build_HProp Unit` is open. `Analysis/OpenSubsets.v`:
  `MapsInto`, and `rpartial_compose_on`, the chain rule for partials.
- `Differential/SmoothOn.v`, under `ExcludedMiddle` and `Funext`:
  `smooth_family`, one family of partials chosen without choice;
  `smooth_family_spec`; `issmoothon_of_isckon`; closure under
  `issmoothon_const`, `issmoothon_coord`, `issmoothon_plus`,
  `issmoothon_mult`, `issmoothon_compose`, `issmoothmapon_compose`.
  `Differential/SmoothSum.v`: `issmoothon_sum_fin`,
  `issmoothon_partial`. `Differential/ClosedForms.v`: `issmoothon_sub`.
- `Differential/ChartJacobian.v`: `rpartial_compose_value`, the chain
  rule for smooth maps with any values of the partials.
  `Analysis/PartialIncrement.v`: `rpartial f y j l`, the relation "the
  `j`th partial of `f` at `y` is `l`".
- `Differential/Hadamard.v`, under `ExcludedMiddle` and `Funext`:
  `hadamard`, for `U` open and star-shaped about `c` and `f` smooth on
  `U`: merely `g : Fin n → fvec n → R`, each `g j` smooth on `U`, with
  `f x = f c + Σ_j (x j − c j) * g j x` on `U` and `g j c` the `j`th
  partial at `c`. Its parts: `hadamard_family`,
  `hadamard_decomposition`, `hadamard_center`. The centre `c` is fixed.
- `Analysis/RadialIntegral.v`: `radial_point`, `IsStarShaped`,
  `radial_partial` (differentiation under a radial integral);
  `Analysis/RadialContinuity.v`: `radial_integral_continuous`;
  `Analysis/ParamDerivative.v`: `param_derivative`, Leibniz's rule with
  a real parameter. These are the tools for step 3 of the route.
- `Measure/VecAppend.v`: `vec_append`, `vec_left`, `vec_right` for
  `Fin (n + m) → R`. `Hierarchy/Fin.v`: `fin_zero`, `fin_last`.
  `Combinatorics/ListSum.v`: `sum_fin`.
- `Hierarchy/Ring.v`: `IsCommutativeRing`. `Algebra/RingHom.v`:
  `IsRingHom`.
- `Differential/Atlas.v`: `IsSmoothAtlas`, `IsSmoothFunction`,
  `smooth_function` (smooth real functions on a manifold with an
  atlas); `Differential/SmoothMap.v`: `IsSmoothMap`,
  `issmoothmap_compose`. These give `C^∞(M)` as a later instance.
  `Differential/Tangent.v` has a `smooth_const`; the name is taken.
- `Categories/Presheaf.v`: `presheaf_precategory`.
  `Categories/PresheafExponential.v`: `exp_presheaf`.
  `Categories/Yoneda.v`: `yoneda_lemma`. `Categories/Category.v`:
  `induced_precategory`. `Logic/ElementaryTopos.v`: `Topos`.
  `Numbers/Cuts.v`: `Cut`.
- Missing, by `git grep` at `2c4ebfcd`: C^∞-rings or any Lawvere
  theory; dual numbers (row (a1) has not landed) and Weil algebras;
  Hadamard's lemma with the centre as a variable; a precategory of
  manifolds; transversal pullbacks; Grothendieck topologies and
  sheaves (the only sieves are `TypeTheory/`'s on cubes); Dedekind
  reals in a presheaf or sheaf category. No other section's map file
  has a row for any of these.
- The row's "needs (c)" is right for the models (steps 5 to 7) and
  wrong for pieces (d1) to (d3), which need only `Differential/`.

**Obstacles.**

- Classical ground. Quince's smooth maps are over the classical `R`,
  and `SmoothOn.v` and `Hadamard.v` take `ExcludedMiddle` and
  `Funext`. The preamble of this file keeps `ExcludedMiddle` out of
  `Synthetic/`, and `Synthetic/` may not import `Reals/`, `Analysis/`
  or `Differential/`. So C^∞-rings and the smooth models belong in
  `Differential/`, which may import `Categories/` and `Measure/`. As
  in row (c), the axiom then holds in a model built in a classical
  setting, not for a type.
- The class without `ExcludedMiddle`. `IsSmoothOn` is a truncation, so
  `cinf_op` cannot depend on the proof (`cinf_op_irrel`), and the laws
  quantify over every proof. The instance on `R` then needs no
  hypothesis. The instances that must produce a proof of smoothness
  (`SmoothFun m`, the ring operations, `DualR`) sit under
  `ExcludedMiddle` and `Funext`, because `issmoothon_compose` does.
- Hadamard with the centre as a variable does not follow from
  `hadamard` used as a black box: its `g j` is smooth in `x` for one
  fixed `c`, and the forms above need joint smoothness in `(x, y)`.
  Applying `hadamard` on `ℝ^{2n}` at the origin to `f(y) − f(x)` leaves
  terms `x_j (a_j(y) − a_j(x))` of the same kind. The direct route is
  `g_j(x, y) = ∫₀¹ ∂_jf(x + t(y − x)) dt`, with a lemma that
  `z ↦ ∫₀¹ F(z, t) dt` is smooth for `F` smooth on `ℝ^{N+1}`. Quince
  has that lemma only for radial integrands (`radial_partial`,
  `radial_integral_continuous`).
- `DualR` is a record of its own in a scratch file. Row (a1) plans
  `dualnum A` in `Algebra/DualNumbers.v`; when it lands, put the
  C^∞-structure on `dualnum R` and drop `DualR`. Do not put instances
  on `R * R`: `Algebra/ProductRing.v` has the componentwise product
  there.
- Finitely generated C^∞-rings need quotient types of `SmoothFun n` by
  ideals, hence set quotients and (d2). "Germ-determined" quantifies
  over the points `C → R` of a ring, a predicate; the category `𝔹` is
  then a large induced precategory, and sheaves on it raise the
  universe questions of row (c)'s first instance.
- Excluded middle in the model's logic. The Kock–Lawvere axiom fails
  for types under `ExcludedMiddle`, and holds for the ring object of
  the presheaf category; state Axiom B as an isomorphism of
  presheaves, as `sdg_psh_kock_lawvere` of row (c) does.
- Pitfalls that may apply: `universes-diagnosis.md` (a class
  hypothesis in a section `Context` fixes universes);
  `instances-missing.md` (the derived ring operations are definitions,
  so pass them with `@` as the statements above do).

**Split.** (d1) to (d3) are the first pieces; the rest have locators
only.

- (d1) C^∞-rings, homomorphisms, `R`, `C^∞(ℝᵐ)` free, the ring under a
  C^∞-ring. Joyce, Definitions 2.1 and 2.6, Examples 2.2 and 2.3,
  pp. 6–8; Kock, Proposition 5.1, p. 153. One or two files in
  `Differential/`. Ready.
- (d3) The dual numbers as a C^∞-ring, existence. Dubuc, Proposition
  1.5 and the formula after it, pp. 243–244. One file. Ready after
  (d1); shares a file with row (a1) if that has landed.
- (d2) Hadamard with the centre as a variable, then
  `cinf_taylor_nilsq` and the universal property of `ℝ[ε]`. Joyce,
  Definition 2.7, p. 8; Kock, (3.1), p. 143, and Proposition 5.2,
  p. 154; Dubuc, Proposition 0.9, p. 240, and Proposition 1.6, p. 244.
  Blocked on the parameter integral.
- (d4) Quotients `C/I`; finitely generated and finitely presented
  C^∞-rings; coproducts. Joyce, Definitions 2.7 and 2.8, pp. 8–9,
  Example 2.23, p. 15; Kock, Proposition 5.4, p. 155.
- (d5) Weil algebras over `ℝ` as C^∞-rings and `B ⊗_ℝ W` as a
  coproduct. Dubuc, Définition 1.4 and Proposition 1.5, pp. 243–244,
  Proposition 1.8, p. 245; Kock, Theorem 5.3, p. 154, Proposition 5.11,
  p. 159. Needs row (c5)'s Weil algebras.
- (d6) The Weil topos and Axiom B in it. Dubuc, pp. 248–249
  (Observations 2.1 and 2.3, Proposition 2.2); Kock, Exercise 9.9,
  p. 189. Needs row (c1)'s argument.
- (d7) Manifolds into the Weil topos: points, open covers, transversal
  pullbacks, `TM = M^D`, `(i(f))′ = i(f′)`. Dubuc, Proposition 0.7,
  p. 238, Propositions 1.10 and 1.11, pp. 246–247, Propositions 2.4 to
  2.15 and Théorème 2.16, pp. 249–258; Kock, Theorem 3.2, p. 143.
- (d8) Local and germ-determined C^∞-rings; `C^∞(M)` finitely
  presented. Joyce, Definitions 2.10, 2.16 and 2.20, Proposition 2.14,
  pp. 9–13, Proposition 3.1, p. 18; Kock, Definitions 6.1 and 6.2,
  pp. 162–163, Theorem 6.6, p. 167.
- (d9) The open-cover topology, sheaves, and the Dubuc or Cahiers
  topos with Axioms A to D. Kock, III.7 and Theorem 8.4, p. 176,
  Theorem 9.4, p. 183; Dubuc, Théorème 4.10, p. 276.
- (d10) The Dedekind reals of a Grothendieck topos, Archimedean local
  C^∞-rings and the local map `π`. Bunge–Dubuc, Proposition 2.1,
  pp. 14–15, Theorems 2.3 and 2.8, pp. 16–18, Theorem 3.1, p. 19.

**Faults in the source.**

- Dubuc, Corollaire of Proposition 0.9, p. 240, says the functions
  `f_k` and `l_k` are unique. The remainder coefficients `l_k` are not
  unique when `n ≥ 2`. Check: `n = 2`, `m = 0`, `h = 0`, `q = (x, y)`;
  `l_{(1,0)} = y`, `l_{(0,1)} = −x` satisfy
  `0 = l_{(1,0)} x + l_{(0,1)} y`, and so does the zero pair. Corrected
  form: the `f_k` are unique and the `l_k` exist, as Kock's
  Proposition 5.2 says; Kock's note 4, p. 203, records the same error
  in his 1981 edition. Read on the rendered p. 240.
- Bunge–Dubuc, (L.H.L.), p. 6, says "(unique)" of the `g_i`. They are
  not unique for `n ≥ 2`: add `x₂ − y₂` to `g₁` and `−(x₁ − y₁)` to
  `g₂`. Their proof of Theorem 1.1 (pp. 4–8) uses only existence. Read
  on the rendered p. 6.
- Bunge–Dubuc, p. 14, the definition of "archimedian" is printed
  `∀x ∈ A [⋁_{n∈ℕ} (−n < x ∨ x < n)]`. It should read
  `−n < x ∧ x < n`: Proposition 2.1 (b), pp. 14–15, pairs it with the
  covering `ℝ = ⋃_{n∈ℕ} (−n, n)`. With `∨` the formula would follow
  from locality at `n = 1`, since `(−1, ∞)` and `(−∞, 1)` are a finite
  cover of `ℝ`; that remark is this hint's. Read on the rendered p. 14
  at four times scale.
- Joyce, Definition 2.7, p. 8: the displayed consequence writes
  `Φ_{g_i}(c′₁, …, c′ₙ, c₁, …, cₙ)`; by the formula above it, with
  `y = c′` and `x = c`, the arguments are `(c₁, …, cₙ, c′₁, …, c′ₙ)`.
  Harmless for the conclusion. Read on the rendered p. 8.
- Kock, p. 189: the remark says `R_ded` is "represented from the
  outside" by `C⁰(ℝ)`. By his definition of that phrase, (9.2),
  p. 179, the inclusion `C^∞(ℝ) ⊆ C⁰(ℝ)` would induce a map
  `R_ded → R`, not the stated `R → R_ded`. Read the remark as
  `R_ded(M) = C⁰(M)`, which gives the stated direction. This reading
  is this hint's, not checked in another source.

**Checked against.** Dubuc, pp. 232, 240, 241, 243, 244, 248, 249, 259,
276 (rendered pages), pp. 231, 233, 238, 242, 245–247, 250–258, 262,
267, 277–278 (page text, which is OCR). Bunge–Dubuc, pp. 6, 11, 13–19
(rendered pages), pp. 4, 10 (page text). Joyce, pp. 6–8, 10, 15
(rendered pages), pp. 5, 9, 11–13, 18–19 (page text). Kock, pp. 142,
143, 152, 154, 155, 189 (rendered pages), pp. 93, 147, 149, 151, 153,
158–159, 162–163, 167–168, 173, 175–176, 178–179, 183, 203 (page
text). The Quince
declarations named were found by `git grep` at `2c4ebfcd`, and the
statements typecheck there.

## SDG (e)

Blocked on row (a)'s class (sub-node (a1)) and on section 9's row
"Presented commutative rings"; Postulate J for Weil algebras also on
its row "Weil algebras".

**Statements.** Cherubini, Coquand and Hutzler, v2:

- Introduction, p. 3: "The Kock-Lawvere axiom used in synthetic
  differential geometry might be stated as the SQC axiom restricted to
  (external) Weil-algebras, whose spectra correspond to pointed
  infinitesimal spaces." This remark is the paper's only statement of
  the row's claim; a search of the page text for "Kock" and "Weil"
  finds no numbered result or proof.
- Section 1.1, p. 4 (page text): `∃` and `∨` are propositionally
  truncated.
- Definition 1.3.1, p. 5: a commutative ring `R` is local if `1 ≠ 0` in
  `R` and if for all `x, y : R` such that `x + y` is invertible, `x` is
  invertible or `y` is invertible.
- Definition 1.3.2, p. 5: a finitely presented `R`-algebra is an
  `R`-algebra `A` such that there merely are natural numbers `n, m`,
  polynomials `f₁, …, f_m : R[X₁, …, Xₙ]` and an equivalence of
  `R`-algebras `A ≃ R[X₁, …, Xₙ]/(f₁, …, f_m)`.
- Definition 1.3.9, p. 6: `Spec A :≡ Hom_{R-Alg}(A, R)` for a finitely
  presented `R`-algebra `A`. Definition 1.3.11, p. 6:
  `D(f) :≡ (x : Spec A) ↦ (x(f) is invertible)`.
- Definition 1.3.13, p. 7: `f₁, …, fₙ : A` is unimodular if
  `(f₁, …, fₙ) = (1)` as ideals; `Um(A)` is the type of unimodular
  sequences.
- Axiom (Loc), p. 7: `R` is a local ring.
- Axiom (SQC), p. 7: for any finitely presented `R`-algebra `A`, the
  homomorphism `a ↦ (φ ↦ φ(a)) : A → (Spec A → R)` is an isomorphism
  of `R`-algebras.
- Axiom (Z-choice), p. 7: for `A` finitely presented and
  `B : Spec A → 𝒰` a family of inhabited types,
  `(Π_{x : Spec A} ‖B(x)‖) → ‖((f₁, …, fₙ) : Um(A)) × Π_i Π_{x : D(f_i)} B(x)‖`.
- Proposition 2.2.3 (using Loc, SQC), p. 8: (a) `x : R` is invertible
  iff `x ≠ 0`; (b) a vector `x : Rⁿ` is non-zero iff one of its entries
  is invertible; (c) `x : R` is nilpotent iff `¬¬(x = 0)`.

Myers, v1, p. 31, for the derivation the row needs:

- Postulate J: for every Weil algebra `W` over `R`, the evaluation map
  `w ↦ φ ↦ φ(w) : W → (Spec_R W → R)` is an isomorphism.
- Remark 4.1.6: for a finitely presented `A`, `Spec_R(A)` is the set of
  solutions `(r₁, …, rₙ) : Rⁿ` of its relations;
  `Spec_R(R[x]/(x²)) ≃ {ε : R | ε² = 0} ≡ D`; the evaluation map sends
  `a + bx` to `ε ↦ a + bε`; so every `f : D → R` is
  `f(ε) = a + bε` for unique `a` and `b`, and `a = f(0)`.

The statements to prove: under (SQC), `R` satisfies row (a)'s
`IsKockLawvere` and `IsKockLawvereAll`; and for a Weil algebra in
Myers's sense (Definition 4.1.1, p. 31), Postulate J is (SQC) at that
algebra. The three axioms themselves are hypotheses, as the row says.

**Route.**

1. Presentations over `R`, bundled as a `CommutativeRing`: section 9's
   `RingPresentation R`, `rpres_cring ξ`, and `rpres_sol ξ idmap` for
   the spectrum (Myers's Remark 4.1.6; `rpres_hom_equiv ξ idmap` is the
   equivalence with homomorphisms). The evaluation map is
   `fun x c => rpres_rec ξ idmap c x`.
2. State (SQC) over presentations: for every presentation the
   evaluation map is an equivalence. This departs from the paper, which
   quantifies over all finitely presented algebras; the two agree
   because being an equivalence is a proposition and a finitely
   presented algebra is merely isomorphic to a presented one. The
   presentation form has no universe quantifier.
3. `R[X]/(X²)`: its spectrum is `D` (a homomorphism is determined by
   the image `d` of `X`, and `d * d = 0`); it is `dualnum R`, by the
   universal properties; the evaluation map is row (a)'s `α`. So (SQC)
   makes `α` an equivalence, which is the axiom
   (`iskocklawvere_isequiv_alpha`).
4. `R[X]/(X^{k+1})` is `rpres_trunc R k`: its spectrum is `D_k`
   (`rpres_trunc_sol_iff`), and it is the Weil algebra on
   `weil_trunc_consts` by `rpres_trunc_equiv`, proved by universal
   properties with no division; the evaluation map sends `Σ a_i X^i`
   to `d ↦ Σ a_i d^i`. So (SQC) gives Axiom 1′.
5. Weil algebras: define them as Myers does; Postulate J is then an
   instance of step 2.

**Lemmas in build order** (proposed names).

Sub-node (e1), the hypotheses:

- `IsLocalRing R`: `1 ≠ 0`, and `ring_unit (x + y)` gives merely
  `ring_unit x` or `ring_unit y`.
- `rpres_eval ξ x c := rpres_rec ξ idmap c x`, from section 9's
  `rpres_cring ξ` to functions on `rpres_sol ξ idmap` (the solutions of
  `ξ` in `R`); it preserves the ring operations pointwise, because each
  `rpres_rec` is a ring homomorphism.
- `rpres_spec_equiv_hom` is section 9's `rpres_hom_equiv ξ idmap`:
  `rpres_sol ξ idmap` is equivalent to the `R`-algebra homomorphisms
  `rpres_cring ξ → R` (Definition 1.3.9).
- `IsSQC R`: every `rpres_eval ξ` is an equivalence.
- `unimodular`, the subtype `D(f)`, and `IsZariskiChoice R`, stated as
  on p. 7. Nothing in this row uses it.

Sub-node (e2), the Kock–Lawvere axiom:

- `rpres_dual_iso`: `R[X]/(X²)`, which is `rpres_trunc R 1`, is
  `dualnum R`, and its spectrum is `nilsq R`.
- `sqc_kock_lawvere`: `IsSQC R → IsKockLawvere R`.
- `sqc_kock_lawvere_all`: `IsSQC R → IsKockLawvereAll R`.
- `sqc_kock_lawvere_cross` (optional, for row (b3)):
  `IsSQC R → IsKockLawvereCross R`, from `R[X₁, …, Xₙ]/(X_i X_j)`,
  which is `weil_pres (weil_zero_consts R n)`, with its points given by
  `weil_zero_spec_iff`.
- `sqc_weil`: Postulate J for a Weil algebra, that is, `IsSQC` at a
  presentation with section 9's `IsWeilPresentation`.

Sub-node (e3), optional: Propositions 2.2.1 to 2.2.3, p. 8. With
(Loc), `1 ≠ 0`, so row (a)'s `sdg_not_excluded_middle` applies.

**Already in Quince.**

- `Algebra/AlgebraOver.v`: `IsAlgebra R A` (a ring, a left module and
  two scalar laws) and `algebra_map`. An algebra homomorphism is an
  `IsRingHom` that is an `IsModuleHom`.
- `Algebra/RingUnits.v`: `ring_unit`, `ishprop_ring_unit`.
- `Algebra/PolyDegree.v`: `deg_lt`, `IsMonicDeg`.
  `Algebra/PolyDivision.v` (under `Funext`): `division`,
  `division_unique`, `pdiv_pmod`, `deg_lt_pmod`, for step 4.
- `Algebra/IdealGenerated.v`: `ideal_principal`,
  `ideal_principal_multiples`. `Algebra/QuotientRing.v`: as in row (c).
- `Algebra/PolyEval.v`: `peval`, `peval_unique`, for the spectrum of a
  quotient of `poly`.
- Localization files exist (`Algebra/Localization.v`,
  `LocalizationRing.v`, `LocalizationRec.v`); they were not read.
- From row (a), proposed: `dualnum`, `IsKockLawvere`,
  `IsKockLawvereAll`. From section 9's rows, proposed: `mpoly`,
  `RingPresentation`, `rpres_cring`, `rpres_sol`, `rpres_rec`,
  `IsWeilPresentation`.
- Missing: a local ring class (no `IsLocalRing`), unimodular sequences.

**Obstacles.**

- The remark says "(external)" Weil algebras. `IsSQC` as a hypothesis
  quantifies over every presentation in the context, which is more than
  the external ones; this is the paper's axiom, not a strengthening.
- The cases `R[X]/(X²)` and `R[X]/(X^{k+1})` need only one-variable
  `poly`. `IsSQC` itself needs section 9's row "Presented commutative
  rings". If that row is late, a restricted class over one-variable
  presentations would let (e2) start, but it would not be the paper's
  axiom; say so in the file if that is done.
- The disjunction in (Loc) is truncated (the paper's section 1.1).
- (SQC) with (Loc) refutes excluded middle, through row (a). No file
  takes `ExcludedMiddle`.
- The paper works with univalence throughout; steps 1 to 5 should need
  `Funext` only, which was not checked.
- The published MSCS version was not available; cite the arXiv
  numbering and the version.

**Split.** (e1), after section 9's row "Presented commutative
rings": Definitions 1.3.1 to 1.3.13 and the axioms,
pp. 5–7. (e2), after (a1), and after (a4) for `sqc_kock_lawvere_all`:
the remark on p. 3; Myers p. 31. (e3), optional: p. 8.

**Faults in the source.**

- Cherubini, Coquand and Hutzler give the row's claim only as the
  introductory remark quoted above, with no proof. That is not a fault,
  but the derivation has to come from elsewhere; Myers's Remark 4.1.6
  has it for `R[x]/(x²)`.
- Myers, Remark 4.1.6, p. 31, has two misprints, read on the rendered
  page: the presented algebra is printed without the quotient slash,
  and the relations are listed as `f₁, …, fₙ` where `f₁, …, f_m` is
  meant.

**Checked against.** Cherubini, Coquand and Hutzler, pp. 3, 5–8 (rendered
pages), p. 4 (page text); Myers, p. 31 (rendered pages). Not read:
Cherubini, Coquand and Hutzler, published version. The Quince declarations
named were found by `git grep` at `1fdfd005`; nothing was typechecked.

## Modal differential geometry

Status: ready, in five sub-nodes; the fifth, the reflective
factorization system of "Modal descent", is reachable over the
kernel's closed core under `Funext`.
Nothing of the row is in Quince (`git grep -i` for
`etale`, `étale`, `formal disk`, `formal_disk`, `coreduc` over
`theories` and `docs/concept-map` finds only this row). The row needs
only section 0's kernel, and the kernel modules it needs
(`Modalities.Modality`, `Modalities.ReflectiveSubuniverse`,
`Limits.Pullback`, `HFiber`, `Truncations.Core`) are in the closed
core. The files go in `theories/Synthetic/`, which today holds only
its README.

**Statements.** Setting. The thesis assumes a map `I : U → U` with units
`ι_A : A → IA`, calls `A` coreduced when `ι_A` is an equivalence, and
asks: (i) `ι_{IA}` is an equivalence for every `A`; (ii) for
`B : IA → U` with every `B(a)` coreduced, a term
`I-induction : (Π_{a:A} B(ι_A(a))) → (Π_{a:IA} B(a))` with
`I-compute : (s : Π_{a:A} B(ι_A(a))) → (Π_{a:A} s(a) = I-induction(s)(ι_A(a)))`;
(iii) identity types of coreduced types are coreduced (thesis, Axiom
3.4.1, pp. 41–42). The article asks instead that for every
`B : IA → U` the map
`_ ∘ ι_A : (Π_{a:IA} I B(a)) → (Π_{a:A} I B(ι_A(a)))` is an equivalence
(article, Axiom 2.5, p. 11). `If : IA → IB` and the naturality
homotopy are thesis Definition 3.4.2 (p. 42) and article Definition 2.8
(p. 13). Departure: the hint proves nothing about these axioms; every
file takes the kernel's `O : Modality` as a section variable, which
supplies (i)–(iii) as `O_ind`, `O_ind_beta` and the kernel's closure
lemmas.

1. Infinitesimally close. For `x, y : A`, `x` is infinitesimally close
   to `y` when there is a witness in `ι_A(x) = ι_A(y)` (thesis,
   Definition 4.2.1, p. 53; article, Definition 3.1, p. 15, which
   writes `x ∼ y :≡ (ι_A(x) = ι_A(y))`).
2. Maps respect it. For `f : A → B` there is `f̃ : (x ∼ y) → (f(x) ∼ f(y))`,
   sending `γ` to `η_f(x)⁻¹ • If(γ) • η_f(y)` (article, Remark 3.2,
   p. 16; thesis, Remark 4.2.2 (✓), p. 53, with the two naturality
   paths named `η` and `ζ`).
3. Formal disk. For `a : A`, `D_a :≡ Σ_{x:A} ι_A(x) = ι_A(a)`;
   equivalently the fibre of `ι_A` at `ι_A(a)`; equivalently the
   pullback of `ι_A : A → IA` along the point `1 → IA` at `ι_A(a)`
   (thesis, Definition 4.2.3, pp. 53–54; article, Definition 3.3,
   pp. 16–17).
4. Formal disks are infinitesimal. For any `x : X`, `I(D_x) = 1`
   (article, Proposition 3.4, p. 17; not in the thesis). Departure:
   state it as `Contr (O (D_x))`, the kernel's `IsConnected O (D_x)`;
   the source's equality of types is that statement under univalence.
5. Differential. For `f : A → B` there is `df : Π_{x:A} D_x → D_{f(x)}`,
   with `df_a` sending `(x, ε)` to `(f(x), η_f(x)⁻¹ • If(ε) • η_f(a))`
   (thesis, Remark 4.2.4 (✓), p. 54, written `d(f)(a)`; article,
   Remark 3.5, p. 18). Departure: the article prints the last factor
   as `η_f(x)`; see Faults.
6. Chain rule. For `f : A → B`, `g : B → C` and all `x : A`,
   `d(g ∘ f)_x = (dg)_{f(x)} ∘ df_x` (article, Lemma 3.6, p. 18; not in
   the thesis). Departure: state it pointwise, for every element of
   `D_x`, so that it needs no `Funext`.
7. Formal disk bundle. `T_∞ A :≡ Σ_{x:A} D_x`; equivalently the
   pullback of `ι_A` along `ι_A`; its projection to `A` is the first
   one (thesis, Definition 4.2.5 (✓), p. 55; article, Definition 3.7,
   p. 19).
8. Bundle map. `T_∞ f :≡ (a, ε) ↦ (f(a), df_a(ε))` (thesis, Definition
   4.2.7, p. 56; article, Definition 3.8, p. 19).
9. Equivalences and paths act on disks. (a) If `f : A → B` is an
   equivalence, so is `df_x : D_x → D_{f(x)}` for all `x : A`. (b) A
   path `γ : x = y` gives an equivalence `D_x ≃ D_y` (thesis, Lemma
   4.2.8 (✓), p. 56; article, Lemma 3.11, p. 20).
10. Structures that trivialize the bundle. The thesis uses a left
    invertible H-space structure on `X`: a unit `e : X`, a
    multiplication `μ : X × X → X`, terms of `Π_{x:X} μ(e, x) = x` and
    `Π_{x:X} μ(x, e) = x`, and a proof that for every `a : X` the right
    translation `x ↦ μ(x, a)` is an equivalence (thesis, Definition
    3.3.1, p. 37). The article uses a homogeneous type: `e : A`,
    `t : Π_{x:A} A ≃ A`, `p : Π_{x:A} t_x(e) = x` (article, Definition
    3.9, p. 20). A left invertible H-space is homogeneous with
    `t_x :≡ (y ↦ μ(y, x))` and `p_x` the left unit law; this is the
    hint's remark, and it is the translation the thesis's proof of
    Theorem 4.2.9 uses.
11. Triviality theorem. Let `V` be a left invertible H-space (thesis)
    or a homogeneous type (article) and `D_e` the formal disk at its
    unit. (a) For all `x : V` there is an equivalence `ψ_x : D_x → D_e`.
    (b) There is an equivalence `T_∞ V → V × D_e` commuting with the
    first projections to `V` (thesis, Theorem 4.2.9 (✓), p. 57;
    article, Theorem 3.12, p. 21). The thesis gives a second form:
    `T_∞ V ≃ D × V` over `V × V`, where `T_∞ V → V × V` is `(π1, π2)`
    and `D × V → V × V` is `(d, g) ↦ (π1(d) • g, g)` (thesis, Theorem
    4.2.10 (✓), p. 58); it rests on thesis section 3.3's difference
    map and is a later target.
12. The disk at the unit is homogeneous. If `A` is homogeneous with
    unit `e : A`, then `D_e` is homogeneous (article, Theorem 3.13,
    p. 22; not in the thesis).
13. Formally étale. `f : A → B` is formally étale when its naturality
    square (`ι_A`, `f`, `If`, `ι_B`) is a pullback (article, Definition
    3.14, p. 23); in the thesis's form, when the map
    `φ : A → B ×_{IB} IA` induced by the naturality square is an
    equivalence (thesis, Definition 4.4.1 (c), pp. 68–69, which also
    defines formally unramified and formally smooth by `φ` being a
    1-monomorphism or a 1-epimorphism). Myers gives the same
    definition for any modality `♦` and calls it `♦`-étale (Myers,
    Definition 3.2.1, p. 25).
14. Closure. (a) If `f : A → B` and `g : B → C` are formally étale, so
    is `g ∘ f`; if `g ∘ f` and `g` are formally étale, so is `f`.
    (b) Equivalences are formally étale. (c) Maps between coreduced
    (`I`-modal) types are formally étale. (d) All fibres of a formally
    étale map are coreduced (thesis, Lemma 4.4.3, pp. 71–72; article,
    Lemma 3.15, p. 24).
15. Étale maps and disks. If `f : A → B` is formally étale then
    (a) `df_x` is an equivalence for all `x : A`, and (b) the square
    `T_∞ A → T_∞ B` over `f : A → B` is a pullback (article, Lemma
    3.16, p. 25; thesis, Lemma 4.4.6 (✓), p. 72, for (b) and Remark
    4.4.7, p. 73, for (a)).
16. A type is formally étale (its map to `1` is) if and only if it is
    coreduced (thesis, Definition 4.4.8 and Remark 4.4.9 (i),
    pp. 73–74).
17. Converse of 15. For a modality `○` and any `f : A → B` consider:
    (i) `f` is `○`-étale; (ii) the square of first projections
    `T○A → T○B` over `f : A → B` is a pullback. Then (i) implies
    (ii), and if `η_A : A → ○A` is surjective, (ii) implies (i)
    (Modal descent, Proposition 3.7, pp. 7–8; this is the result Myers
    cites on his p. 44). Its proof shows that (ii) holds exactly when
    every `D○(f, x) : D○(A, x) → D○(B, f(x))` is an equivalence, which
    is the article's form: if `ι_A` is surjective and `df_x` is an
    equivalence for all `x : A`, then `f` is formally étale (article,
    Remark 3.17, p. 25). Modal descent defines the disk as
    `D○(A, a) :≡ Σ_{x:A} η(a) = η(x)` (Definition 3.5, p. 7), the path
    reversed from the thesis's, and the disk bundle as
    `T○A :≡ Σ_{x:A} D○(A, x)` (Definition 3.6, p. 7). The modal units
    are surjective if and only if every proposition is modal
    (Corollary 2.8, p. 5, recalled there without proof). The thesis's
    Remark 4.4.2 (p. 69) states a different condition, which fails;
    see Faults.
18. Pullback stability. If `f : A → B` is formally étale and
    `f' : A' → B'` is a pullback of `f`, then `f'` is formally étale
    (article, Theorem 3.18, p. 26; not in the thesis).
19. Corollary. (a) For `x : X` the inclusion `D_x → X` is formally
    étale. (b) Any pullback of a map between `I`-modal types is
    formally étale (article, Corollary 3.19, p. 26). The thesis has (a)
    only for a left exact `I` (thesis, Remark 4.4.4 and Example 4.4.5,
    p. 72).
20. Factorization. `f : A → B` factors over
    `C_f :≡ Σ_{x:IA, y:B} (If)(x) = ι_B(y)` by
    `l_f :≡ (u : A) ↦ (ι_A(u), f(u), η_f(u))` and
    `r_f :≡ ((x, y, p) ↦ y)`; `I(l_f)` is an equivalence and `r_f` is
    formally étale (article, Remark 3.20, p. 27, given there as a
    sketch; the source writes `η_f` for `η_f(u)`).
21. The reflected sum. For `B : IA → U`,
    `I(Σ_{x:A} B(ι_A(x))) ≃ Σ_{x:IA} I(B(x))` (article, Proposition
    2.11, p. 15; not in the thesis). The article's proof of 18 uses it.
22. Cancellation on the left factor. If `f : A → B` is `♦`-étale,
    `g ∘ f` is `♦`-étale and `♦f` is surjective, then `g` is `♦`-étale
    (Myers, Lemma 5.4.12, p. 50). Departure: the source prints
    `g : B → A`; its diagram has `g : B → C`; see Faults.

Statements of the fifth sub-node, all from Modal descent:

23. `○`-equivalences. `f : A → B` is a `○`-equivalence if
    `○f : ○A → ○B` is an equivalence (Definition 6.1, p. 15). (i) They
    satisfy 3-for-2. (ii) `f` is one if and only if for every
    `○`-modal `X` the precomposition `f* : (B → X) → (A → X)` is an
    equivalence. (iii) Every `○`-connected map is one (Proposition
    6.3, p. 15, recalled there from Christensen, Opie, Rijke and
    Scoccola without proof).
24. Orthogonal factorization system. A pair `(L, R)` of classes of
    maps, each a proposition on maps, such that (i) both contain all
    equivalences and are closed under composition; (ii) every
    `f : X → Y` has a type `im(f)` and maps `f_L : X → im(f)` in `L`,
    `f_R : im(f) → Y` in `R` with a homotopy `f_R ∘ f_L ∼ f`;
    (iii) for every `i : A → B` in `L` and `f : X → Y` in `R` the
    square from `X^B` to `Y^B` and `X^A`, over `Y^A`, is a pullback
    (Definition 2.6, pp. 4–5). The definition does not list uniqueness
    of factorizations; it follows from (iii) and the paper does not
    prove it.
25. The reflective factorization system. With `L` the
    `○`-equivalences and `R` the `○`-étale maps, `(L, R)` is an
    orthogonal factorization system (Definition 7.1 and Theorem 7.2,
    p. 17; proof pp. 17–18). The factorization of `f : A → B` is the
    gap map `A → B ×_{○B} ○A` followed by `pr1`. This is the theorem
    Myers states as his Theorem 3.2.3 (p. 26), and it completes the
    article's Remark 3.20 (statement 20). Modal descent does not
    state the converse half of Myers's wording, that a map right
    orthogonal to all `○`-equivalences is `○`-étale.
26. `○` preserves pullbacks along étale maps, and more. For a
    pullback square with `p' : E' → B'` over `p : E → B`, top
    `g : E' → E`, bottom `f : B' → B`: if `E` and `B` are modal, the
    square `○E' → E` over `○B' → B`, with left map `○p'` and the
    extensions of `g` and `f`, is a pullback (Proposition 5.1, p. 12);
    if `p` is `○`-étale, the square `○E' → ○E` over `○B' → ○B` is a
    pullback and `p'` is `○`-étale (Corollary 5.2, p. 13); if `p`,
    `p'` are `○`-étale and `f` is a `○`-equivalence, `g` is a
    `○`-equivalence (Proposition 6.5, p. 16; page text only).
27. Any commuting square as in 26 in which `p`, `p'` are `○`-étale
    and `f`, `g` are `○`-equivalences is a pullback (Proposition 7.3,
    p. 18).
28. If `I` is modal and `p_i : E_i → B_i` is `○`-étale for each
    `i : I`, the map on total spaces `Σ_i E_i → Σ_i B_i` is
    `○`-étale (Proposition 7.4, p. 18).
29. Descent along a `○`-equivalence. In a diagram of two squares
    side by side, `E'' → E' → E` over `B'' → B' → B`, with
    `h : B'' → B'` a `○`-equivalence, the vertical maps of the right
    square `○`-étale and the left square a pullback: the outer
    rectangle is a pullback if and only if the right square is
    (Theorem 6.6, p. 16; page text only).
30. Test cases. A map `f : A → B` is `(−1)`-étale if and only if
    `A → is_equiv(f)` (Example 3.2, p. 6); a map is `(−2)`-étale if
    and only if it is an equivalence (Remark 3.11, p. 9; page text
    only).

Later targets, in Modal descent: the modal descent theorem, that
pulling back along `η : X → ○X` is an equivalence from maps into `○X`
with modal domain to `○`-étale maps into `X` (Definition 5.3 and
Theorem 5.4, p. 14), and its extension to `○`-equivalences (Theorem
6.4, p. 15); both compare types of types and need `Univalence`. The
characterization of the orthogonal factorization systems that arise
this way, and the equivalence of modalities with them (Theorems 7.5,
p. 19, and 7.6, p. 20). `○`-locally trivial maps (Definition 4.1,
Proposition 4.2, p. 11). The `n`-étale maps as those right orthogonal
to `1 → S^{n+1}` (Theorem 3.10, p. 9), which needs spheres, and
`Synthetic/` may not import `SyntheticHomotopy/`. These locators were
read in the page text only.

Other later targets: the second triviality theorem (thesis,
Theorem 4.2.10, p. 58). Fibre bundles, `V`-manifolds and
`G`-structures (thesis sections 4.3, 4.5, 4.6; article section 4) use
univalence and propositional truncation heavily. Myers's geometric
results concern the crystalline modality, nullification at
`D :≡ {x : R | x ≈ 0}` (Myers, Definition 4.3.1, p. 36; read in the
page text only), in a type theory with crisp variables and cohesion,
which Rocq does not have.

**Route.**

1. Define closeness, the disk as `hfiber ι_A (ι_A a)` and the
   differential (statements 1–3, 5). Statement 4 is then one line:
   for a modality the unit is an `O`-connected map (`conn_map_to_O`),
   and an `O`-connected map is one whose fibres are `O`-connected.
2. Work throughout with the map on fibres of the units. For `z : O A`
   the kernel's `functor_hfiber η_f z` maps the fibre of `ι_A` at `z`
   to the fibre of `ι_B` at `Of z`. The differential `df_a` is that
   map at `z = ι_A a` followed by transport along `η_f(a)`; this is
   how to read the article's remark (proof of Lemma 3.6) that `df_x`
   is the map induced by the pullback property.
3. Fibre maps compose: for `u` in the fibre at `z`, transporting
   `functor_hfiber η_{g∘f} z u` along `O_functor_compose f g z` gives
   `functor_hfiber η_g (Of z) (functor_hfiber η_f z u)`. Prove it by
   destructing `u` to `(x, idpath)`; what is left is the kernel's
   `to_O_natural_compose f g x`. The chain rule (6) is the case
   `z = ι_A a`.
4. A square is a pullback exactly when its fibre maps are equivalences
   (`ispullback_isequiv_functor_hfiber`,
   `isequiv_functor_hfiber_ispullback`). So `f` is formally étale if
   and only if `functor_hfiber η_f z` is an equivalence for every
   `z : O A`. With step 3 and two-out-of-three for equivalences this
   gives 14 (a), 15 (a), 17 and 22; 14 (b), (c) hold because both
   fibres are then contractible or because `ι_A`, `ι_B` are
   equivalences.
5. For 14 (d): the gap map `A → Pullback (Of) ι_B` is an equivalence
   and `f` is the projection after it; the projection is a pullback of
   `Of`, a map between modal types, so it is a modal map
   (`mapinO_between_inO`, `mapinO_pullback'`), and so is `f`
   (`mapinO_isequiv`, `mapinO_compose`).
6. Triviality (11): `ψ_x` is the inverse of the composite of
   `d(t_x)_e : D_e ≃ D_{t_x(e)}` (9 (a)) with transport along
   `p_x : t_x(e) = x` (9 (b)); (b) is the sum of the `ψ_x` over `V`.
7. For 12 the article constructs a homogeneous structure on `IA`
   first and leaves the last family of equalities to its Agda
   formalization (p. 23). A direct route, this hint's own and not
   checked against that formalization: for `(y, q) : D_e` with
   `q : ι(y) = ι(e)`, take the translation `D_e → D_{t_y(e)} → D_y → D_e`,
   namely `d(t_y)_e`, then transport along `p_y`, then
   `(x, s) ↦ (x, s • q)`. Each is an equivalence. It sends the unit
   `(e, refl)` to `(t_y(e), ap ι p_y • q)` up to the cancellation
   `η⁻¹ • refl • η = refl`, and the path to `(y, q)` is `p_y` in the
   first component, with the second component closed by the transport
   rule for paths with a moving left end. No `Funext` is used.
8. Pullback stability (18), in the order: 21, then the special case
   "for `g : P → O X` with `P` modal, the projection
   `Pullback ι_X g → X` is formally étale", then 18, then 19 and 20.
   For 21 the map `Σ_{x:A} B(ι_A x) → Σ_{z:OA} B(z)` over `ι_A` is
   `O`-connected (`conn_map_functor_sigma` with `conn_map_to_O`),
   hence inverted by `O` (`O_inverts_conn_map`), and
   `equiv_sigma_inO_O` moves `O` inside the sum over the modal base.
   For the special case, the domain is `Σ_{x:X} hfiber g (ι_X x)`, its
   reflection is `P` by 21 (the fibres of `g` are modal), and the gap
   map of the naturality square is then a reassociation of sums. For
   18, `f` is a pullback of `Of` along `ι_B` by definition, so `f'` is
   a pullback of `Of` along `ι_B ∘ ψ`, which `η_ψ` identifies with
   `Oψ` after `ι_{B'}`; so `f'` is the projection in the special case
   for `g` the pullback of `Of` along `Oψ`, a map between modal types
   (`inO_pullback`). This follows the article's proof; the laborious
   step, which that proof passes over in one sentence, is identifying
   `O` of the projection with `g` under the equivalence of 21
   (`O_indpaths`, `O_indpaths_beta`).
9. The reflective factorization system (statements 23–29), after
   sub-node (d). The `○`-equivalences are the kernel's `O_inverts`;
   23 (ii) and (iii) are kernel lemmas, and 3-for-2 follows from
   `O_functor_compose` and two-out-of-three for equivalences. The
   left map of lemma 32's factorization is inverted because its
   composite with the projection to `O A` is `ι_A`, and that
   projection is a pullback of `ι_B`, hence `O`-connected
   (`conn_map_pullback`), hence inverted. For orthogonality follow
   the paper's cube in three moves, under `Funext`: mapping out of a
   fixed type preserves pullback squares (`equiv_pullback_corec`,
   `equiv_ispullback_commsq`), so the squares of `B → _` and `A → _`
   over `f`'s naturality square are pullbacks; precomposition with
   `i` is an equivalence on maps into the modal types `O X`, `O Y`
   (`isequiv_precompose_O_inverts`); so the square of 24 (iii) is a
   pullback by pasting, or more safely by comparing fibres as in
   Route step 4. Statements 26–29 are pullback pastings with the
   same care about `O_functor_compose` as in sub-node (d).

Where Modal descent proves statements 13–22, and whether more simply.
One line each; this hint's routes stand.

- 13: same definition (Definition 3.1, p. 6); nothing to prove.
- 14 (a), (b): stated as immediate from the definition (p. 6), with
  no proof; left cancellation is not stated. Not simpler.
- 14 (c): Lemma 3.3 (p. 6), the same two-equivalences argument.
- 14 (d): Remark 3.4 (p. 7), last sentence, the same argument as
  Route step 5.
- 15 and 17: Proposition 3.7 (pp. 7–8) proves both at once from the
  fibrewise criterion for pullbacks (its Theorem 2.1, p. 3), which is
  Route steps 2 and 4; it confirms the route and does not shorten it.
- 16: not stated there.
- 18: simpler. Proposition 5.1 and Corollary 5.2 (pp. 12–14) prove
  pullback stability without statement 21 (the article's Proposition
  2.11): the gap map into the pullback of modal types is
  `O`-connected, so its extension is an equivalence. A session may
  move lemma 34's first part (Proposition 5.1) into sub-node (d),
  ahead of lemma 30, and prove lemma 30 from it; lemmas 28 and 29
  are then not needed for 30, and 28 stays only as statement 21. The
  step that identifies `O` of the projection (`O_indpaths`) remains.
- 19: (b) is used there as a consequence of Lemma 3.3 and Corollary
  5.2 (p. 14); (a) is not stated.
- 20: simpler and complete. The proof of Theorem 7.2 (p. 17) is a
  full proof where the article has a sketch (Route step 9).
- 21, 22: not there. Its Theorem 2.3 (p. 3), descent along surjective
  maps, is stated without proof.

**Lemmas in build order.** Names are proposals; none exists in Quince (checked by `git grep -w`).
`O : Modality` throughout; `A B C : Type`.

Sub-node (a), disks:

1. `inf_close O x y`: the type `ι_A x = ι_A y`.
2. `inf_close_map O f`: for `γ : inf_close O x y`, the path
   `(η_f x)⁻¹ • ap (Of) γ • η_f y` in `inf_close O (f x) (f y)`.
3. `formal_disk O a`: `hfiber ι_A (ι_A a)`, with an `Example` that it
   unfolds to `{x : A & ι_A x = ι_A a}`.
4. `isconnected_formal_disk`: `IsConnected O (formal_disk O a)`.
5. `formal_disk_map O f a : formal_disk O a → formal_disk O (f a)`,
   `(x; γ) ↦ (f x; inf_close_map O f γ)`.
6. `formal_disk_map_fiber`: for every `u`, `formal_disk_map O f a u`
   equals the transport along `η_f a`, in the family
   `w ↦ hfiber ι_B w`, of `functor_hfiber η_f (ι_A a) u`.
7. `unit_fiber_map_compose`: the composition law of Route step 3, for
   every `z : O A` and `u : hfiber ι_A z`.
8. `formal_disk_map_compose`: for every `u : formal_disk O a`,
   `formal_disk_map O (g ∘ f) a u
   = formal_disk_map O g (f a) (formal_disk_map O f a u)`.
9. `isequiv_formal_disk_map`: if `f` is an equivalence, so is
   `formal_disk_map O f a`. `equiv_formal_disk_path`: a path `x = y`
   gives `formal_disk O x <~> formal_disk O y`, by transport.
10. `formal_disk_bundle O A`: `{a : A & formal_disk O a}`;
    `equiv_formal_disk_bundle_pullback`: it is equivalent to
    `Pullback ι_A ι_A`, compatibly with the first projections to `A`.
11. `formal_disk_bundle_map O f`: `functor_sigma f (formal_disk_map O f)`;
    `formal_disk_bundle_map_compose`, pointwise, from 8.
12. Test case, to show the definitions are not vacuous: for
    `O := Tr (-1)`, `formal_disk (Tr (-1)) a <~> A` (the path type in
    a proposition is contractible).

Sub-node (b), homogeneous types:

13. `HomogeneousStructure A`: a unit `e : A`, a family
    `t : forall x : A, A <~> A`, and `p : forall x, t x e = x`.
14. `homogeneous_left_invertible`: the data of thesis Definition 3.3.1
    give a `HomogeneousStructure` with `t x := (y ↦ μ(y, x))`.
    `homogeneous_loops`: for `a : A`, the type `a = a` has one, with
    unit `idpath` and `t q := (r ↦ r • q)`.
15. `equiv_formal_disk_unit`: for a homogeneous `V` and `x : V`,
    `formal_disk O x <~> formal_disk O e`.
16. `equiv_formal_disk_bundle_trivial`: `formal_disk_bundle O V
    <~> V * formal_disk O e`, with first component of the image of `u`
    equal to `u.1`.
17. `homogeneous_formal_disk`: a `HomogeneousStructure` on
    `formal_disk O e`, with unit `(e; idpath)`.

Sub-node (c), formally étale maps:

18. `IsFormallyEtale O f`: the kernel's `IsPullback η_f`, for the
    square `Of ∘ ι_A == ι_B ∘ f`.
19. `isformallyetale_iff_fiber`: `IsFormallyEtale O f` holds if and
    only if `functor_hfiber η_f z` is an equivalence for all `z : O A`.
20. `isformallyetale_compose`, `isformallyetale_cancel`: statement
    14 (a).
21. `isformallyetale_isequiv` (14 (b)); `isformallyetale_inO`: if
    `In O A` and `In O B` then every `f : A → B` is formally étale
    (14 (c)).
22. `mapinO_isformallyetale`: a formally étale map is a modal map,
    `MapIn O f` (14 (d)).
23. `isformallyetale_to_unit`: `A → Unit` is formally étale if and
    only if `In O A` (statement 16).
24. `isequiv_formal_disk_map_etale`: 15 (a).
    `ispullback_formal_disk_bundle_etale`: 15 (b), for the square of
    first projections over `f`.
25. `isformallyetale_formal_disk_map`, under `Funext`: if `ι_A` is
    surjective (the kernel's `IsSurjection ι_A`) and
    `formal_disk_map O f x` is an equivalence for all `x`, then `f` is
    formally étale (statement 17).
26. `isformallyetale_cancel_surjective`, under `Funext`: statement 22
    in its corrected form, with `g : B → C` and `IsSurjection (Of)`.
27. Test case: for `O := Tr (-2)` the map `Empty → Unit` is not
    formally étale, although every `formal_disk_map` of it is
    vacuously an equivalence; so the surjectivity in 25 cannot be
    dropped.
27a. `isformallyetale_tr_minus_two_iff`: for `Tr (-2)`, `f` is
     formally étale if and only if `f` is an equivalence;
     `isformallyetale_tr_minus_one_iff`, under `Funext`: for
     `Tr (-1)`, `f` is formally étale if and only if `A → IsEquiv f`
     (statement 30).
27b. `issurjection_to_O`: if every proposition is `O`-modal, then
     `ι_A` is surjective for every `A` (statement 17's last clause;
     by `O_ind` into the truncated fibre, checked by hand). It
     supplies lemma 25's hypothesis.

Sub-node (d), pullback stability:

28. `equiv_O_sigma_unit`: for `B : O A → Type`,
    `O {x : A & B (ι_A x)} <~> {z : O A & O (B z)}` (statement 21).
29. `isformallyetale_pullback_unit`: for `g : P → O X` with `In O P`,
    the projection `Pullback ι_X g → X` is formally étale.
30. `isformallyetale_pullback`: statement 18, for the kernel's
    `Pullback ψ f` and its projection to `B'`, then for any square
    with `IsPullback`.
31. `isformallyetale_formal_disk_pr1` (19 (a)),
    `isformallyetale_pullback_inO` (19 (b)).
32. `etale_factor O f`: `{z : O A & {y : B & Of z = ι_B y}}`, with
    `etale_factor_left : A → etale_factor O f`,
    `u ↦ (ι_A u; f u; η_f u)`, and `etale_factor_right`, the
    projection to `B`; `etale_factor_right ∘ etale_factor_left` is
    `f` by computation; `O_inverts O etale_factor_left`;
    `IsFormallyEtale O etale_factor_right` (statement 20).
    The left map is inverted by the argument of
    Route step 9 (Modal descent, proof of Theorem 7.2, p. 17); the right
    map is étale by lemma 31's `isformallyetale_pullback_inO`.

Sub-node (e), the reflective factorization system; `Funext` from
lemma 35 on:

33. `O_inverts_compose`, `O_inverts_cancelL`, `O_inverts_cancelR`:
    3-for-2 for `O_inverts O` (statement 23 (i)).
34. `ispullback_O_functor_inO`: Proposition 5.1 (statement 26, first
    part). `ispullback_O_functor_etale`: Corollary 5.2 (i).
    `O_inverts_pullback_etale`: Proposition 6.5.
35. `ispullback_postcompose`: if a square is a pullback, so is the
    square of maps out of any fixed type into it.
36. `ispullback_precompose_etale`: statement 24 (iii) for `i` with
    `O_inverts O i` and `f` formally étale; the commuting homotopy of
    the square of function types is reflexivity.
37. `etale_lift`: for such `i`, `f` and a commuting square
    `u : A → X`, `v : B → Y`, the type of diagonal fillers, read as
    the fibre of the gap map of lemma 36's square, is contractible.
38. `ispullback_etale_O_inverts`: statement 27.
39. `isformallyetale_functor_sigma`: statement 28.
    `ispullback_descent_O_inverts`: statement 29.
40. Optional, last: `etale_factsys O`, an inhabitant of the kernel's
    `FactorizationSystem` with first class `O_inverts O`, second
    class `IsFormallyEtale O` and `factor` given by lemma 32. Its
    field `path_factor` asks for an equivalence between any two
    factorizations. Modal descent does not prove uniqueness in this
    form. A route, this hint's own and only sketched by hand: for a
    factorization `(I, l, r)`, `r` étale identifies `I` with the
    pullback of `O r` along `ι_B`, and `O l : O A <~> O I` carries
    that to `etale_factor O f`.

**Already in Quince.** Nothing of the row. The model for a Quince file over a kernel modality
is `theories/SyntheticHomotopy/LexModality.v`: it imports
`HFiber`, `Limits.Pullback`, `Modalities.Modality` and takes
`(O : Modality)` as a section variable. `theories/Synthetic/` may not
import it or any other `SyntheticHomotopy/` file.

From the kernel (Coq-HoTT at `fd312335`; statements read):

- `Modalities/ReflectiveSubuniverse.v`: `O_functor`, `to_O_natural`
  (`O_functor f ∘ to O A == to O B ∘ f`), `O_functor_compose`,
  `to_O_natural_compose`, `O_rec`, `O_rec_beta`, `O_indpaths`,
  `O_indpaths_beta`, `isequiv_to_O_inO`, `isequiv_O_functor`,
  `isequiv_O_inverts`, `isequiv_O_rec_O_inverts`, the notation
  `O_inverts`, `IsConnected`, `IsConnMap`, `conn_map_isequiv`,
  `conn_map_pullback`, `conn_map_functor_sigma`, `O_inverts_conn_map`,
  `MapIn`, `mapinO_between_inO`, `mapinO_pullback'`, `mapinO_homotopic`,
  `mapinO_isequiv`, `inO_hfiber`, `inO_pullback`, `inO_equiv_inO`,
  `equiv_O_sigma_O`.
- `Modalities/Modality.v`: `Modality`, `O_ind`, `conn_map_to_O`
  (every unit of a modality is `O`-connected), `equiv_sigma_inO_O`
  (`{x:A & O (P x)} <~> O {x:A & P x}` for modal `A`), `inO_sigma`,
  `mapinO_compose`.
- `Limits/Pullback.v`: `Pullback`, `pullback_corec`, `IsPullback`
  (for `p : k ∘ f == g ∘ h`, that `pullback_corec p` is an
  equivalence), `equiv_ispullback`, `ispullback_symm`,
  `ispullback_isequiv_functor_hfiber`,
  `isequiv_functor_hfiber_ispullback`, `ispullback_pasting_left`,
  `ispullback_pasting_outer`, `hfiber_pullback_along`.
- `HFiber.v`: `functor_hfiber` (for `p : k ∘ f == g ∘ h` and `b`, a map
  `hfiber f b → hfiber g (k b)`, `(a; e) ↦ (h a; (p a)⁻¹ • ap k e)`),
  `functor_hfiber_compose`, `hfiber_functor_hfiber`.
- `Types/Sigma.v`: `isequiv_functor_sigma`, `equiv_functor_sigma_id`,
  `equiv_sigma_prod0`. `Truncations/Core.v`: `Tr`, `IsSurjection`.

From the kernel, all in the closed core (statements read):

- `Modalities/ReflectiveSubuniverse.v`: the notation `O_inverts`;
  `O_inverts_conn_map` (statement 23 (iii));
  `isequiv_precompose_O_inverts` and
  `O_inverts_from_isequiv_precompose`, both under `Funext` (the two
  directions of 23 (ii)); `O_functor_compose`, `O_functor_homotopy`,
  `isequiv_O_functor`, `isequiv_O_rec_O_inverts`, `O_indpaths`,
  `conn_map_pullback`, `inO_pullback`.
- `Basics/Equivalences.v`: `cancelR_isequiv`, `cancelL_isequiv`,
  `isequiv_homotopic`. The kernel has no named 3-for-2 lemma for
  `O_inverts` (none found by `grep`).
- `Limits/Pullback.v`: `equiv_pullback_corec` (maps into a pullback
  are commuting squares) and `equiv_ispullback_commsq` (under
  `Funext`, commuting squares are the pullback of the function
  types).
- Root `Factorization.v`, which `Modalities/Modality.v` requires:
  `Factorization`, `PathFactorization`, `FactorizationSystem` (two
  classes with their closure under equivalences and composition, a
  chosen factorization `factor`, and `path_factor` between any two),
  `contr_factor` (under `Univalence`), `cancelR_class1`,
  `cancelL_class2`, `lift_factsys`. `Modalities/Modality.v`:
  `image` and `O_factsys`, the stable system of connected and modal
  maps, a model for lemma 40.
- Not usable: `Modalities/Descent.v`, which despite the name concerns
  pairs of subuniverses and, for one modality, left exactness (this
  hint's Obstacles); `Modalities/Lex.v`, outside the closed core. The
  kernel has no étale maps and no reflective factorization system
  (`grep -ril etale` over its `theories` finds nothing).

In Quince: `theories/Hierarchy/PointedModality.v` already uses the
notation (`pequiv_O_inverts`), and `Combinatorics/FiniteSigma.v` and
`Hierarchy/ConditionallyConstant.v` already import the kernel's
`Factorization`. Nothing of sub-node (e) is present.

Missing: everything in the lemma list.

**Obstacles.**

- No classical step and no choice. Sub-nodes (a)–(c) need neither
  `Univalence` nor `Funext`, except lemmas 25 and 26, where `Funext`
  makes `IsEquiv` a proposition so that the truncated preimage can be
  used. Both sources assume function extensionality throughout
  (thesis, p. 17; article, p. 9; page text), and the article assumes
  univalent universes (p. 9); the thesis says its two proofs of
  triviality do not use univalence (p. 56). Sub-node (d) may take
  `Funext` freely.
- `O_functor` is functorial only up to the homotopy
  `O_functor_compose`, so the pasted square of `f` and `g` is not the
  naturality square of `g ∘ f`. Do not prove 14 (a) by
  `ispullback_pasting_left` directly; go through the fibre maps and
  `to_O_natural_compose` (Route steps 3 and 4). The same care applies
  wherever a source appeals to pullback pasting.
- Do not use `Modalities/Descent.v`. Its section assumes two
  reflective subuniverses with `O <<< O'`, which for one modality is
  left exactness; `OO_ispullback_connmap_mapino` and its neighbours
  cannot be applied to a general modality (the kernel's comment there
  says that for a single modality most of them are equivalent to left
  exactness). Myers warns that his `I` is not left exact (Warning
  4.3.9, p. 38; page text only).
- Orientation of the path in a disk. The thesis and the article define
  `D_a` with `ι_A(x) = ι_A(a)`, `x` the moving point, but the article's
  proofs of Proposition 3.4 and Lemma 3.11 write the path the other
  way, and Myers defines `D_x` with `x^I = y^I` (Definition 5.2.6,
  p. 44). Fix `hfiber ι_A (ι_A a)` and keep it.
- Names. `IsHomogeneous` is taken (`Combinatorics/Ramsey.v`), and so
  are `differential` (`Differential/Cotangent.v`) and the kernel's
  `IsPullback`; Quince's own `IsPullback` in `Categories/Equalizer.v`
  is a different notion and is not imported here. Check
  `scripts/duplicate_names.txt` (`pitfalls.md`, check_standards).
- Universes. A `Modality@{i}` acts on `Type@{i}`; keep `A`, `B`, the
  disks and the bundles in that one universe and let sections bind it
  (`pitfalls.md`, Universes: diagnosis and sections). I read only the
  pitfalls index; no entry mentions modalities.
- There is no model in Quince of a modality with nontrivial disks
  other than the truncations. The test cases 12 and 27 use `Tr (-1)`
  and `Tr (-2)`. Linking the row to the section's SDG rows, by taking
  `O` to be nullification at their infinitesimal types, is a separate
  far node: Quince's own `Nullification` is in `SyntheticHomotopy/`,
  which `Synthetic/` may not import; the kernel's
  `Modalities/Localization` is in the closed core
  (`docs/standards/kernel.md` lists it as a seed), and the kernel's
  `Modalities/Nullification` is not (`scripts/kernel_outside_core.txt`).
- Orientation again. Modal descent's disk is `Σ_{x:A} η(a) = η(x)`;
  this hint fixes `hfiber ι_A (ι_A a)`, the reverse. Statements 17 and
  15 do not depend on the choice; do not restate the disk.
- `Funext` in sub-node (e). The square of 24 (iii) is a square of
  function types, and `isequiv_precompose_O_inverts` needs `Funext`.
  Lemmas 33 and 34 do not.
- `FactorizationSystem` wants both classes to be propositions; both
  are `IsEquiv` statements, so this is again `Funext`. Leave lemma 40
  for last; sub-node (e) is complete without it.
- The paper's proofs of 26, 27 and 29 read squares off cubes. Each
  face used must commute by the stated homotopy, and `O_functor`
  composes only up to `O_functor_compose`; build each pasted square
  with its homotopy written out, as in sub-node (d).

**Split.**

1. Disks: lemmas 1–12. Thesis 4.2.1–4.2.8 (pp. 53–56); article 3.1–3.8,
   3.11 (pp. 15–20), Proposition 3.4 (p. 17), Lemma 3.6 (p. 18).
   About four files.
2. Homogeneous types and triviality: lemmas 13–17. Thesis Definition
   3.3.1 (p. 37), Theorem 4.2.9 (p. 57); article Definition 3.9
   (p. 20), Theorems 3.12, 3.13 (pp. 21–22). Two or three files.
3. Formally étale maps: lemmas 18–27. Thesis 4.4.1, 4.4.3, 4.4.6–4.4.9
   (pp. 68–74); article 3.14–3.17 (pp. 23–25); Myers Lemma 5.4.12
   (p. 50). About five files.
4. Pullback stability and factorization: lemmas 28–32. Article
   Proposition 2.11 (p. 15), Theorem 3.18, Corollary 3.19 (p. 26),
   Remark 3.20 (p. 27). About five files; the hardest sub-node.
5. The reflective factorization system: lemmas 33–39, then 40 if
   wanted. Modal descent Definition 2.6 (pp. 4–5), Proposition 5.1
   (p. 12), Corollary 5.2 (p. 13), Definition 6.1 and Proposition 6.3
   (p. 15), Proposition 6.5 and Theorem 6.6 (p. 16), Theorem 7.2
   (p. 17), Propositions 7.3 and 7.4 (p. 18). Needs sub-nodes 3
   and 4. About six files.
6. Far or later: modal descent proper and the characterization of
   reflective factorization systems (Modal descent, Theorems 5.4,
   6.4, 7.5, 7.6); `n`-étale maps and spheres (Theorem 3.10); the
   second triviality theorem (thesis, Theorem 4.2.10, p. 58); fibre
   bundles and `V`-manifolds (thesis 4.3, 4.5; article section 4);
   the crystalline modality over the SDG rows.

**Faults in the source.**

- Article, Remark 3.5, proof (p. 18). The formula for `df_a` ends in
  `η_f(x)`; it must end in `η_f(a)`. Checked by typing: for
  `ε : ι_A(x) = ι_A(a)`, `If(ε)` ends at `If(ι_A(a))`, where `η_f(a)`
  starts and `η_f(x)` does not; Remark 3.2 (p. 16) and the thesis's
  Remark 4.2.4 (p. 54) have the right form.
- Thesis, Remark 4.4.2 (p. 69). It says that for a left exact `I` the
  formally étale maps could equivalently be defined as the maps all of
  whose `d(f)(a)` are equivalences. That fails without surjectivity of
  `ι_A`. Counterexample, checked by hand: the modality constant at
  `1` (the kernel's `Tr (-2)`) is left exact; for `f : 0 → 1` there is
  no `a`, so the condition holds vacuously, but the gap map
  `0 → 1 ×_{I1} I0 ≃ 1` is not an equivalence. The article's Remark
  3.17 (p. 25) gives the correct condition, `ι_A` surjective, with no
  left exactness. The remark is not one of the thesis's (✓) results.
- Myers, Lemma 5.4.12 (p. 50). The statement gives `g : B → A`; the
  diagram and the conclusion need `g : B → C`. Checked on the rendered
  page against the proof's diagram.
- Not a fault but a gap to know: the article's proof of Theorem 3.13
  stops before the final family of equalities and refers to the Agda
  formalization (p. 23), and Remark 3.20 is a sketch.
- Modal descent, proof of Corollary 5.2 (p. 13). It says that `f` is
  assumed `○`-étale; the étale map of the statement is `p`. Checked
  on the rendered page against the statement's square. No other fault
  found in the parts read (sections 2, 3 to Proposition 3.7, 5, 6
  and 7); sections 4 and 8 were not checked.
- Modal descent's Proposition 3.7 supports the correction of the thesis's Remark 4.4.2: it needs
  `η_A` surjective and no left exactness, and its Remark 3.11 (p. 9)
  gives the same counterexample class (for the modality constant at
  `1` the étale maps are the equivalences).

**Checked against.** The thesis, pp. 37, 41–42, 53–58, 68–69, 71–74
(rendered pages), pp. 17, 59, 75, 78 (page text); the article, pp. 9, 27
(page text), pp. 11, 13, 15–27 (rendered pages); Myers, pp. 25–26, 44, 50
(rendered pages), pp. 36, 38 (page text); Modal descent, pp. 3–4, 9, 11, 14,
16, 19–20 (page text), pp. 5–8, 12–13, 15, 17–18 (rendered pages). The
kernel declarations named were found by `grep` in Coq-HoTT at `fd312335`.
The Quince declarations named were found by `git grep` at `1fdfd005`;
nothing was typechecked.

## Cartesian differential categories

Status: ready. The abstract part and the smooth instance are ready;
the instance takes `ExcludedMiddle` and `Funext`, as the smooth
calculus it rests on does. The reverse-derivative clause is ready too:
the class of CCGLMPP's Definition 13, the forward derivative it gives
(Theorem 16), the smooth instance by the transpose of the Jacobian,
and its match with section 16's `vexpr_backward`. The converse, that a
Cartesian differential category with a contextual linear dagger has a
reverse derivative (Theorems 41, 42), is a later target.
Nothing of the row is in Quince (`git grep -i` for `left additive`,
`differential categor`, `reverse derivative` over `theories` and
`docs` finds only the map and literature rows). Prerequisites: section
7's products are present (`Categories/Terminal`, `Categories/BinProduct`);
section 24's "Calculus on open subsets of `R`ⁿ" row is present in the
parts needed ((a), (b1)–(b3)).

**Statements.**

1. Left additive category. A category is left additive when each
   hom-set is a commutative monoid and `f(g + h) = (fg) + (fh)` and
   `f0 = 0`. A map `h` is additive when also `(f + g)h = (fh) + (gh)`
   and `0h = 0` (BCS, Definition 1.1.1, p. 626).
2. Additive maps. In any left additive category: (1) `0` maps are
   additive; (2) additive maps are closed under addition; (3) and
   under composition; (4) identity maps are additive; (5) if `m` is an
   additive monic and `fm` is additive then `f` is additive; (6) if
   `g` is a retraction which is additive and `gh` is additive then `h`
   is additive; (7) if `r` is a retraction with section `m` such that
   the idempotent `rm` is additive, then `r` is additive if and only
   if `m` is; (8) if `f` is an additive isomorphism then `f⁻¹` is
   additive (BCS, Proposition 1.1.2, p. 626).
3. Cartesian left additive category. A left additive category with
   products such that `π0`, `π1` and `Δ` are additive and `f × g` is
   additive whenever `f` and `g` are (BCS, Definition 1.2.1, p. 627).
   Equivalently, a left additive category with products in which all
   projections and all pairings of additive maps are additive (BCS,
   Proposition 1.2.2 (ii), p. 627).
4. In a Cartesian left additive category: (i)
   `⟨f, g⟩ + ⟨f', g'⟩ = ⟨f + f', g + g'⟩` and `0 = ⟨0, 0⟩`; (ii) `f` is
   additive if and only if `(π0 + π1)f = π0 f + π1 f : A × A → B` and
   `0f = 0 : 1 → B`; (iii) `g : A × X → B` is additive in its second
   argument if and only if
   `1 × (π0 + π1)g = (1 × π0)g + (1 × π1)g : A × X × X → B` and
   `(1 × 0)g = 0 : A × 1 → B` (BCS, Lemma 1.2.3, p. 629).
5. Cartesian differential operator. An operator sending `f : X → Y` to
   `D×[f] : X × X → Y` on a Cartesian left additive category, with
   (BCS, Definition 2.1.1, pp. 636–637):
   - [CD.1] `D×[f + g] = D×[f] + D×[g]` and `D×[0] = 0`;
   - [CD.2] `⟨h + k, v⟩D×[f] = ⟨h, v⟩D×[f] + ⟨k, v⟩D×[f]` and
     `⟨0, v⟩D×[f] = 0`;
   - [CD.3] `D×[1] = π0`, `D×[π0] = π0π0` and `D×[π1] = π0π1`;
   - [CD.4] `D×[⟨f, g⟩] = ⟨D×[f], D×[g]⟩`;
   - [CD.5] `D×[fg] = ⟨D×[f], π1 f⟩D×[g]`;
   - [CD.6] `⟨⟨g, 0⟩, ⟨h, k⟩⟩D×[D×[f]] = ⟨g, k⟩D×[f]`;
   - [CD.7] `⟨⟨0, h⟩, ⟨g, k⟩⟩D×[D×[f]] = ⟨⟨0, g⟩, ⟨h, k⟩⟩D×[D×[f]]`.

   A Cartesian differential category is a Cartesian left additive
   category with such an operator (BCS, Definition 2.1.4, p. 638).
   [CD.6] may equivalently be stated as
   `(⟨1, 0⟩ × 1)D×[D×[f]] = (1 × π1)D×[f]` (BCS, p. 637). BCS's Lemma
   2.1.2 (p. 637) gives a further equivalent of [CD.7]; it is not
   needed.
6. Linear maps. `f` is linear when `D×[f] = π0 f` (BCS, Definition
   2.2.1, p. 638). In any Cartesian differential category: (i) every
   linear map is additive; (ii) `0` is linear, and `f + g` is linear
   if `f` and `g` are; (iii) linear maps compose and include the
   identities; (iv) projections are linear and pairings of linear
   maps are linear; (v) `⟨1, 0⟩D×[f]` is linear; (vi) for linear `a`,
   `b`, if `af' = fb` then `(a × a)D×[f'] = D×[f]b`; (vii) if `g` is a
   linear retraction and `gh` is linear then `h` is linear; (viii) if
   `f` is a linear isomorphism then `f⁻¹` is linear (BCS, Lemma 2.2.2,
   p. 638, proof p. 639; (vi) is a pair of squares there, restated
   here as equations from its proof).
7. If `f` is additive then `D×[f]` is additive and
   `D×[f] = π0 D0[f]`, where `D0[f] = ⟨1, 0⟩D×[f]` (BCS, Proposition
   2.3.1, p. 640).
8. The smooth instance. Objects are natural numbers and maps `n → m`
   are smooth maps `R^n → R^m` (BCS, p. 624). The operator is given by
   the Jacobian matrix applied to the first argument:
   `D_s[(f_1, .., f_n)](x̃, ỹ) = [(∂_{x_i} f_j)(ỹ)] x̃`, the matrix
   indexed by `i = 1..m`, `j = 1..n` (BCS, p. 638, after Definition
   2.1.4). BCS's worked case: for `f(x, y, z) = xyz`,
   `D×(f) : ((u, v, w), (r, s, t)) ↦ stu + rtv + rsw` (BCS, p. 624).
   BCS state the instance without proof.
9. Reverse derivative categories (CCGLMPP). The paper writes
   composition in diagrammatic order, as BCS do.

   (a) Setting. A Cartesian left additive category is a left additive
   category with chosen products in which all projections are additive
   (Definition 1, p. 3; a footnote there says this varies BCS's
   definition and is equivalent to it). In such a category
   `ι0 := ⟨1, 0⟩ : A → A × B`, `ι1 := ⟨0, 1⟩ : B → A × B`,
   `⟨f|g⟩ := π0 f + π1 g : A × B → C` and `h ⊕ k := ⟨hι0|kι1⟩`; then
   `fι0 + gι1 = ⟨f, g⟩` and `h ⊕ k = h × k` (p. 4 and Lemma 3, p. 4,
   left to the reader there). `ex := ⟨π0 × π0, π1 × π1⟩ :
   (A × B) × (C × D) → (A × C) × (B × D)` (Lemma 7, p. 5).

   (b) The forward combinator in this paper's order. `D[f] : A × A → B`
   takes the point first and the vector second, the opposite of BCS
   (footnote 2, p. 4). Its axioms (Definition 4, p. 4):
   [CDC.1] `D[f + g] = D[f] + D[g]` and `D[0] = 0`;
   [CDC.2] `⟨a, b + c⟩D[f] = ⟨a, b⟩D[f] + ⟨a, c⟩D[f]` and
   `⟨a, 0⟩D[f] = 0`;
   [CDC.3] `D[1] = π1`, `D[π0] = π1π0` and `D[π1] = π1π1`;
   [CDC.4] `D[⟨f, g⟩] = ⟨D[f], D[g]⟩`;
   [CDC.5] `D[fg] = ⟨π0 f, D[f]⟩D[g]`;
   [CDC.6] `⟨⟨a, b⟩, ⟨0, c⟩⟩D[D[f]] = ⟨a, c⟩D[f]`;
   [CDC.7] `⟨⟨a, b⟩, ⟨c, d⟩⟩D[D[f]] = ⟨⟨a, c⟩, ⟨b, d⟩⟩D[D[f]]`.
   `f` is linear when `D[f] = π1 f` (Definition 9, p. 6), and this
   holds if and only if `ι1 D[f] = f` (Lemma 12, p. 6). [CDC.4] follows
   from the other axioms (Lemma 6, p. 5, cited there from a work not
   available; see Faults).
   Departure, this hint's translation, checked by hand: with
   `D×[f] := ⟨π1, π0⟩D[f]` the paper's [CDC.1]–[CDC.6] become BCS's
   [CD.1]–[CD.6] as stated above, and [CDC.7] becomes the full
   interchange, this hint's `cd_swap_middle`, of which BCS's [CD.7] is
   the case of a zero first entry.

   (c) Reverse differential combinator. A Cartesian left additive
   category has reverse derivatives when it has a combinator sending
   `f : A → B` to `R[f] : A × B → A` such that (Definition 13, p. 7):
   - [RD.1] `R[f + g] = R[f] + R[g]` and `R[0] = 0`;
   - [RD.2] `⟨a, b + c⟩R[f] = ⟨a, b⟩R[f] + ⟨a, c⟩R[f]` and
     `⟨a, 0⟩R[f] = 0`;
   - [RD.3] `R[1] = π1`; for `π0 : A × B → A`,
     `R[π0] = π1ι0 : (A × B) × A → A × B`; for `π1 : A × B → B`,
     `R[π1] = π1ι1 : (A × B) × B → A × B` (the last two are
     triangles in the source, read here as equations);
   - [RD.4] for `f : A → B` and `g : A → C`,
     `R[⟨f, g⟩] = (1 × π0)R[f] + (1 × π1)R[g] : A × (B × C) → A`; and
     for `!_A : A → 1`, `R[!_A] = 0`;
   - [RD.5] for `f : A → B` and `g : B → C`,
     `R[fg] = ⟨π0, ⟨π0 f, π1⟩⟩(1 × R[g])R[f] : A × C → A` (a square in
     the source, read here as an equation);
   - [RD.6] `⟨1 × π0, 0 × π1⟩(ι0 × 1)R[R[R[f]]]π1 = (1 × π1)R[f]`;
   - [RD.7] `(ι0 × 1)R[R[(ι0 × 1)R[R[f]]π1]]π1
     = ex(ι0 × 1)R[R[(ι0 × 1)R[R[f]]π1]]π1`.

   A Cartesian reverse differential category is a Cartesian left
   additive category with such a combinator. Reading aid, this hint's:
   both sides of [RD.6] are maps `A × (B × B) → A`, both sides of
   [RD.7] maps `(A × A) × (A × A) → B`.

   (d) First consequences (Lemma 15, p. 8; proofs pp. 8–9):
   (1) `R[fg] = ⟨π0, ⟨π0 f, π1⟩R[g]⟩R[f]`;
   (2) `R[ι0] = π1π0` and `R[ι1] = π1π1`;
   (3) `R[π0 f] = (π0 × 1)R[f]ι0` and `R[π1 f] = (π1 × 1)R[f]ι1`;
   (4) `R[fπ0] = (1 × ι0)R[f]` and `R[fπ1] = (1 × ι1)R[f]`;
   (5) `R[f × g] = ex(R[f] × R[g])`;
   (6) `R[ι0 f] = (ι0 × 1)R[f]π0` and `R[ι1 f] = (ι1 × 1)R[f]π1`;
   (7) `R[fι0] = (1 × π0)R[f]` and `R[fι1] = (1 × π1)R[f]`;
   (8) `R[⟨f|g⟩] = ⟨(π0 × 1)R[f], (π1 × 1)R[g]⟩`;
   (9) `R[f ⊕ g] = ex(R[f] × R[g])`.
   Departure: (8) is the fourth line of the source's proof, not its
   printed statement, which is ill-typed; see Faults.

   (e) Forward from reverse. If `X` is a Cartesian reverse
   differential category, then `X` is a Cartesian differential
   category with `D[f] := (⟨1, 0⟩ × 1)R[R[f]]π1`, the composite
   `A × A → (A × B) × A → A × B → B` (Theorem 16, p. 10; proof
   pp. 10–12). With this `D`, [RD.6] says
   `⟨1 × π0, 0 × π1⟩D[R[f]] = (1 × π1)R[f]` (p. 11) and [RD.7] says
   `exD[D[f]] = D[D[f]]` (p. 12).
   Departure: in BCS's order, which this hint's class uses, the same map
   is `D×[f] = ⟨⟨π1, 0⟩, π0⟩R[R[f]]π1`.

   (f) The dagger on linear maps. For `f : A → B` put
   `f† := ι1 R[f] : B → A` (p. 13). Then `πi† = ιi` and `ιi† = πi`
   (Lemma 21, p. 13), and these are equivalent: `f` is linear for the
   `D` of Theorem 16; `ι1(ι0 × 1)R[R[f]]π1 = f`; `f†† = f` (Lemma 22,
   p. 13). `R[f] : A × B → A` is linear in `B` (Lemma 23, p. 14). The
   linear maps form a †-category with finite †-biproducts
   (Proposition 24, p. 14).

   (g) The converse and the characterization. For `f : C × A → B` the
   contextual dagger is
   `f†[C] := (ι0 × 1)R[f]π1 : C × B → A` (Definition 34, p. 17). The
   linear fibration of a Cartesian reverse differential category (its
   maps `(I, A) → (J, B)` are pairs `f : I → J`, `g : I × A → B` with
   `g` linear in `A`; Example 27, p. 15) is a dagger fibration with
   this dagger (Theorem 37, p. 18; dagger fibrations are Definition
   33, p. 17, and use the dual fibration of Definition 28, p. 15). A
   Cartesian differential category has a contextual linear dagger when
   its linear fibration is a dagger fibration and each fibre has
   †-biproducts (Definition 39, p. 20). Such a category is a Cartesian
   reverse differential category with `R[f] := D[f]†[A] : A × B → A`
   (Theorem 41, p. 21; the source's display gives the codomain as
   `B`, see Faults). A Cartesian reverse differential category is
   precisely a Cartesian differential category with a contextual
   linear dagger, and the two constructions are inverse to each other
   (Theorem 42, p. 22; proof pp. 22–23, using Lemma 40, p. 20, and
   Lemma 23). Lemma 23, Proposition 24, Example 27, Definition 28 and
   Theorems 37 and 42 were read in the page text only; what is taken
   from them above is in words, not formulas.

   (h) Examples. Smooth maps: objects the natural numbers, maps
   `n → m` the smooth functions `R^n → R^m` (Example 2, p. 3), with
   `D[F](x⃗, v⃗) := J_F(x⃗) · v` (Example 5, p. 5) and
   `R[F](x⃗, y⃗) := (J_F(x⃗))ᵀ · y⃗ : R^n × R^m → R^n`; for
   `f : R^n → R`, `R[f](x⃗, y) = ⟨∂f/∂x_1(x⃗) y, …, ∂f/∂x_n(x⃗) y⟩`
   (Example 14, p. 8; the source prints `J_f(x)` in the first
   formula). The `D` that Theorem 16 builds from this `R` is the `D`
   of Example 5 (Example 17, p. 12). The paper states these without
   proof. Worked case: for `p(x1, x2) = x1² + 3x1x2 + 5x2`,
   `R[p] = ⟨(2x1 + 3x2)y, (3x1 + 5)y⟩` (Example 14, p. 8). Any
   †-category with finite †-biproducts is one with `R[f] := π1 f†`,
   for instance matrices over a commutative rig with the transpose
   (Example 19, p. 13).

**Route.**

1. Left additive categories are Quince's `IsPreadditive` with
   commutative monoids for abelian groups and with only the left
   distributive law and `f0 = 0`. Prove statement 2 by the equational
   steps of BCS's proof (p. 626).
2. Cartesian left additive: fix `P : BinProducts C` and a terminal
   object as section variables, as `Categories/CartesianMonoidal.v`
   does. Statement 4 (i) follows by composing with the projections
   and `bp_unique`.
3. The operator is an explicit family
   `D : forall a b, hom a b → hom (a × a) b`; [CD.1]–[CD.7] are the
   fields of a property class over it. The linear-map lemmas follow
   BCS's proofs on p. 639 line by line; (i) uses [CD.2] on
   `⟨f + g, f⟩D×[h]`, (v) uses the second form of [CD.6].
4. Smooth instance. Objects `nat`; a map `n → m` is a function
   `fvec n → fvec m` with `IsSmoothMapOn` on the full subset.
   Composition is `issmoothmapon_compose`. The product of `n` and `m`
   is `n + m` with `vec_left`, `vec_right` and `vec_append`; the
   terminal object is `0`. Sums and zero are pointwise.
5. `D[f]` at `w : fvec (n + n)` has `l`-th component
   `Σ_j J_f(vec_right w) l j * (vec_left w) j`, with `J_f` the
   choice-free `smooth_jacobian`. It is smooth because partials of
   smooth maps are smooth (`issmoothon_partial`) and smooth maps are
   closed under composition, products and finite sums.
6. One lemma carries [CD.6] and [CD.7]: the partials of `D[f]`. In a
   vector direction `j` the partial is `J_f(x) l j`; in a point
   direction `i` it is `Σ_j ∂_i∂_j f_l(x) v_j`. Then [CD.6] is linear
   algebra and [CD.7] is the symmetry of second partials
   (`partials_swap_on`). [CD.5] is `rpartial_compose_on`; [CD.1]–[CD.4]
   are the partials of sums, coordinates and components, each reduced
   to a known partial by uniqueness (`rpartial_unique_on`).
7. Reverse derivative, concretely (unchanged in substance): define
   `R[f](x, w)` as the transpose of `smooth_jacobian f x` applied to
   `w`, prove the duality with `D[f]` from `dot_transpose_apply`, and
   identify it with `vexpr_backward` on expressions whose evaluation
   is smooth. The argument order (point, covector) is CCGLMPP's.
8. Reverse derivative, abstractly. State the class with `R` an
   explicit family `hom a b → hom (a × b) a` and [RD.1]–[RD.7] as its
   fields; it mentions no forward derivative, so the two papers'
   argument orders do not meet in it. Prove Lemma 15, then Theorem 16
   in the order [CD.1], [CD.2], [CD.3], [CD.5], [CD.4], [CD.6],
   [CD.7]: [CD.4] follows from [CD.3] and [CD.5] by composing
   `D[⟨f, g⟩]` with the two projections (see Faults), so it needs the chain
   rule first; [CD.5] is the long calculation of pp. 10–11; [CD.6]
   and [CD.7] come from [RD.6] and [RD.7] read through `D` as in
   statement 9 (e). For the smooth instance, [RD.1]–[RD.5] are
   lemmas 24–27 and their analogues for identities, projections and
   pairings. Do not expand the triple and quadruple `R` of [RD.6] and
   [RD.7] by hand: prove first that the `B`-component of
   `R[R[f]]((x, w), v)` is `J_f(x) v` for every `w`, which makes the
   `D` built from `R` equal to sub-node 5's `smooth_deriv`; then
   [RD.6] is the fact that `R[f](x, ·)` is linear, and [RD.7] is the
   symmetry of second partials already proved for `smooth_deriv`.
   (Checked by hand in coordinates: the Jacobian of `R[f]` at
   `(x, w)` has entries `Σ_l ∂_j∂_i f_l(x) w_l` in the point
   directions and `∂_i f_l(x)` in the covector directions.)

**Lemmas in build order.** Names are proposals; none exists in Quince.

Sub-node (a), `Categories/LeftAdditive.v`:

1. `IsLeftAdditive C ladd lzero`: for all `a b`, `ladd a b` and
   `lzero a b` make `hom a b` a commutative monoid
   (`IsCommutativeMonoid`); `cat_comp f (g + h)
   = cat_comp f g + cat_comp f h`; `cat_comp f 0 = 0`.
2. `IsAdditiveMor h`, for `h : hom a b`: for all `c` and
   `f g : hom c a`, `cat_comp (f + g) h = cat_comp f h + cat_comp g h`,
   and `cat_comp 0 h = 0`.
3. `isadditivemor_zero`, `isadditivemor_plus`, `isadditivemor_compose`,
   `isadditivemor_id`, `isadditivemor_cancel_monic`,
   `isadditivemor_cancel_retraction`, `isadditivemor_retraction_section`,
   `isadditivemor_inverse`: statement 2, items (1)–(8).
4. `isleftadditive_preadditive`: an `IsPreadditive` category is left
   additive and all its maps are additive. (This hint's own check that
   the class is inhabited; not in BCS.)

Sub-node (b), `Categories/CartesianLeftAdditive.v`:

5. `IsCartesianLeftAdditive C P ladd lzero`: `IsLeftAdditive`, the
   projections of `P` are additive, and `⟨f, g⟩` is additive when `f`
   and `g` are. Departure: this is the form of Proposition 1.2.2 (ii),
   not of Definition 1.2.1; prove the diagonal and `f × g` additive as
   lemmas (`isadditivemor_diagonal`, `isadditivemor_bp_map`).
6. `bp_pair_ladd`: `⟨f, g⟩ + ⟨f', g'⟩ = ⟨f + f', g + g'⟩`;
   `bp_pair_lzero`: `0 = ⟨0, 0⟩`.
7. `isadditivemor_iff_proj`: statement 4 (ii).

Sub-node (c), `Categories/CartesianDifferential.v` and
`CartesianDifferentialLinear.v`:

8. `IsCartesianDifferential C P ladd lzero D`: [CD.1]–[CD.7] as in
   statement 5, with `D×[1] = π0` kept as part of [CD.3].
9. `cd_linear_first`: `(⟨1, 0⟩ × 1)D[D[f]] = (1 × π1)D[f]`, and its
   converse to [CD.6].
10. `IsLinearMor f`: `D f = cat_comp π0 f`.
11. `isadditivemor_linear`, `islinearmor_zero`, `islinearmor_plus`,
    `islinearmor_compose`, `islinearmor_id`, `islinearmor_pr1`,
    `islinearmor_pr2`, `islinearmor_pair`, `islinearmor_deriv_zero`
    (`⟨1, 0⟩D[f]` is linear), `cd_deriv_linear_square`,
    `islinearmor_cancel_retraction`, `islinearmor_inverse`: statement
    6, items (i)–(viii).
12. `isadditivemor_deriv`, `cd_deriv_additive`: statement 7.
13. `cd_swap_middle`: `⟨⟨a, b⟩, ⟨c, d⟩⟩D[D[f]] = ⟨⟨a, c⟩, ⟨b, d⟩⟩D[D[f]]`,
    and `cd_linear_zero`: `⟨⟨a, 0⟩, ⟨0, d⟩⟩D[D[f]] = ⟨a, d⟩D[f]` (CC
    preprint, Proposition 4.2, p. 32, the first in its corrected form;
    see the next row's Faults). The next row uses both.

Sub-node (d), the category, in `Differential/`, under `ExcludedMiddle`
and `Funext`:

14. `SmoothEuclid`: the precategory with objects `nat` and maps
    `n → m` the pairs of `f : fvec n → fvec m` and
    `IsSmoothMapOn full f`, where `full` is the subset that is
    everywhere `Unit`; equality of maps is equality of functions.
15. `smooth_euclid_binproducts`: `n + m` with `vec_left`, `vec_right`
    is a binary product; `smooth_euclid_terminal`: `0` is terminal.
16. `smooth_euclid_leftadditive`, `smooth_euclid_cartesian`: pointwise
    sum and zero make it Cartesian left additive; a map is additive
    exactly when its function preserves `+` and `0`.

Sub-node (e), the operator:

17. `smooth_deriv f`: the function of Route step 5, and its
    smoothness.
18. `smooth_jacobian_unique`: if `M l j` is a partial of `f_l` at `x`
    in direction `j` for all `l`, `j`, then `smooth_jacobian f x = M`.
19. `smooth_deriv_partial_vector`, `smooth_deriv_partial_point`: the
    two families of partials of `smooth_deriv f` (Route step 6).
20. `smooth_deriv_plus`, `smooth_deriv_zero`, `smooth_deriv_linear`,
    `smooth_deriv_id`, `smooth_deriv_pr`, `smooth_deriv_pair`,
    `smooth_deriv_compose`, `smooth_deriv_second_linear`,
    `smooth_deriv_second_swap`: [CD.1]–[CD.7].
21. `smooth_euclid_differential`: the instance of
    `IsCartesianDifferential`.
22. `Example`: for `f(x, y, z) = xyz`, `smooth_deriv f` at
    `((u, v, w), (r, s, t))` is `stu + rtv + rsw` (BCS, p. 624).
23. `islinearmor_smooth_iff`: a map of `SmoothEuclid` is linear in the
    sense of 10 if and only if its function is `R`-linear (optional).

Sub-node (f), the reverse derivative, concretely:

24. `smooth_reverse f : fvec (n + m) → fvec n`, sending `(x, w)` to
    `matrix_apply (matrix_transpose (smooth_jacobian f x)) w`, and its
    smoothness. The argument order (point, covector) is that of
    CCGLMPP's Example 14; BCS's `D` takes (vector, point).
25. `smooth_reverse_dot`: `dot (R[f](x, w)) v = dot w (D[f](v, x))`.
26. `smooth_reverse_compose`: `R[fg](x, w) = R[f](x, R[g](f x, w))`.
27. `smooth_reverse_plus`, `smooth_reverse_zero`: `R[f](x, ·)` is
    additive.
28. `vexpr_backward_smooth_reverse`: for `e : vexpr n m` with
    `vexpr_eval e` smooth on the full subset,
    `vexpr_backward e x a = R[vexpr_eval e](x, a)`.

How lemmas 24–28 instantiate the abstract operator. Lemma 24 is `R`
of the smooth instance. Lemma 26 is [RD.5] in the form of Lemma 15
(1). Lemma 27 is [RD.2]. Lemma 25, the duality
`dot (R[f](x, w)) v = dot w (D[f](v, x))`, is the smooth case of
`R[f] = D[f]†[A]` (Theorem 41): there the contextual dagger is the
transpose in the linear variable. Lemma 28 says that section 16's
backward pass is the reverse differential combinator of
`vexpr_eval e`; `vexpr_backward_subst` is then [RD.5] on expressions,
and `vexpr_backward_plus`, `vexpr_backward_zero` are [RD.2].

Sub-node (g), `Categories/ReverseDifferential*.v`, over this hint's
`IsCartesianLeftAdditive`; constructive:

29. `ladd_inj1`, `ladd_inj2`: `ι0 := ⟨1, 0⟩`, `ι1 := ⟨0, 1⟩`;
    `ladd_inj_pair`: `fι0 + gι1 = ⟨f, g⟩`; `bp_exchange`: `ex`, with
    `bp_exchange_pair`: `⟨⟨a, b⟩, ⟨c, d⟩⟩ex = ⟨⟨a, c⟩, ⟨b, d⟩⟩`.
30. `IsCartesianReverseDifferential C P ladd lzero R`: [RD.1]–[RD.7]
    of statement 9 (c).
31. `rd_compose`, `rd_inj`, `rd_pr_precomp`, `rd_pr_postcomp`,
    `rd_bp_map`, `rd_inj_precomp`, `rd_inj_postcomp`, `rd_copair`:
    statement 9 (d), items (1)–(8); item (9) is (5) by `h ⊕ k = h × k`.
32. `rd_forward R f`: the map `⟨⟨π1, 0⟩, π0⟩R[R[f]]π1 : A × A → B`
    (statement 9 (e), in BCS's order).
33. `iscartesiandifferential_rd`: `rd_forward R` satisfies this hint's
    `IsCartesianDifferential` (Theorem 16).
34. `rd_dagger f`: `ι1 R[f]`; `rd_dagger_pr`, `rd_dagger_inj` (Lemma
    21); `islinearmor_iff_rd_dagger`: `f` is linear for `rd_forward R`
    if and only if `rd_dagger (rd_dagger f) = f` (Lemma 22);
    `rd_linear_second`: `R[f]` is linear in its second argument
    (Lemma 23, first part).

Sub-node (h), the smooth instance, in `Differential/`, under
`ExcludedMiddle` and `Funext`:

35. `smooth_reverse_partial_point`, `smooth_reverse_partial_covector`:
    the partials of `smooth_reverse f` at `(x, w)`, as in Route
    step 8.
36. `smooth_reverse_reverse`: the second component of
    `smooth_reverse (smooth_reverse f)` at `((x, w), v)` is
    `J_f(x) v`; hence `rd_forward smooth_reverse f = smooth_deriv f`
    (Example 17).
37. `smooth_reverse_sum`, `smooth_reverse_id`, `smooth_reverse_pr`,
    `smooth_reverse_pair`, `smooth_reverse_terminal`: [RD.1], [RD.3],
    [RD.4].
38. `smooth_reverse_linear_second`, `smooth_reverse_swap`: [RD.6],
    [RD.7], from 35, 36 and sub-node 5.
39. `smooth_euclid_reverse_differential`: `SmoothEuclid` with
    `smooth_reverse` is an instance of lemma 30's class.
40. `Example`: for `p(x1, x2) = x1² + 3x1x2 + 5x2`,
    `smooth_reverse p` at `(x1, x2, y)` is
    `((2x1 + 3x2)y, (3x1 + 5)y)` (Example 14, p. 8).

**Already in Quince.**

- `theories/Categories/Category.v`: `PreCategory`, `IsPreCategory`,
  `hom`, `cat_comp` (diagrammatic). `BinProduct.v`: `IsBinProduct`,
  `BinProduct` with `bp_pr1`, `bp_pr2`; `bp_pair`, `bp_pair_pr1`,
  `bp_pair_pr2`, `bp_unique`, `bp_pair_precomp`. `Exponential.v`:
  `BinProducts`, `bp_map`, `bp_map_comp`. `Terminal.v`: `IsTerminal`.
  `CartesianMonoidal.v`: `to_terminal`, `terminal_unique`.
  `MonicEpi.v`: `IsMonic`. `Iso.v`: `IsIso`.
- `theories/Categories/Preadditive.v`: `IsPreadditive`, the shape to
  copy for `IsLeftAdditive` (operations as explicit arguments, the
  monoid law as a class field). `theories/Hierarchy/Monoid.v`:
  `IsCommutativeMonoid`.
- Smooth maps: `theories/Differential/CkOn.v` (`IsSmoothOn`,
  `IsSmoothMapOn`, `rpartial_coord`); `CkOnCompose.v` (`rpartial_mult`);
  `SmoothOn.v` (`smooth_family`, `smooth_family_agree`,
  `smooth_family_spec`, `issmoothon_const`, `issmoothon_coord`,
  `issmoothon_plus`, `issmoothon_mult`, `issmoothon_compose`,
  `issmoothmapon_compose`); `SmoothSum.v` (`issmoothon_sum_fin`,
  `issmoothon_partial`: a family of first partials of a smooth
  function is smooth); `StarContraction.v` (`smooth_jacobian`,
  `smooth_jacobian_spec`: its entries are partials, in the sense of
  `rpartial`); `FormPartials.v` (`rpartial_unique_on`);
  `ReflectCoord.v` (`rpartial_scale`).
- `theories/Analysis/PartialIncrement.v`: `rpartial`.
  `Analysis/OpenVec.v`: `IsOpenVec`, `isopenvec_full`.
  `Analysis/OpenSubsets.v`: `MapsInto`, `rpartial_compose_on` (the
  chain rule for partials on open sets).
  `theories/Tensor/IteratedPartialsOpen.v`: `IsIteratedPartialsOn`,
  `iterated_partials_on_unique`, `partials_swap_on` (symmetry of
  iterated partials, under `ExcludedMiddle` and `Funext`).
- Products of Euclidean spaces: `theories/Measure/VecAppend.v`
  (`vec_append`, `vec_left`, `vec_right`, `vec_append_split`);
  `theories/Combinatorics/FinArith.v` (`equiv_fin_add`).
  `theories/Algebra/FreeModule.v`: `fvec`.
- Transposes: `theories/Algebra/MatrixRing.v` (`matrix_apply`),
  `Algebra/MatrixTranspose.v` (`matrix_transpose`),
  `LinearAlgebra/DotProduct.v` (`dot_transpose_apply`:
  `⟨Aᵀ w, v⟩ = ⟨w, A v⟩`).
- Section 16's reverse mode: `theories/Tensor/VectorBackprop.v`
  (`vexpr`, `vexpr_eval`, `vexpr_backward`, `vexpr_tangent`);
  `Tensor/VectorJacobian.v` (`vexpr_jacobian`, `vexpr_backward_vjp`:
  the backward pass is the vector–Jacobian product;
  `vexpr_jacobian_partial`: the entries of `vexpr_jacobian` are
  partials in the sense of `Analysis/DirectionalDerivative.v`'s
  `partial`, which unfolds to the same limit as `rpartial` of a
  component; `vexpr_tangent_jvp`, `vexpr_backward_tangent`,
  `vexpr_backward_correct`); `Tensor/VectorCompose.v`
  (`vexpr_backward_plus`, `vexpr_backward_zero`, `vexpr_subst`,
  `vexpr_eval_subst`, `vexpr_backward_subst`: the reverse chain rule
  on expressions); `Tensor/JacobianArray.v` (`array_vjp`, `array_jvp`,
  `dot_array_vjp`).

- For the later target only: fibrations exist
  (`theories/Categories/CartesianMorphism.v` `IsCartesian`;
  `Categories/Fibration.v` `CartesianLift`, `Cleaving`,
  `IsFibration`), and wide subcategories
  (`Categories/SigmaCategory.v` `wide_subcategory`), which could carry
  the linear maps. Missing: dual fibrations, the simple and linear
  fibrations, dagger categories (`git grep -i dagger` over `theories`
  finds nothing) and †-biproducts. `Categories/DirectSum.v`'s
  `IsDirectSum` is stated over `IsPreadditive`, whose hom-sets have
  negation; the linear maps of a left additive category need not, so
  it does not apply as it stands.
- No precategory of matrices was found (`git grep -i` for a
  precategory of matrices over `theories`), so Example 19's instance
  is not at hand as a constructive test of lemma 30.

Missing: all classes of sub-nodes (a)–(c); a category of smooth maps;
the partials of a sum and of a component as named lemmas (none found
under the names `rpartial_plus`, `rpartial_sum`; derive them or find
them under other names before proving copies); the bridge from
`partial` to `rpartial`.

**Obstacles.**

- `ExcludedMiddle`. The smooth calculus on open sets is classical in
  Quince: `Differential/SmoothOn.v`'s closure lemmas and
  `smooth_family` (so `smooth_jacobian`) sit in a section with
  `ExcludedMiddle` and `Funext`, and so does `partials_swap_on`. The
  category itself needs them, since composition does. Every file of
  sub-nodes (d)–(f) therefore carries both as hypotheses. This does
  not break the section's rule that no file takes `ExcludedMiddle`:
  that rule is `theories/Synthetic/`'s, and these files are in
  `theories/Differential/`. Sub-nodes (a)–(c) are constructive.
- Layers. `Tensor/` may import neither `Categories/` nor
  `Differential/`, so the instance and the reverse-derivative
  statements go in `Differential/`, which may import both.
- [CD.3]. Keep `D[1] = π0` as BCS have it. The CC preprint's
  Definition 4.1 omits it; it is derivable there, but a field costs
  nothing (next row's Faults).
- Independence of the smoothness proof. `smooth_jacobian` takes the
  proof that `f` is smooth as an argument. Lemma 18 removes the
  dependence; prove it first and use it in every [CD] axiom.
- Section 16's primitives. `vx_map` applies a `Primitive`, which
  records one derivative only (`Tensor/Backprop.v`), so `vexpr_eval e`
  need not be smooth and is not in general a map of `SmoothEuclid`.
  Lemma 28 takes smoothness as a hypothesis; a session may add that
  `vx_map`-free expressions evaluate to smooth maps.
- Hom-sets. `IsPreCategory` needs the maps to form a set: functions
  into `fvec m` do under `Funext`, and `IsSmoothOn` is a truncation.
- Hierarchy. Operations and `D` are explicit arguments of property
  classes, as in `IsPreadditive`; do not bundle them into the carrier
  (`docs/standards/hierarchy.md`).
- Two argument orders. CCGLMPP's `D` takes (point, vector) and BCS's
  (vector, point); this hint's class follows BCS. Keep the reverse class
  free of `D` (lemma 30), and put the swap in `rd_forward` (lemma 32)
  once. When reading the proof of Theorem 16, every `⟨π0 f, D[f]⟩`
  there is `⟨D×[f], π1 f⟩` in BCS's order after the swap.
- [RD.6] and [RD.7] nest `R` three and four times. In the abstract
  proofs introduce `D` early and use the two readings of statement
  9 (e); in the instance use Route step 8.
- The paper's Cartesian left additive categories ask only that
  projections be additive. This hint's lemma 5 also asks that pairings of
  additive maps be additive; that clause is derivable (compose with
  the projections and use `bp_unique`; checked by hand), so a session
  may drop it from the class and prove it as a lemma.
- No classical step in sub-node (g). Sub-node (h) inherits
  `ExcludedMiddle` and `Funext` from the smooth calculus.
- Pitfalls sections to search when a step fails: Instance search:
  missing or wrong instances (it has an entry on `issmoothon_fsum`),
  Other tactics: cbn, rewrite, change and apply (it has an entry that
  mentions `bp_pair`). I read the index and these two hits only.

**Split.**

1. Left additive categories: lemmas 1–4. BCS 1.1.1, 1.1.2 (p. 626).
   Two files.
2. Cartesian left additive categories: lemmas 5–7. BCS 1.2.1, 1.2.2
   (p. 627), 1.2.3 (p. 629). Two files.
3. Cartesian differential categories and linear maps: lemmas 8–13.
   BCS 2.1.1 (pp. 636–637), 2.1.4, 2.2.1, 2.2.2 (pp. 638–639), 2.3.1
   (p. 640); CC preprint Proposition 4.2 (p. 32). Four files.
4. The category of smooth maps: lemmas 14–16. BCS p. 624. Three or
   four files.
5. The differential operator on it: lemmas 17–23. BCS p. 638. Six to
   eight files; split at lemma 19 if it grows.
6. Reverse derivative, concrete form: lemmas 24–28. CCGLMPP Example
   14 (p. 8) for the definition. Three files.
7. Reverse derivative categories: lemmas 29–34. CCGLMPP Definition 13
   (p. 7), Lemma 15 (p. 8), Theorem 16 (p. 10), Lemmas 21–23
   (pp. 13–14). Needs sub-nodes 2 and 3. About five files; split
   before lemma 33 if Theorem 16's chain rule grows.
8. The smooth instance of the reverse class: lemmas 35–40. CCGLMPP
   Examples 14 (p. 8) and 17 (p. 12). Needs sub-nodes 5, 6 and 7.
   About four files.
9. Later target: the dagger characterization. Proposition 24 (p. 14);
   Definitions 28 (p. 15), 33, 34 (p. 17), 39 (p. 20); Theorems 37
   (p. 18), 41 (p. 21), 42 (p. 22). Reason: it needs dual fibrations
   (spans up to vertical isomorphism, a quotient), the linear
   fibration over simple slices, dagger fibrations and †-biproducts
   over commutative-monoid hom-sets, none of which Quince has, and
   the row's clause on section 16 does not use it. Proposition 24
   alone (the dagger on the wide subcategory of linear maps) is the
   natural first piece.

**Faults in the source.** None found in BCS; the proofs of Lemma 2.2.2 (i) and (v) and the second
form of [CD.6] (pp. 637, 639) were checked by hand. In CCGLMPP, each checked on the
rendered page and by typing the maps:

- Lemma 15 (8), statement (p. 8). Printed as
  `R[⟨f|g⟩] = ⟨D[fι0]|R[gι1]⟩`. No `D` is defined at that point, and
  with `R` for `D` the right side is still ill-typed: by item (7),
  `R[fι0]` has codomain `A` and `R[gι1]` codomain `B`, and `⟨u|v⟩`
  needs one codomain. The proof (p. 9) reaches
  `⟨(π0 × 1)R[f], (π1 × 1)R[g]⟩` in its fourth line, which is
  well-typed and is what the smooth case gives; its fifth line then
  rewrites this wrongly. Use the fourth line.
- Theorem 41, display (p. 21). `R[f] := D[f]†[A]` is typed
  `A × B → B`; the codomain is `A`, as in the rule in the proof just
  below and in Definition 13.
- Slips in proofs that do not touch a statement: `D` printed for `R`
  in the proofs of Lemma 15 (2) (p. 8) and (7) (p. 9) and in the
  [CDC.3] part of Theorem 16's proof (p. 10); `+` for `×` at the end
  of the proof of Lemma 15 (5) and `f` for `R[f]` at the end of (6)
  (p. 9); the last line of the [CDC.2] part (p. 10) drops the outer
  maps of `D`; the last line of Lemma 40's proof (p. 21) drops a
  final `π1`.
- A gap, not a fault: the proof of Theorem 16 gets [CDC.4] from
  Lemma 6, whose proof is in Lemay, TAC 33 (2018), Lemma 2.8, not
  available. The redundancy is short, checked by hand:
  `D[⟨f, g⟩πi] = ⟨π0⟨f, g⟩, D[⟨f, g⟩]⟩D[πi] = D[⟨f, g⟩]πi` by [CDC.5]
  and [CDC.3], and `⟨f, g⟩π0 = f`, `⟨f, g⟩π1 = g`.

Support for the correction of the CC preprint in the tangent-categories
hint: CCGLMPP's [CDC.7]
(p. 4) is the interchange with two different sides, and its Lemma 7
(p. 5) cites the CC paper's Proposition 4.2 for it.

**Checked against.** BCS, pp. 624, 626–627, 629, 636–640 (rendered pages);
the CC preprint, p. 32 (rendered pages); CCGLMPP, pp. 3–10, 12–13, 17, 20–21
(rendered pages), pp. 14–15, 18, 22 (page text). The Quince declarations
named were found by `git grep` at `1fdfd005`; nothing was typechecked.

## Tangent categories

Status: the definition and "Cartesian differential categories give
tangent categories" are ready once the row above has its sub-node 3.
The smooth-manifolds instance is a far target: Quince has no category
of smooth manifolds, no tangent bundle as a manifold and no
restriction categories. Nothing of the row is in Quince (`git grep -i`
for `tangent categor`, `tangent structure`, `additive bundle`).

**Statements.** All from the CC preprint.

1. Additive bundle. For an object `A`, an additive bundle over `A` is
   a commutative monoid in the slice category over `A`: a map
   `p : X → A` such that the pullback of `n` copies of `p` exists for
   each `n ∈ N`, written `X_n`, with structure maps `π_i : X_n → X`,
   `i ∈ {0, .., n−1}`; and maps `+ : X_2 → X`, `0 : A → X` with
   `+p = π0 p = π1 p` and `0p = 1`, such that `+` is associative
   (`⟨⟨π0, π1⟩+, π2⟩+ = ⟨π0, ⟨π1, π2⟩+⟩+ : X_3 → X`), commutative
   (`⟨π1, π0⟩+ = +`) and unital (`⟨p0, 1⟩+ = 1`) (Definition 2.1,
   pp. 4–5).
2. Additive bundle morphism. For additive bundles `p : X → A` and
   `q : Y → B`, a pair `f : X → Y`, `g : A → B` with `fq = pg`,
   `⟨π0 f, π1 f⟩+ = +f` and `g0 = 0f` (Definition 2.2, p. 5).
3. Tangent structure. `T = (T, p, 0, +, ℓ, c)` on a category `X`
   (Definition 2.3, pp. 5–6):
   - tangent functor: a functor `T : X → X` with a natural
     transformation `p_M : TM → M` such that pullback powers of `p_M`
     exist for each `M`, and `T^n` preserves these pullback powers for
     each `n ∈ N`;
   - tangent bundle: natural transformations `+ : T_2 M → TM` (with
     `T_2 M` the pullback of `p_M` over itself) and `0_M : M → TM`
     making each `p : TM → M` an additive bundle;
   - vertical lift: a natural transformation `ℓ : T → T²` such that
     for each `M`, `(ℓ_M, 0_M) : (p : TM → M, +, 0) →
     (Tp : T²M → TM, T(+), T(0))` is an additive bundle morphism;
   - canonical flip: a natural transformation `c : T² → T²` such that
     for each `M`, `(c_M, 1) : (Tp : T²M → TM, T(+), T(0)) →
     (p_T : T²M → TM, +_T, 0_T)` is an additive bundle morphism;
   - coherence: `c² = 1`, `ℓc = ℓ`, `ℓ T(ℓ) = ℓ ℓ_T`,
     `T(c) c_T T(c) = c_T T(c) c_T`, and `ℓ_T T(c) c_T = c T(ℓ)` (the
     last three are diagrams in the source, read here as equations);
   - universality of the vertical lift:
     `v := ⟨π0 ℓ, π1 0_T⟩T(+) : T_2 M → T²M` is the equalizer of
     `T(p)` and `pp0 : T²M → TM`.
4. Universality, other forms. Given the earlier axioms, universality
   is equivalent to each of: (i) every `f : X → T²M` with
   `f T(p) = f pp0` has a unique `{f} : X → TM` with
   `f = ⟨{f}ℓ, f p_T 0_T⟩T(+)`; (ii) the square with `v : T_2 M → T²M`,
   `π0 p : T_2 M → M`, `T(p) : T²M → TM` and `0 : M → TM` is a
   pullback (Lemma 2.12, p. 12).
5. Cartesian tangent category. A tangent category with finite
   products which `T` preserves, such that the product functor with
   the natural isomorphism `α : T(X) × T(Y) → T(X × Y)` is a strong
   morphism of tangent structure (Definition 2.8, p. 10; morphisms of
   tangent structure are Definition 2.7, p. 9, read in the page text
   only).
6. Cartesian differential categories, as CC state them: [CD.1]–[CD.7]
   in the letters `a, b, c, d`, with [CD.6]
   `⟨⟨a, 0⟩, ⟨c, d⟩⟩D(D(f)) = ⟨a, d⟩D(f)` and [CD.7]
   `⟨⟨0, b⟩, ⟨c, d⟩⟩D(D(f)) = ⟨⟨0, c⟩, ⟨b, d⟩⟩D(D(f))` (Definition 4.1,
   p. 32), and the equivalent pair [CD.6′]
   `⟨⟨a, 0⟩, ⟨0, d⟩⟩D(D(f)) = ⟨a, d⟩D(f)` and [CD.7′]
   `⟨⟨a, b⟩, ⟨c, d⟩⟩D(D(f)) = ⟨⟨a, c⟩, ⟨b, d⟩⟩D(D(f))` (Proposition 4.2,
   p. 32). Departure: [CD.7′] is given here in its corrected form; the
   source prints both sides alike; see Faults.
7. Cartesian differential categories give tangent categories. Any
   Cartesian differential category has a Cartesian tangent structure
   with `TM := M × M`, `Tf := ⟨Df, π1 f⟩`, `p := π1`,
   `T_n(M) := M × M … × M` (`n + 1` times),
   `+⟨x1, x2, x3⟩ := ⟨x1 + x2, x3⟩`, `0(x1) := ⟨0, x1⟩`,
   `ℓ(⟨x1, x2⟩) := ⟨⟨x1, 0⟩, ⟨0, x2⟩⟩` and
   `c(⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩) := ⟨⟨x1, x3⟩, ⟨x2, x4⟩⟩`; in it
   `⟨x1, x2, x3⟩v = ⟨x1, 0, x2, x3⟩` (Proposition 4.7, p. 34; proof
   pp. 34–36).
8. Smooth manifolds. If `X` is a join differential restriction
   category, then the total maps of `(Mf(X), Mf(T))` form a category
   with tangent structure; applied to smooth maps between Cartesian
   spaces this gives the category of finite-dimensional smooth
   manifolds (Corollary 6.26 and the paragraph after it, p. 80).
   `Mf(X)` is Grandis's manifold completion, whose objects are atlases
   (Definitions 6.19, 6.20 and Theorem 6.21, p. 76; page text only);
   differential restriction categories are Definition 6.2 (p. 67; text
   dump only). An operational tangent vector at `x` is a linear map
   `α : C^∞(M) → R` with `α(fg) = α(f) · g(x) + α(g) · f(x)`
   (Definition 6.30, p. 81); the tangent functor of Corollary 6.26
   agrees with the kinematic one (Proposition 6.28, Corollary 6.29,
   p. 81).

**Route.** For statements 1–7 only; statement 8 is a far target.

1. Take pullback powers as limits of Quince's `wide_cospan`: the
   `n`-th power of `p : X → A` is a `Limit` of the diagram
   `wide_cospan (fun _ : Fin n => X) (fun _ => p)`. Its legs at
   `Some i` are the `π_i` and its leg at `None` is the map to `A`.
   For `n = 0` the limit is `A` itself. Preservation by a functor is
   Quince's `PreservesLimit` on that diagram.
2. Define additive bundles and their morphisms, then the tangent
   structure as a record over `Functor C C` and `NatTrans`, with the
   components of `ℓ` and `c` at `M` typed in `T(TM)`; write `ℓ_T`,
   `T(ℓ)`, `c_T`, `T(c)` with `fmor` and the component at `TM`
   rather than through whiskered transformations, to avoid transports
   along functor associativity.
3. For a Cartesian differential category prove `T` a functor from
   [CD.5] and [CD.3] (`T(1) = ⟨D(1), π1⟩ = ⟨π0, π1⟩ = 1`).
4. `T_n(M)` is the `(n + 1)`-fold power of `M`
   (`Categories/ObjectPower.v`'s `ipow`), with `π_i` the pair of the
   `i`-th and the last projections. `T` preserves products and these
   powers by [CD.3] and [CD.4].
5. Naturality: `p` is immediate; `+` and `0` by [CD.2]; `ℓ` by [CD.6]
   and [CD.2]; `c` by [CD.7′] (CC, pp. 34–35). Prove each equation
   after composing with an arbitrary tuple into the product, as CC do,
   so that only pairings are compared.
6. Additive bundle morphisms: compute `T(+)` and `T(0)` from [CD.1]
   and [CD.3], then check `ℓ` and `c` (CC, pp. 35–36). The source
   proves the case of `c` and addition and leaves the others; the
   coherences of `ℓ` and `c` are left to the reader there (p. 36).
   They are equations between tuples of projections and zeros.
7. Universality: `v` is `⟨x1, x2, x3⟩ ↦ ⟨⟨x1, 0⟩, ⟨x2, x3⟩⟩`;
   `T(p) = ⟨π0π1, π1π1⟩` and `pp0` send `⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩` to
   `⟨x2, x4⟩` and `⟨0, x4⟩`; a map equalizes them exactly when its
   second coordinate is `0`, and then it factors uniquely through `v`.

**Lemmas in build order.** Names are proposals; none exists in Quince. Quince already uses
`tangent_space`, `tangent_map`, `tangent_zero`, `tangent_plus` for
manifolds, so the categorical names start with `tan_` or carry
`Tangent` in PascalCase.

Sub-node (a), `Categories/AdditiveBundle.v`:

1. `pullback_power p n`: the diagram of Route step 1, and
   `ispullback_pullback_power_two`: the legs at the two members of a
   `Limit (pullback_power p 2)` satisfy Quince's `IsPullback p p`
   (the proof of `ispullback_limit`, which is for the cospan indexed
   by `Bool`, carries over).
2. `IsAdditiveBundle p` with its chosen powers `X_2`, `X_3`, `+`, `0`:
   statement 1.
3. `IsAdditiveBundleMor f g`: statement 2; identities and composites
   of additive bundle morphisms are such.

Sub-node (b), `Categories/TangentStructure.v`:

4. `TangentStructure C`: the record of statement 3.
5. `tan_lift_universal_iff_pullback`: statement 4 (ii) (optional in
   the first pass).
6. `tangentstructure_identity`: every precategory has the trivial
   tangent structure on the identity functor, all of whose structure
   maps are identities (CC preprint, p. 10; a first inhabitant).

Sub-node (c), `Categories/DifferentialTangent*.v`, over the row
above's `IsCartesianDifferential`:

7. `cd_tangent_functor`: `M ↦ M × M`, `f ↦ ⟨Df, π1 f⟩` is a functor.
8. `cd_tangent_proj`: `π1` is natural from it to the identity.
9. `cd_tangent_power`: `M^{n+1}` with the maps of Route step 4 is the
   `n`-th pullback power of `π1 : M × M → M`; `cd_tangent_power_pres`:
   `T` preserves it.
10. `cd_tangent_plus`, `cd_tangent_zero`: the maps of statement 7,
    natural, making `π1` an additive bundle.
11. `cd_tangent_lift`, `cd_tangent_flip`: `ℓ` and `c` of statement 7,
    natural.
12. `cd_tangent_lift_bundle_mor`, `cd_tangent_flip_bundle_mor`.
13. `cd_tangent_coherence`: the five coherences.
14. `cd_tangent_lift_universal`: `v` is the equalizer of `T(p)` and
    `pp0`.
15. `cd_tangentstructure`: the `TangentStructure` of a Cartesian
    differential category (statement 7, without its Cartesian part).
16. `smooth_euclid_tangentstructure`: the case of the row above's
    `SmoothEuclid`, under `ExcludedMiddle` and `Funext`; an `Example`
    that `Tf` at `(v, x)` is `(J_f(x) v, f x)`.

**Already in Quince.**

- `theories/Categories/Functor.v`: `Functor` (`fobj`, `fmor`,
  `fmor_id`, `fmor_comp`), `functor_identity`, `functor_compose`.
  `NaturalTransformation.v`: `NatTrans` (`nt_component`, `nt_natural`),
  `pre_whisker`, `post_whisker`.
- `theories/Categories/Equalizer.v`: `IsEqualizer` and `IsPullback`
  (both by `Contr` of the type of factorizations, propositions under
  `Funext`). `Categories/ObjectPower.v`: `ipow`, `ipr`, `ituple`, the
  finite powers of an object with tuples.
- Wide pullbacks, as limits: `theories/Categories/Diagram.v` has
  `Diagram`, `Cone` (`cone_mor`, `cone_comm`), `IsLimCone`, `Limit`
  (`lim_ob`, `lim_cone`, `lim_is`), `lim_arrow`, `lim_unique`;
  `Categories/LimitMonic.v` has `cospan_graph`, `wide_cospan` (for a
  family `m t : hom (a t) c` over any index type, the diagram with
  vertices `option T`), `cospan_diagram` and `ispullback_limit` (a
  limit of the two-member cospan is an `IsPullback`);
  `Categories/Continuity.v` has `map_cone` and `PreservesLimit`.
  `Categories/GlueProducts.v` has `PreservesBinProducts`, for the
  Cartesian part.
  `Categories/Monad.v`: `Monad` (for CC's Proposition 3.4, p. 19, that
  `T` is a monad; a later target, page text only).
- For the far instance, what exists: charts and atlases as unbundled
  classes (`Differential/Chart.v` `IsChart`, `Atlas.v`
  `IsSmoothAtlas`), smooth maps (`SmoothMap.v` `IsSmoothMap`,
  `issmoothmap_idmap`, `issmoothmap_compose`), the tangent space at a
  point as derivations (`Tangent.v` `IsDerivationAt`, `tangent_space`,
  which is CC's operational tangent vector of Definition 6.30), its
  functoriality (`TangentMap.v` `tangent_map`, `tangent_map_idmap`,
  `tangent_map_compose`), the chart basis (`TangentBasis.v`
  `chart_vector_isequiv`) and vector fields as derivations
  (`VectorField.v` `equiv_vector_field_section`).

Missing for statements 1–7: additive bundles, the record, and the row
above's sub-nodes 1–3. Missing for statement 8: a
precategory of smooth manifolds (manifolds are a type with classes
over explicit chart families, not a bundled object); the tangent
bundle `TM` as a manifold with its charts, which
`docs/hints/24-manifolds.md` (line 1633) records as not built; `Tf` as
a smooth map; the pullback powers `T_n M` and their preservation;
restriction categories, join restriction categories and the manifold
completion, none of which is in Quince.

**Obstacles.**

- Pullback powers for all `n`. The source asks for every `n` and for
  `T^n` to preserve them; the axioms use only `T_2`, `T_3` and their
  images under `T`. State the record as the source does. If a session
  restricts to `n ≤ 3`, it must say so in the file as a departure.
- Strictness. `T²`, `T³` are iterated `fobj`. I did not check
  whether Quince's `functor_compose` is associative by computation;
  if it is not, whiskered transformations between `T²` and `T³` need
  transports. Typing `ℓ_T`, `T(ℓ)`, `c_T`, `T(c)` as components and
  `fmor`s (Route step 2) avoids the question.
- Existence of limits as structure. Pullback powers are chosen data
  in the record (a `Limit` for each `M` and `n`), whose universal
  property is a proposition under `Funext`; do not truncate their
  existence, or `+ : T_2 M → TM` has no domain.
- No classical step in statements 1–7. The instance at `SmoothEuclid`
  inherits `ExcludedMiddle` and `Funext` from the row above.
- The manifold instance, if attempted without restriction categories:
  CC's route goes through partial maps. A direct route (charts on
  `TM` from `TangentBasis`, all under `ExcludedMiddle`, `Funext`, and
  for the basis `PropResizing` and `Univalence`) would be this
  library's own and has no hint here. CC take the kinematic bundle
  as the one to generalize and note that the operational one is not
  equivalent to it in general and does not preserve all products
  (p. 81); for Quince's finite-dimensional manifolds
  `chart_vector_isequiv` is what identifies the derivations with the
  chart-wise vectors.
- Pitfalls sections to search: Universes: diagnosis and sections (the
  record quantifies over a precategory and a functor); Other tactics:
  cbn, rewrite, change and apply. I read the index only.

**Split.**

1. Additive bundles: lemmas 1–3. Definitions 2.1, 2.2 (pp. 4–5). Two
   files.
2. Tangent structure: lemmas 4–6. Definition 2.3 (pp. 5–6), Lemma 2.12
   (p. 12). Two or three files.
3. Functor, projection and powers from a Cartesian differential
   category: lemmas 7–9. Proposition 4.7 (pp. 34–35). Three files.
4. Addition, lift, flip, coherence, universality: lemmas 10–16.
   Proposition 4.7 (pp. 34–36), Proposition 4.2 (p. 32). Six to eight
   files.
5. Later: Cartesian tangent categories (Definitions 2.7, 2.8,
   pp. 9–10) and the Cartesian part of Proposition 4.7; `T` is a monad
   (Proposition 3.4, p. 19); the Lie bracket of vector fields
   (Definition 3.14, p. 28; Theorem 3.17, p. 30). Page text only for
   these locators.
6. Far: smooth manifolds an instance (Corollary 6.26, p. 80), after a
   category of smooth manifolds and either the tangent bundle built
   directly or restriction categories and the manifold completion
   (Definitions 6.1, 6.2, p. 67; 6.19–6.21, p. 76).

**Faults in the source.** All in the CC preprint; the published version was not read and may
have corrected them.

- Proposition 4.2, [CD.7′] (p. 32). Both sides are printed as
  `⟨⟨a, b⟩, ⟨c, d⟩⟩D(D(f))`. The right side must be
  `⟨⟨a, c⟩, ⟨b, d⟩⟩D(D(f))`: that is the last line of the proof on the
  same page, and it is what the proof of Proposition 4.7 uses for the
  naturality of `c` (p. 35). Checked on the rendered page and by
  redoing the proof's steps from [CD.2], [CD.6], [CD.7]. The same
  proof repeats one line, writes `⟨a, d⟩D²f` where [CD.6] gives
  `⟨a, d⟩Df`, and drops a closing bracket in `⟨⟨a, 0⟩, ⟨b, d⟩D²f`.
- Definition 4.1, [CD.3] (p. 32) omits BCS's `D(1) = π0`, which the
  proof of Proposition 4.7 uses in `T(1) = ⟨D(1), π1⟩ = ⟨π0, π1⟩ = 1`
  (p. 34). It is derivable from the other axioms, by hand. On `X × 1`
  the identity is `⟨π0, π1⟩`, so [CD.4] and [CD.3] give
  `D(1_{X×1}) = ⟨π0π0, π0π1⟩ = π0`. The identity of `X × 1` is also
  `π0⟨1_X, !⟩`, so [CD.5], [CD.3] and [CD.4] give
  `π0 = ⟨π0π0, π1π0⟩⟨D(1_X), D(!)⟩`; composing with `π0 : X × 1 → X`
  gives `(π0 × π0)D(1_X) = (π0 × π0)π0`, and `π0 × π0` is an
  isomorphism because `π0 : X × 1 → X` is. Keeping BCS's form avoids
  the detour.
- Proof of Proposition 4.7 (p. 35). The labels are exchanged:
  preservation of pairings is by [CD.4], where the text says [CD.3],
  and preservation of projections is by [CD.3], where it says [CD.4].
  Checked against Definition 4.1's numbering on p. 32.
- Not a fault: the proof of Proposition 4.7 calls `v` an equalizer of
  `T(p)` and `T(p)p0` (p. 34) where Definition 2.3 has `pp0`; the two
  maps are equal by naturality of `p`.

**Checked against.** The CC preprint, pp. 4–6, 10, 12, 32, 34–36, 80–81
(rendered pages), pp. 9, 19, 28, 30, 67, 76 (page text). The Quince
declarations named were found by `git grep` at `1fdfd005`; nothing was
typechecked.
