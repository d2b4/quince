# Hints: 2. Numbers

Hints for the absent original nodes of section 2 of the [concept
map](../concept-map/02-numbers.md); [README.md](README.md) says what a hint
holds. The statements below typecheck, with their proofs `Admitted` unless a
proof is shown, against Quince `f34319d0`.

The rows follow the HoTT Book, first edition (printed page = PDF page − 12
in the runner library's copy), and Rocq's standard library 9.1.0,
`theories/Reals/Raxioms.v`, where "line N" is the first line of the
declaration.

## Reals (b)

Ready: the row needs `Reals/Axioms` and `Numbers/OfInt`, both present.

**Statements.**

- F1. Rocq Stdlib 9.1.0, `Reals/Raxioms.v`, line 364, `archimed`: for
  every real `r`, `IZR (up r) > r` and `IZR (up r) - r <= 1`. Here
  `up : R -> Z` and `IZR : Z -> R` are defined in Stdlib's
  `Rdefinitions.v`, which was not read (from memory: `up r` is the
  integer part plus one, and `IZR` the cast). So `up r` is the unique
  integer in `(r, r + 1]`.
- F2 (uniqueness, not in the source, worked out here): two integers in
  `(x, x + 1]` are equal. It makes the integer a function rather than a
  mere witness.

Departure: Quince states F1 over any Archimedean ordered field `A`
(`IsArchimedeanField A`, Hierarchy/OrderedRing), with `Int` the
kernel's integers and `of_int` (Numbers/OfInt) for `IZR`; `R` (the
cuts, through `Numbers/CutsField`'s `isarchimedeanfield_cut`, under
`ExcludedMiddle`) is an instance. `up` is named `int_up`.

**Route.**

1. Integers are discrete: `k < l` gives `k + 1 ≤ l` (from `int_pos (l - k)`
   by cases on `posS`).
2. Uniqueness (F2): if `k < l` both satisfy the specification, then
   `of_int l ≥ of_int k + 1 > x + 1`, against `of_int l - x ≤ 1`; by
   `int_trichotomy`, `k = l`. With the order relations propositions,
   `{k : Int & is_int_up x k}` is a proposition.
3. Mere existence: `archimedean_field_archimedean (- x)` gives merely
   `n` with `- x < of_nat n`, so `y := x + of_nat n > 0`. The order is
   decidable by `ordered_field_trichotomy`, so `minimal_n`
   (Combinatorics/BoundedSearch) gives the least `k` with `y < of_nat k`;
   `k ≥ 1`, and minimality gives `of_nat (k - 1) ≤ y`, so
   `of_nat k - y ≤ 1`. Then `k - n` (in `Int`) satisfies F1, by
   `of_int_sub` and `of_int_of_nat`. This is `Analysis/NatRound`'s
   `floor_nat` search, shifted.
4. `int_up x` is the first component of `Trunc_rec idmap` applied to
   step 3, through step 2.
5. Corollaries: `int_up (of_int k) = k + 1` by uniqueness, and the floor
   `int_up x - 1` with `of_int (int_up x - 1) ≤ x`.

Tested by hand: `x = 2` gives `3`; `x = −1/2` gives `0`; `x = −1` gives
`0` (`0 − (−1) = 1 ≤ 1`).

**Lemmas in build order.**

L1. Integers are discrete.
```coq
Lemma int_lt_add_one_le (k l : Int) : k < l -> k + 1 ≤ l.
```
L2–L4. The specification, its uniqueness, and that its witnesses form a
proposition.
```coq
Section IntUp.
  Context {A : Type} `{IsArchimedeanField A}.
  Definition is_int_up (x : A) (k : Int) : Type := (x < of_int k) * (of_int k - x ≤ 1).
  Lemma is_int_up_unique (x : A) (k l : Int) : is_int_up x k -> is_int_up x l -> k = l.
  Lemma ishprop_int_up (x : A) : IsHProp {k : Int & is_int_up x k}.
```
L5–L8. Mere existence, the function, and F1.
```coq
  Lemma int_up_exists (x : A) : merely {k : Int & is_int_up x k}.
  Definition int_up (x : A) : Int
    := (@Trunc_rec (-1) _ _ (ishprop_int_up x) idmap (int_up_exists x)).1.
  Lemma int_up_gt (x : A) : x < of_int (int_up x).
  Lemma int_up_le (x : A) : of_int (int_up x) - x ≤ 1.
  Theorem archimed (x : A) : (x < of_int (int_up x)) * (of_int (int_up x) - x ≤ 1).
```
L9–L10. Corollaries.
```coq
  Lemma int_up_of_int (k : Int) : int_up (of_int k) = k + 1.
  Lemma int_up_floor (x : A) : of_int (int_up x - 1) ≤ x.
End IntUp.
```
`Check (archimed (A := R))` gives
`forall x : R, (x < of_int (int_up x)) * (of_int (int_up x) - x ≤ 1)`.
For `int_up` to compute at an instance whose Archimedean witness
computes, L4 and L5 end in `Defined`; at `R` nothing computes, since the
witness is an axiom.

**Already in Quince.**

- `Hierarchy/OrderedRing`: `IsArchimedeanField`
  (`archimedean_field_archimedean : forall x, merely {n : nat & x < of_nat n}`),
  `IsOrderedField` with `ordered_field_trichotomy`, `ishprop_trichotomy`.
- `Numbers/OfInt`: `of_int`, `of_int_sub`, `of_int_of_nat`, `of_int_lt`,
  `of_int_lt_reflect`; `Numbers/IntOrder`: `int_trichotomy`,
  `int_nonneg_to_nat`; `Numbers/Int`: `int_pos`, `int_pos_to_nat`.
- `Combinatorics/BoundedSearch`: `minimal_n`, `minimal_n_is_minimal`.
- `Analysis/NatRound`: `floor_nat`, `floor_nat_lt`, `floor_nat_least`
  (the search over `nat`, for `R` only); `Measure/RealGrid`: `int_floor`
  (the mere pair of naturals the row replaces); `Reals/Axioms`:
  `archimedes`, whose docstring names Stdlib's `archimed` as its
  counterpart.
- What the row needs that Quince lacks: L1–L10.

**Obstacles.**

- Layers. `Analysis/` may import from `Numbers/` only `Linarith`
  (`scripts/check_standards.py`, `layer_findings`), and `Reals/` may not
  import `Numbers/` at all, so `Numbers/OfInt` is out of reach of every
  file about `R`. That is why the statement is generic and lives in
  `Numbers/`: `int_up` at `R` is then usable in `Numbers/` and in the
  layers that may import both (`Complexity`, `AnalyticCombinatorics`),
  but not in `Analysis/` or `Measure/`. A real-analysis consumer needs
  an owner decision: either a second exemption beside `Linarith`, or a
  cast `Int -> R` in `Reals/`, which would duplicate `of_int`. This hint
  does not choose; the row as written is met by the generic form.
- No classical step: the order of an ordered field is decidable
  (trichotomy is a field of `IsOrderedField`), and the mere witness is
  turned into data through uniqueness, not through choice.
- Pitfalls: Notations, "Scopes and numerals" (a numeral at `Int` under
  `hierarchy_scope`).

**Split.** One session: (b1) `Numbers/IntPart` (proposed), L1–L10.

**Faults in the source.** None found. The statement at line 364 was read; the definitions of `up` and `IZR` (Stdlib `Rdefinitions.v`) were not, so their reading above is from memory.

---

**Section 4 (`docs/hints/04-combinatorics.md`).**

**Checked against.** Rocq's standard library 9.1.0, p. 364 (page text). The
Quince declarations named were found by `git grep` at `5b0ed38c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Reals, constructive (c2)

Short hint: the Book's proof is complete. This row continues
Reals, constructive (c), `Numbers/CutsConstructiveReals`, whose
`cut_lim` it uses through the interface of (a),
`Numbers/ConstructiveReals`.

**Statements.**

- F1. HoTT Book, first edition, Corollary 11.2.13, p. 382: if
  `x : ℕ → ℝd` satisfies the Cauchy condition (11.2.9), then there is
  `y : ℝd` with `∏(ε:ℚ₊) ∑(n:ℕ) ∏(m≥n) |xₘ − y| < ε`. The condition
  (11.2.9), p. 381, is `∏(ε:ℚ₊) ∑(n:ℕ) ∏(m,k≥n) |xₘ − xₖ| < ε`; the
  Book states it for `x : ℕ → ℚ` and the corollary applies it to reals.
  The approximation `x̄(ε) :≡ x_{M(ε/2)}`, with `M` the modulus, is the
  one on p. 381, where the Book records `|x_{M(δ/2)} − x_{M(ε/2)}| < δ + ε`.

Departures, on purpose: `|u − v| < ε` is stated as `within ε u v`,
which at an Archimedean field is `close ε.1 u v`, `u < v + ε` and
`v < u + ε` (Numbers/ConstructiveReals has no absolute value); the
result is proved for every `IsConstructiveReals F` and then instantiated
at `Cut`; the limit is given as a Σ-type, since the proof constructs it.

**Route.** The Book's proof, p. 382, with its three numbers.

1. R1. `M e := (M e).1`; the Book's Theorem 2.15.7 is a projection here.
2. R2. `x̄(ε) := x (M(ε/2))` is an `Approximation F` (L2): take
   `m := max (M(δ/2)) (M(ε/2))`; the condition at `m` gives `δ/2` and
   `ε/2` closeness, `within_triangular` gives `δ/2 + ε/2`, and
   `within_le` raises it to `δ + ε`.
3. R3. `y := (cr_limit x̄).1`. For `ε`, let `n := M(ε/4)`, written
   `cauchy_modulus M (qpos_half (qpos_half e))` so that `x n` is
   `x̄(ε/2)` by definition. For `m ≥ n`:
   closeness `ε/4` from the condition, `ε/4 + ε/2` from the limit at
   `θ = ε/4`, sum `ε` by `within_triangular` and `path_qpos`.

**Lemmas in build order.** In `Section CauchySeq` with
`` Context `{Funext} {F : Type} `{IsConstructiveReals F}. ``

L1. The Cauchy condition (11.2.9) for a sequence in `F`, its modulus
kept as data.

```coq
Definition IsCauchySeq (x : nat -> F) : Type
  := forall e : Qpos, {n : nat & forall m k : nat, leq n m -> leq n k -> within e (x m) (x k)}.

Definition cauchy_modulus {x : nat -> F} (M : IsCauchySeq x) (e : Qpos) : nat := (M e).1.
```

L2. `|x_{M(δ/2)} − x_{M(ε/2)}| < δ + ε`, so `ε ↦ x_{M(ε/2)}` is a
Cauchy approximation.

```coq
Lemma cauchy_seq_approx_within (x : nat -> F) (M : IsCauchySeq x) (d e : Qpos)
  : within (qpos_plus d e) (x (cauchy_modulus M (qpos_half d))) (x (cauchy_modulus M (qpos_half e))).

Definition cauchy_seq_approx (x : nat -> F) (M : IsCauchySeq x) : Approximation F
  := {| approximate := fun e => x (cauchy_modulus M (qpos_half e)) ;
        approx_within := cauchy_seq_approx_within x M |}.
```

L3. F1 in the interface.

```coq
Theorem cauchy_seq_limit (x : nat -> F) (M : IsCauchySeq x)
  : {y : F & forall e : Qpos, {n : nat & forall m : nat, leq n m -> within e (x m) y}}.
```

L4. A test, proved: a constant sequence is Cauchy with modulus 0.

```coq
Example iscauchyseq_const (c : F) : IsCauchySeq (fun _ => c)
  := fun e => (0%nat; fun m k _ _ => premetric_refl e c).
```

L5. F1 at the Dedekind cuts, after `End CauchySeq`.

```coq
Definition cauchy_seq_limit_cut `{Univalence} (x : nat -> Cut) (M : IsCauchySeq x)
  : {y : Cut & forall e : Qpos, {n : nat & forall m : nat, leq n m -> within e (x m) y}}
  := cauchy_seq_limit x M.
```

**Already in Quince.** `Numbers/ConstructiveReals`: the class
`IsConstructiveReals` with `cr_limit`, the closeness instance
`closeness_cof` (`close e.1`) and `ispremetric_cr`. `Numbers/Premetric`:
`Approximation`, `IsApproxLimit` (`within (e + d) (x d) l`), the class
field `within_triangular`, `within_plus`, `within_le`, `premetric_refl`.
`Numbers/QPos`: `qpos_half`, `qpos_plus`, `path_qpos`.
`Numbers/CutsConstructiveReals`: `isconstructivereals_cut`. Quince
lacks only sequences: `Analysis/CauchyComplete`'s `R_complete` is the
analogous statement for the axiomatic reals, not for the interface.

**Obstacles.** None classical; no `Univalence` except at `Cut`. The
numerals `0%nat` and `leq` follow
[pitfalls/notations.md](../process/pitfalls/notations.md), "Scopes and
numerals".

**Split.** None: one file, `Numbers/CauchySeq.v`, L1 to L5.

**Faults in the source.** None found on pp. 381–382.

**Checked against.** The HoTT Book, first edition, pp. 381–382 (rendered
pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Reals, constructive (c3)

This row continues Reals, constructed (a) and (c) and Reals,
constructive (c): `Numbers/Cuts`, `CutsOrder`, `CutsRationals`,
`CutsConstructiveReals`. It is not `Numbers/CutsComplete`, whose least
upper bound is a different statement under `ExcludedMiddle`, as that
file's header says.

**Statements.**

- F1. HoTT Book, first edition, Corollary 11.2.16, p. 383: the
  Dedekind reals are Dedekind complete: for every real-valued Dedekind
  cut `(L, U)` there is a unique `x : ℝd` with `L(y) = (y < x)` and
  `U(y) = (x < y)` for all `y : ℝd`.
- F2. The cut conditions are Definition 11.2.1, p. 378 (inhabited,
  rounded, disjoint, located), read with `ℝd` and its `<` in place of
  `ℚ`; the Book defines no separate notion of a real-valued cut, only
  Dedekind cuts on an archimedean ordered field `F`, p. 382.

Departures, on purpose: equality of propositions is stated as `<->`
(under `Univalence` the two agree by `path_iff_hprop`); uniqueness is
`Contr` of the Σ-type.

**Route.** The Book's proof goes through Theorem 11.2.14 and Lemma
11.2.15 (row (c4)) and needs the Dedekind completion of `ℝd` to be an
archimedean ordered field, which the Book states (p. 382) but does not
prove. This route is direct and needs neither.

1. R1. Restrict to rationals: `x` has lower cut `q ↦ L(Q_cut q)` and
   upper cut `q ↦ U(Q_cut q)` (L1, L2). Inhabited: a member `y` of `L`
   has a rational `q` below it (`cut_lower_inhabited` and
   `lower_iff_Q_cut_lt`), and `L` is a lower set, so `L(Q_cut q)`.
   Rounded: from `L(Q_cut q)`, roundedness of `L` gives `z` above
   `Q_cut q` in `L`, and `iscofarchimedean_cut` a rational `r` between,
   with `q < r` by `Q_cut_lt_inv`. Located: `q < r` gives
   `Q_cut q < Q_cut r` (`Q_cut_lt`).
2. R2. `L y <-> y < x` (L3): from `L y`, roundedness gives `z > y` in
   `L` and a rational `q` between, so `lower x q` and `y < x`; from
   `y < x`, a rational `q` with `upper y q` and `lower x q`, so
   `L(Q_cut q)` and `y < Q_cut q`, hence `L y`. `U` is symmetric (L4).
3. R3. Uniqueness: two such `x`, `x'` have the same lower cuts through
   `lower_iff_Q_cut_lt`, so `cut_le_antisym` makes them equal (L5).

**Lemmas in build order.** L1 and L2 sit in `Section DedekindComplete`
with `Context (L U : Cut -> HProp) (h : IsRealCut L U).`

L0. A real-valued Dedekind cut: Definition 11.2.1 over `Cut`.

```coq
Record IsRealCut (L U : Cut -> HProp) : Type := {
  realcut_lower_inhabited : merely {y : Cut & L y} ;
  realcut_upper_inhabited : merely {z : Cut & U z} ;
  realcut_lower_rounded : forall y : Cut, L y <-> merely {z : Cut & prod (cut_lt y z) (L z)} ;
  realcut_upper_rounded : forall z : Cut, U z <-> merely {y : Cut & prod (cut_lt y z) (U y)} ;
  realcut_disjoint : forall y : Cut, L y -> U y -> Empty ;
  realcut_located : forall y z : Cut, cut_lt y z -> merely (L y + U z) }.
```

L1. The rational points of `(L, U)` satisfy Definition 11.2.1.

```coq
Lemma realcut_Q_lower_inhabited : merely {q : Q & L (Q_cut q)}.
Lemma realcut_Q_upper_inhabited : merely {r : Q & U (Q_cut r)}.
Lemma realcut_Q_lower_rounded (q : Q)
  : L (Q_cut q) <-> merely {r : Q & prod (q < r) (L (Q_cut r))}.
Lemma realcut_Q_upper_rounded (r : Q)
  : U (Q_cut r) <-> merely {q : Q & prod (q < r) (U (Q_cut q))}.
Lemma realcut_Q_disjoint (q : Q) : L (Q_cut q) -> U (Q_cut q) -> Empty.
Lemma realcut_Q_located (q r : Q) : q < r -> merely (L (Q_cut q) + U (Q_cut r)).
```

L2. The real of the cut. Building it, rather than admitting it, checks
that `L`'s propositions fit in the universe of `Cut`'s predicates: the
Book's single `Ω`. A test, proved by `idpath`, follows.

```coq
Definition realcut_cut : Cut
  := Build_Cut (fun q => L (Q_cut q)) (fun q => U (Q_cut q))
       realcut_Q_lower_inhabited realcut_Q_upper_inhabited
       realcut_Q_lower_rounded realcut_Q_upper_rounded
       realcut_Q_disjoint realcut_Q_located.

Example realcut_cut_lower (q : Q) : lower realcut_cut q = L (Q_cut q) := idpath.
```

L3, L4. `L(y) ⇔ y < x` and `U(y) ⇔ x < y`.

```coq
Theorem realcut_cut_lt_iff (y : Cut) : L y <-> cut_lt y realcut_cut.
Theorem realcut_lt_cut_iff (y : Cut) : U y <-> cut_lt realcut_cut y.
```

L5. F1.

```coq
Theorem dedekind_complete_cut `{Univalence} (L U : Cut -> HProp) (h : IsRealCut L U)
  : Contr {x : Cut & forall y : Cut, prod (L y <-> cut_lt y x) (U y <-> cut_lt x y)}.
```

L6. Every real gives a real-valued cut; a sanity statement that the
notion is not empty.

```coq
Lemma isrealcut_cut (x : Cut)
  : IsRealCut (fun y => Build_HProp (cut_lt y x)) (fun y => Build_HProp (cut_lt x y)).
```

**Already in Quince.** `Numbers/Cuts`: `Cut`, `path_cut`, `Q_cut`,
`lower_down`, `upper_up`. `Numbers/CutsOrder`: `cut_lt`, `cut_lt_trans`,
`cut_le_antisym` (under `Univalence`), `Q_cut_lt`, `Q_cut_lt_inv`.
`Numbers/CutsRationals`: `lower_iff_Q_cut_lt`, `upper_iff_lt_Q_cut`
(the Book's Lemma 11.2.2). `Numbers/CutsConstructiveReals`:
`iscofarchimedean_cut` (Theorem 11.2.6). Quince lacks the notion of a
real-valued cut and the statement.

**Obstacles.** Constructive throughout: no `ExcludedMiddle`,
`Univalence` only for uniqueness. The universe point is the one
CutsComplete's header describes: a predicate on cuts lives a universe
above cuts' own predicates. Here `L` and `U` are given, not built by
quantifying over cuts, so `L (Q_cut q)` lands in `Cut`'s predicate
universe when `L`'s `HProp` is that universe, and L2 typechecks. A
caller whose `L` quantifies over cuts (CutsComplete's `lub_lower`)
cannot supply one without resizing or `ExcludedMiddle`; see
[pitfalls/universes-diagnosis.md](../process/pitfalls/universes-diagnosis.md),
"Where a statement is written fixes its levels".

**Split.** None: one file, `Numbers/CutsDedekindComplete.v`, L0 to L6.

**Faults in the source.** A gap, not an error: the Book's proof of
Corollary 11.2.16 (p. 383) applies Theorem 11.2.14 to the Dedekind
completion of `ℝd`, which needs that completion to be an archimedean
ordered field; the Book asserts this on p. 382 without proof. The route
above does not use it. Checked on the rendered pp. 382–383.

**Checked against.** The HoTT Book, first edition, pp. 378–379 (page text),
p. 383 (rendered pages). The Quince declarations named were found by `git
grep` at `5b0ed38c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Reals, constructive (c4)

This row continues Reals, constructive (a) to (c):
`Numbers/OfQConstructive` (`cof_of_Q`), `ConstructiveReals`
(`IsCofArchimedean`), and the cut operations of `Numbers/CutsAdd`,
`CutsMult`, `CutsBox`, `CutsBoxDecide`.

**Statements.**

- F1. HoTT Book, first edition, Theorem 11.2.14, p. 382: every
  archimedean ordered field which is admissible for `Ω` is a subfield
  of `ℝd`. Admissible for `Ω` (defined on p. 382, just before the
  theorem): the strict order of `F` is a map `< : F → F → Ω`. The
  archimedean property is defined on p. 381, after Definition 11.2.7
  (p. 380).
- F2. The proof's map, p. 382: `e(x) :≡ (Lₓ, Uₓ)` with
  `Lₓ(q) :≡ (q < x)` and `Uₓ(q) :≡ (x < q)`; `e(q) = q`;
  `x < y ⇔ e(x) < e(y)`; `e(x + y) = e(x) + e(y)`. The Book leaves
  multiplication as an exercise ("We leave preservation of
  multiplication by e as an exercise.", p. 382).
- F3. Lemma 11.2.15, p. 383: if `F` is admissible for `Ω` then so is
  its Dedekind completion. The completion `F̄`, the Dedekind cuts on
  `F`, is introduced on p. 382, where the Book says without proof that
  it is again an archimedean ordered field with `F` as a subfield.

Departures, on purpose: "archimedean ordered field" is
`IsConstructiveOrderedField F` with `IsCofArchimedean F` (row (a),
whose clauses (a2) and (a3) match Definition 11.2.7); "subfield" is
stated as separate lemmas (order iff, injective, `+`, `*`, rationals)
because `Algebra/RingHom`'s `IsRingHom` is above the `Numbers/` layer.
Admissibility for `Ω` has no separate statement in Quince: it is the
universe constraint that `F`'s `Lt` lands in the universe of `Cut`'s
predicates, which `Build_Cut` imposes when L3 is defined. The
statements typecheck for a section variable `F`, and at `F = Cut`
(L12).

**Route.**

1. R1. The cut of `x` (L1 to L3): inhabited from `IsCofArchimedean`
   applied to `x − 1 < x` and `x < x + 1`; rounded from the
   archimedean property and transitivity; disjoint from
   `pseudo_order_antisym` (L1's `cof_cut_disjoint` is proved); located
   from cotransitivity of `<` in `F` at `cof_of_Q q < cof_of_Q r`.
2. R2. Order (L4): `x < y` gives, by `IsCofArchimedean`, `q` with
   `x < q < y`, that is `upper (e x) q` and `lower (e y) q`; the
   converse is transitivity. Injective (L5): `e x = e y` rules out
   `x < y` and `y < x` by L4 and `cut_lt_irrefl`, so `nlt_antisym`.
3. R3. Rationals and sums (L9, L10): compare lower cuts only, then
   `cut_le_antisym`. `e(q)`: `r < q` in `F` iff in `ℚ`
   (`cof_of_Q_lt`, `cof_of_Q_lt_reflect`). `e(x + y)`: the Book's
   argument, p. 382, against `CutsAdd`'s `sumset`.
4. R4. Products, the Book's exercise (L6 to L8, L11). The lower cut of
   `cut_mult` is `mult_lower`: a box `a < x < b`, `c < y < d` with `q`
   below the four corner products (`corners_gt`). Two facts in `F`:
   - L6, a box gives a bound. The ring identity
     `(b − a)(d − c)·xy = (b − x)(d − y)·ac + (b − x)(y − c)·ad
     + (x − a)(d − y)·bc + (x − a)(y − c)·bd`
     holds in any commutative ring (both sides factor as
     `((b − x)a + (x − a)b)((d − y)c + (y − c)d)`), and its weights are
     positive and sum to `(b − a)(d − c)`. Subtracting `q` times the
     weights, `(b − a)(d − c)(xy − q)` is a sum of positive weights
     times the positive rationals `corner − q`, so `0 < xy − q`. No
     sign of `x` or `y` is decided. L7 is the same with `corners_lt`.
   - L8, a narrow box exists. From `q < xy`, `IsCofArchimedean` gives a
     rational `r` with `q < r < xy`; put `δ := r − q`. A coarse
     rational box bounds `|a|, |b|, |c|, |d|`; inside it choose a box of
     width so small that `CutsBoxDecide`'s `box_close` puts all four
     corners within `δ/2` of one another. L7 at `max4 + δ/2` gives
     `r < max4 + δ/2`, so `min4 > max4 − δ/2 > q`.
   Then `lower (e(xy)) q ⇔ lower (e x · e y) q` by L6 and L8, and
   `cut_le_antisym` gives L11.
5. R5. F3 is not on this route: Theorem 11.2.14 does not use Lemma
   11.2.15, which serves only Corollary 11.2.16 (row (c3), proved
   directly there). See Split (c4c).

**Lemmas in build order.** In `Section Embedding` with
``Context {F : Type} `{IsConstructiveOrderedField F}.``; L9 to L11
after `` Context `{Univalence}. ``. The archimedean hypothesis is an
argument of each lemma, not a `Context`
([pitfalls/universes-diagnosis.md](../process/pitfalls/universes-diagnosis.md),
"Where a statement is written fixes its levels", names
`IsCofArchimedean F`).

L1. `Lₓ, Uₓ` satisfy Definition 11.2.1 (p. 378).

```coq
Lemma cof_cut_lower_inhabited (arch : IsCofArchimedean F) (x : F)
  : merely {q : Q & cof_of_Q q < x}.
Lemma cof_cut_upper_inhabited (arch : IsCofArchimedean F) (x : F)
  : merely {r : Q & x < cof_of_Q r}.
Lemma cof_cut_lower_rounded (arch : IsCofArchimedean F) (x : F) (q : Q)
  : cof_of_Q q < x <-> merely {r : Q & prod (q < r) (cof_of_Q r < x)}.
Lemma cof_cut_upper_rounded (arch : IsCofArchimedean F) (x : F) (r : Q)
  : x < cof_of_Q r <-> merely {q : Q & prod (q < r) (x < cof_of_Q q)}.
Lemma cof_cut_disjoint (x : F) (q : Q) : cof_of_Q q < x -> x < cof_of_Q q -> Empty.
Proof. intros l u. exact (pseudo_order_antisym _ _ (l, u)). Qed.
Lemma cof_cut_located (x : F) (q r : Q) (p : q < r)
  : merely ((cof_of_Q q < x) + (x < cof_of_Q r)).
```

L3 (with L2, its test). The map `e`, defined, not admitted.

```coq
Definition cof_cut (arch : IsCofArchimedean F) (x : F) : Cut
  := Build_Cut (fun q => Build_HProp (cof_of_Q q < x)) (fun r => Build_HProp (x < cof_of_Q r))
       (cof_cut_lower_inhabited arch x) (cof_cut_upper_inhabited arch x)
       (cof_cut_lower_rounded arch x) (cof_cut_upper_rounded arch x)
       (cof_cut_disjoint x) (cof_cut_located x).

Example cof_cut_lower (arch : IsCofArchimedean F) (x : F) (q : Q)
  : lower (cof_cut arch x) q = Build_HProp (cof_of_Q q < x) := idpath.
```

L4, L5. `x < y ⇔ e(x) < e(y)`; `e` injective.

```coq
Lemma cof_cut_lt_iff (arch : IsCofArchimedean F) (x y : F)
  : x < y <-> cut_lt (cof_cut arch x) (cof_cut arch y).
Lemma cof_cut_injective (arch : IsCofArchimedean F) (x y : F)
  : cof_cut arch x = cof_cut arch y -> x = y.
```

L6, L7. In a box `a < x < b`, `c < y < d`: `q` below the four corners
gives `q < xy`; `r` above them gives `xy < r`.

```coq
Lemma cof_below_point (q a b c d : Q) (x y : F) (g : corners_gt q a b c d)
  (ha : cof_of_Q a < x) (hb : x < cof_of_Q b) (hc : cof_of_Q c < y) (hd : y < cof_of_Q d)
  : cof_of_Q q < x * y.
Lemma cof_above_point (r a b c d : Q) (x y : F) (g : corners_lt r a b c d)
  (ha : cof_of_Q a < x) (hb : x < cof_of_Q b) (hc : cof_of_Q c < y) (hd : y < cof_of_Q d)
  : x * y < cof_of_Q r.
```

A test of L6's identity, proved by `idpath` at `a = c = −1`,
`b = d = 1`, `x = 1/2`, `y = −1/2` (both sides are `−1`; checked by
hand too):

```coq
Example box_identity_Q
  : let a := - 1 in let b := 1 in let c := - 1 in let d := 1 in
    let x := frac 1 2 tt in let y := - frac 1 2 tt in
    Q_eqb ((b - a) * (d - c) * (x * y))
      ((b - x) * (d - y) * (a * c) + (b - x) * (y - c) * (a * d)
       + (x - a) * (d - y) * (b * c) + (x - a) * (y - c) * (b * d)) = true
  := idpath.
```

L8. `q < xy` gives a box with `q` below its four corners.

```coq
Lemma cof_mult_box (arch : IsCofArchimedean F) (q : Q) (x y : F) (p : cof_of_Q q < x * y)
  : merely {a : Q & {b : Q & {c : Q & {d : Q &
      prod (prod (prod (cof_of_Q a < x) (x < cof_of_Q b)) (prod (cof_of_Q c < y) (y < cof_of_Q d)))
           (corners_gt q a b c d)}}}}.
```

L9 to L11. `e(q) = q`, `e(x + y) = e(x) + e(y)`, `e(xy) = e(x)e(y)`.

```coq
Lemma cof_cut_of_Q (arch : IsCofArchimedean F) (q : Q) : cof_cut arch (cof_of_Q q) = Q_cut q.
Lemma cof_cut_plus (arch : IsCofArchimedean F) (x y : F)
  : cof_cut arch (x + y) = cut_plus (cof_cut arch x) (cof_cut arch y).
Lemma cof_cut_mult (arch : IsCofArchimedean F) (x y : F)
  : cof_cut arch (x * y) = cut_mult (cof_cut arch x) (cof_cut arch y).
```

L12. At `F = Cut` the map is the identity (`cof_of_Q_cut` and
`lower_iff_Q_cut_lt`); this also shows that `Cut` is admissible.

```coq
Lemma cof_cut_cut `{Univalence} (x : Cut) : cof_cut iscofarchimedean_cut x = x.
```

**Already in Quince.** `Numbers/OfQConstructive`: `cof_of_Q`,
`cof_of_Q_lt`, `cof_of_Q_lt_reflect`, `cof_of_Q_plus`, `cof_of_Q_mult`.
`Numbers/ConstructiveReals`: `IsCofArchimedean`.
`Hierarchy/PseudoOrder`: the class field `pseudo_order_antisym`,
`nlt_antisym`. `Numbers/CutsBox`: `Box`, `corners_gt`, `corners_lt`
(`min4`, `max4` there too). `Numbers/CutsBoxDecide`: `box_close`, the
width bound L8 needs. `Numbers/CutsSep`: `below_point`, the same fact as
L6 for rationals, proved by cases on signs, which L6 cannot use for
`x`, `y : F`. `Numbers/CutsAdd`: `sumset`, `cut_plus`.
`Numbers/CutsMult`: `mult_lower`, `cut_mult`. `Numbers/CutsOrder`:
`cut_lt`, `cut_le_antisym`. `Numbers/CutsConstructiveReals`:
`cof_of_Q_cut`, `iscofarchimedean_cut`. Quince lacks the map and all of
F1 to F3.

**Obstacles.** Constructive: no `ExcludedMiddle`; `Univalence` for
equalities of cuts. Multiplication is where a classical proof would
split on the signs of `x` and `y`; L6's identity avoids that. Import
`Hierarchy/PseudoOrderedRing`, or `IsHProp (x < y)` at `F` is not found
and `Build_HProp` in L3 fails with an unresolved `trunctype_istrunc`
([pitfalls/instances-missing.md](../process/pitfalls/instances-missing.md),
first entries). Admissibility is a universe constraint (Departures
above): a field whose order lives above `Cut`'s predicate universe,
such as cuts over a larger universe, is refused at L3, which is the
Book's hypothesis doing its work.

**Split.** Sub-nodes Reals, constructive (c4a), (c4b) and (c4c).

- (c4a) the map, its order, injectivity, rationals and sums: L1 to L5,
  L9, L10, L12; F1 less multiplication; F2 except `·`. Locators:
  Theorem 11.2.14 and its proof, p. 382; Definition 11.2.1, p. 378.
  One file, `Numbers/CutsEmbedding.v`.
- (c4b) products: L6 to L8, L11 and the test; the Book's exercise on
  p. 382. One file, `Numbers/CutsEmbeddingMult.v`, after (c4a).
- (c4c) Lemma 11.2.15, p. 383, a far target. It needs the Dedekind
  completion of an arbitrary archimedean ordered field `F` as an
  ordered field, which Quince lacks and the Book only asserts (p. 382).
  Its statement alone, that `F̄`'s strict order
  `((L, U) < (L', U')) :≡ ∃(q : ℚ). U(q) ∧ L'(q)` lands in `Ω`, is a
  universe fact about a type Quince does not define. Row (c3) no longer
  needs it.

**Faults in the source.** None in the mathematics. The row's text says
F1 holds "through" Lemma 11.2.15; in the Book, Lemma 11.2.15 is used
only in the proof of Corollary 11.2.16 (p. 383), not of Theorem
11.2.14. Checked on the rendered pp. 382–383.

**Checked against.** The HoTT Book, first edition, p. 380 (page text), pp.
381–383 (rendered pages). The Quince declarations named were found by `git
grep` at `5b0ed38c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Reals, constructive (d3)

This row continues Reals, constructive (d) and (d2),
`Numbers/ApproxIVT`, the model for stating a result over any
Archimedean `IsConstructiveOrderedField`. It does not use
`Topology/CompactMetric`'s `lebesgue_number`, which is for the
axiomatic reals.

**Statements.**

- F1. HoTT Book, first edition, Exercise 11.12, p. 424: if
  `(q₁, r₁), …, (qₙ, rₙ)` pointwise cover `(a, b)`, there is `ε : ℚ₊`
  such that whenever `a < x < y < b` and `|x − y| < ε`, there merely
  exists `i` with `qᵢ < x < rᵢ` and `qᵢ < y < rᵢ`; such an `ε` is a
  Lebesgue number.
- F2. Pointwise cover, (11.5.10), p. 406: `∀(x : [a, b]). ∃(i : I). qᵢ < x < rᵢ`,
  stated there for a closed interval; the exercise and its one use, the
  proof of Theorem 11.5.16(ii) on p. 409, apply it to an open interval.
  A finite family is one indexed by `{m : ℕ | m < n}`, presented as a
  list, p. 406.

Departures, on purpose: the family is a `list (Q * Q)`, so "merely
exists `i`" is `merely (list_exists _ l)`; `a`, `b` are rationals, as in
p. 409's use, where they are endpoints of basic intervals (the exercise
does not say); `|x − y| < ε` is `close ε.1 x y`; the Lebesgue number is
a Σ-type, computed, and it is `lebesgue_eps l a b / 4`, smaller than
the best one.

**Route.** The exercise has no proof in the Book; this route is
constructive and decides only rational comparisons.

1. R1. Rational data (L1, L2). `cover_margin l e` is the largest `m`
   such that `(e − m, e + m)` lies in one interval of `l`, or `0`.
   `lebesgue_eps l a b` is the least margin over the endpoints of `l`
   strictly inside `(a, b)`, or `1` if there are none. Both are folds
   that compute. `Q_min` did not reduce under `vm_compute` in a test (it
   stops at the opaque `ordered_field_trichotomy`), and `Q_max` is
   defined the same way (`dec_min`, `dec_max`), so the folds use `Q_ltb`.
2. R2. `0 < lebesgue_eps` (L7): each interior endpoint `e` is covered
   (apply the cover at `cof_of_Q e`, reflect with
   `cof_of_Q_lt_reflect`), so its margin is positive (L3); the goal is
   a proposition, so the truncation is no obstacle.
3. R3. Let `ε := lebesgue_eps l a b` and take `x < y` in `(a, b)` with
   `y < x + ε/4`. `IsCofArchimedean` gives a rational `p` with
   `|x − p| < ε/4`. Decide, by `decidable_list_exists` over the
   endpoints, whether some interior endpoint `e` has `|e − p| < ε/2`.
4. R4. If so: L4 gives an interval `i` with `qᵢ ≤ e − ε` and
   `e + ε ≤ rᵢ` (L5 makes the margin at least `ε`). Then `x` and `y`
   lie in `(e − 3ε/4, e + ε)`, inside `(qᵢ, rᵢ)`.
5. R5. If not: no endpoint of `l` lies in `(lo, hi)` with
   `lo := max(a, p − ε/2)` and `hi := min(b, p + ε/2)`, while
   `lo < x < y < hi`. The cover gives merely `i` with `qᵢ < x < rᵢ`;
   L6 makes `(qᵢ, rᵢ)` contain `(lo, hi)`, so it contains `y` too.

**Lemmas in build order.** L1 to L6 are about rationals only; L7 to
L9 sit in a section with ``Context {F : Type} `{IsConstructiveOrderedField F}.``
(open `list_scope` for `::`, and import `Numbers/Int` for the numerals
in `frac 1 2 tt`).

L1. The margin of `e` and the endpoints of `l`.

```coq
Definition cover_margin (l : list (Q * Q)) (e : Q) : Q
  := fold_right
       (fun i m => let s := if Q_ltb (e - fst i) (snd i - e) then e - fst i else snd i - e in
                   if Q_ltb m s then s else m)
       0 l.

Definition cover_endpoints (l : list (Q * Q)) : list Q
  := fold_right (fun i m => fst i :: snd i :: m) nil l.
```

L2. The least margin of an interior endpoint, or `1`.

```coq
Definition lebesgue_eps (l : list (Q * Q)) (a b : Q) : Q
  := fold_right
       (fun e m => if Q_ltb a e
                   then (if Q_ltb e b
                         then (let c := cover_margin l e in if Q_ltb c m then c else m)
                         else m)
                   else m)
       1 (cover_endpoints l).
```

Tests, proved by `idpath`: `(−1, 1/2)` and `(1/4, 2)` cover `(0, 1)`;
the interior endpoints `1/4` and `1/2` both have margin `1/4` (by hand:
`1/4` sits in `(−1, 1/2)` with room `min(5/4, 1/4)`, `1/2` in
`(1/4, 2)` with room `min(1/4, 3/2)`), so `lebesgue_eps` is `1/4`, not
`1/3`; with no interior endpoint it is `1`.

```coq
Example lebesgue_eps_example
  : Q_eqb (lebesgue_eps ((- 1, frac 1 2 tt) :: (frac 1 4 tt, frac 2 1 tt) :: nil) 0 1)
      (frac 1 4 tt) = true
  := idpath.

Example lebesgue_eps_example_not_third
  : Q_eqb (lebesgue_eps ((- 1, frac 1 2 tt) :: (frac 1 4 tt, frac 2 1 tt) :: nil) 0 1)
      (frac 1 3 tt) = false
  := idpath.

Example lebesgue_eps_example_none
  : Q_eqb (lebesgue_eps ((- 1, frac 2 1 tt) :: nil) 0 1) 1 = true
  := idpath.

Example cover_margin_example
  : Q_eqb (cover_margin ((- 1, frac 1 2 tt) :: (frac 1 4 tt, frac 2 1 tt) :: nil) (frac 1 2 tt))
      (frac 1 4 tt) = true
  := idpath.
```

L3, L4. A covered point has positive margin; a positive margin comes
from an interval that contains `(e − m, e + m)`.

```coq
Lemma cover_margin_pos (l : list (Q * Q)) (e : Q)
  (h : list_exists (fun i => prod (fst i < e) (e < snd i)) l) : 0 < cover_margin l e.
Lemma cover_margin_witness (l : list (Q * Q)) (e : Q) (p : 0 < cover_margin l e)
  : list_exists (fun i => prod (fst i + cover_margin l e ≤ e) (e + cover_margin l e ≤ snd i)) l.
```

L5. `lebesgue_eps` is at most the margin of each interior endpoint.

```coq
Lemma lebesgue_eps_le_margin (l : list (Q * Q)) (a b e : Q)
  (he : InList e (cover_endpoints l)) (ha : a < e) (hb : e < b)
  : lebesgue_eps l a b ≤ cover_margin l e.
```

L6. An interval of `l` that meets a gap between endpoints contains the
gap.

```coq
Lemma interval_spans_gap (l : list (Q * Q)) (i : Q * Q) (lo hi : Q) (hi_l : InList i l)
  (gap : forall e, InList e (cover_endpoints l) -> lo < e -> e < hi -> Empty)
  (h1 : fst i < hi) (h2 : lo < snd i)
  : prod (fst i ≤ lo) (hi ≤ snd i).
```

L7. The cover, in `F`, and positivity of `lebesgue_eps`.

```coq
Definition InRatInterval (i : Q * Q) (x : F) : Type
  := prod (cof_of_Q (fst i) < x) (x < cof_of_Q (snd i)).

Definition PointwiseCovers (l : list (Q * Q)) (a b : Q) : Type
  := forall x : F, cof_of_Q a < x -> x < cof_of_Q b
     -> merely (list_exists (fun i => InRatInterval i x) l).

Lemma lebesgue_eps_pos (l : list (Q * Q)) (a b : Q) (h : PointwiseCovers l a b)
  : 0 < lebesgue_eps l a b.
```

L8. F1.

```coq
Theorem pointwise_cover_lebesgue (arch : IsCofArchimedean F) (l : list (Q * Q)) (a b : Q)
  (h : PointwiseCovers l a b)
  : {e : Qpos & forall x y : F, cof_of_Q a < x -> x < y -> y < cof_of_Q b -> close e.1 x y
      -> merely (list_exists (fun i => prod (InRatInterval i x) (InRatInterval i y)) l)}.
```

L9. F1 at the Dedekind cuts.

```coq
Definition pointwise_cover_lebesgue_cut `{Univalence} (l : list (Q * Q)) (a b : Q)
  (h : PointwiseCovers (F := Cut) l a b)
  : {e : Qpos & forall x y : Cut, cof_of_Q a < x -> x < y -> y < cof_of_Q b -> close e.1 x y
      -> merely (list_exists (fun i => prod (InRatInterval i x) (InRatInterval i y)) l)}
  := pointwise_cover_lebesgue iscofarchimedean_cut l a b h.
```

**Already in Quince.** `Hierarchy/List`: `InList`, `list_exists`,
`fold_right`. `Hierarchy/ListForall`: `decidable_list_exists`,
`inlist_list_exists`, `list_exists_inlist`. `Numbers/RationalsOrder`:
`Q_ltb`, and `lt_Q`, which makes `q < r` the computation
`Q_ltb q r = true`. `Numbers/OfQConstructive`: `cof_of_Q_lt`,
`cof_of_Q_lt_reflect`. `Numbers/ConstructiveReals`: `close`,
`IsCofArchimedean`. `Numbers/CutsConstructiveReals`:
`iscofarchimedean_cut`. Quince lacks the statement for any reals but
the axiomatic ones.

**Obstacles.** None classical: the only decisions are between
rationals, and the only use of the cover is at a point. The Book's
Theorem 11.5.16(ii), the one use of the exercise, is classical, but the
exercise is not. `IsCofArchimedean F` is an argument, not a `Context`
(see (c4)).

**Split.** None: one file, `Numbers/PointwiseCover.v`, L1 to L9.

**Faults in the source.** Two imprecisions, no error. Exercise 11.12
does not say what `a` and `b` range over, and it applies (11.5.10),
defined for the closed `[a, b]`, to the open `(a, b)`. The hint takes
`a`, `b` rational and the interval open, as the proof of Theorem
11.5.16(ii) on p. 409 uses it. Checked on the rendered pp. 406, 409
and 424.

**Checked against.** The HoTT Book, first edition, pp. 406, 409, 424
(rendered pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.
