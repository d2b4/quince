# Hints: 2. Numbers

Hints for the absent original nodes of section 2 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`.

Both nodes waited for the foundation gap on the constructive reals'
inverse, closed on 2026-10-21: `IsField` now takes `Recip` (in
`Hierarchy/Operations`), curried over the apartness proof, in the shape
step 5 below proposed, with the binder written `` `{!Recip A} `` so it
reuses the bound `Zero` and `Apart`. Positional arguments put `Recip`
right after `Apart` (`@IsConstructiveOrderedField Q _ _ _ _ _ apart_Q
recip_Q _ _ Q_meet Q_join`). The lemmas are `field_recip_r`,
`field_recip_l`, `field_recip_unique`, `field_recip_path` (equal
elements, any proofs) in `Hierarchy/ConstructiveField`, and
`cof_recip_pos`, `cof_half` in `ConstructiveOrderedField`.

## Reals, constructive (b)

**Statements.** HoTT Book, first edition (current online build),
section 11.2.1, pp. 379–381, read in the text and on the rendered
pages:

- Weak linearity, (11.2.3), p. 379: `x < y` implies `x < z` or
  `z < y`. Apartness `x # y` is `(x < y) ∨ (y < x)`, and it implies
  `x ≠ y`. The converse needs excluded middle (Exercise 11.10).
- Theorem 11.2.4, p. 380: a real is invertible exactly when it is
  apart from `0`. The proof's first half reads a box `a < x < b`,
  `c < y < d` with all four corner products positive off `x · y = 1`.
  The second half gives the reciprocal's cuts for `x > 0` and for
  `x < 0` separately.
- Definition 11.2.7, p. 380: an ordered field has `min`, `max` and
  mere relations `≤`, `<`, `#`. `x` is invertible iff `x # 0`,
  `(F, ≤, min, max)` is a lattice, `<` is weakly linear, `#` is
  cotransitive, and the order laws of item (vi) hold.
- Theorem 11.2.8, p. 381: the Dedekind reals form an ordered
  Archimedean field. The Book omits the proof.

**Route.**

1. Apartness and the pseudo-order. Define `x ≶ y` as the sum
   `cut_lt x y + cut_lt y x`. The two sides exclude each other
   (`cut_lt_trans`, then `cut_lt_irrefl`), so the sum is a
   proposition and needs no truncation. Irreflexivity is
   `cut_lt_irrefl`, symmetry swaps the summands, and cotransitivity is
   `cut_lt_cotrans` on whichever side holds. Tightness: if neither
   strict order holds, `cut_not_lt_le` gives both `≤`, and
   `cut_le_antisym` gives the path. `IsFullPseudoOrder` asks for
   `x ≤ y ↔ ¬ (y < x)`: one direction is `cut_le_lt_trans` then
   irreflexivity, the other `cut_not_lt_le`.
2. Minimum and maximum. The lower cut of `min x y` is the conjunction
   of the two lower cuts, and its upper cut is the truncated
   disjunction of the two upper cuts; `max` is the dual. Roundedness
   takes the smaller (or larger) of two witnesses (`Q_min`, `Q_max`);
   locatedness locates both cuts and combines the four cases. The
   lattice-order laws hold on the lower predicates by definition.
3. Strong extensionality. For `+`: orient the apartness, apply
   cotransitivity at `x2 + y1`, and cancel the common summand by
   adding its negation (`cut_plus_lt_r` and the ring laws). For `×`,
   prove the first half of Theorem 11.2.4 first. If `0 < x y`, unfold
   to a box whose four corner products are positive (`min4_corners_gt`).
   Then `c ≠ 0`, and `a` and `b` share `c`'s sign. Decide `c`'s sign
   in `Q`: if `c > 0` then `0 < a`, so `0 < x`; if `c < 0` then
   `b < 0`, so `x < 0`. If `x y < 0`, apply this to `(- x) y`.
   Then `x1 y1 ≶ x2 y2` gives, by cotransitivity at `x2 y1`, either
   `(x1 - x2) y1 ≶ 0` or `x2 (y1 - y2) ≶ 0`, and the lemma gives the
   apart factor. The pseudo-ordered ring's two laws are
   `cut_plus_lt_r` (with commutativity) and `cut_mult_pos`.
4. The reciprocal. Match on the apartness itself: it is a sum, so no
   decision is needed. On `0 < x` take `cut_inv_pos x`, whose product
   with `x` is one by `cut_mult_inv_pos`. On `x < 0` take
   `- cut_inv_pos (- x)` (`cut_neg_pos` supplies the positivity), and
   the product is one by the ring's sign laws. Non-triviality is
   `inr cut_zero_lt_one`.
5. The instances `IsField Cut` and `IsConstructiveOrderedField Cut`,
   in gap 1's shape, under `Univalence` only.

**Lemmas in build order.**

```coq
(* step 1 *)
Lemma cut_lt_asym (x y : Cut) : cut_lt x y -> cut_lt y x -> Empty.
Definition cut_apart (x y : Cut) : Type := (cut_lt x y) + (cut_lt y x).
#[export] Instance apart_cut : Apart Cut := cut_apart.
Global Instance ishprop_cut_apart (x y : Cut) : IsHProp (cut_apart x y).
Global Instance isapart_cut : IsApart Cut.
Global Instance istightapart_cut `{Univalence} : IsTightApart Cut.
Global Instance ispseudoorder_cut `{Univalence} : IsPseudoOrder Cut.
Global Instance isfullpseudoorder_cut `{Univalence} : IsFullPseudoOrder Cut.

(* step 2 *)
Definition cut_min (x y : Cut) : Cut.
Definition cut_max (x y : Cut) : Cut.
Lemma cut_min_lower (x y : Cut) (q : Q) : lower (cut_min x y) q <-> prod (lower x q) (lower y q).
Lemma cut_max_lower (x y : Cut) (q : Q) : lower (cut_max x y) q <-> merely (lower x q + lower y q).
#[export] Instance meet_cut : Meet Cut := cut_min.
#[export] Instance join_cut : Join Cut := cut_max.
Global Instance islatticeorder_cut `{Univalence} : IsLatticeOrder Cut.

(* step 3 *)
Lemma cut_plus_lt_cancel_r `{Univalence} (x y z : Cut) : cut_lt (x + z) (y + z) -> cut_lt x y.
Lemma Q_pos_of_mult_pos (a c : Q) : 0 < c -> 0 < a * c -> 0 < a.
Lemma cut_mult_pos_apart (x y : Cut) : cut_lt 0 (x * y) -> x ≶ 0.
Lemma cut_mult_apart_zero `{Univalence} (x y : Cut) : x * y ≶ 0 -> x ≶ 0.
Global Instance isapartring_cut `{Univalence} : IsApartRing Cut.
Global Instance ispseudoorderedring_cut `{Univalence} : IsPseudoOrderedRing Cut.

(* step 4 *)
Definition cut_recip (x : Cut) (a : x ≶ 0) : Cut
  := match a with
     | inl n => cut_neg (cut_inv_pos (cut_neg x) (cut_neg_pos x n))
     | inr p => cut_inv_pos x p
     end.
Theorem cut_mult_recip `{Univalence} (x : Cut) (a : x ≶ 0) : x * cut_recip x a = 1.

(* step 5. Gap 1's shape, in Quince since 2026-10-21 (Hierarchy/Operations,
   Field): Recip curried over the apartness proof; IsField and
   IsConstructiveOrderedField take `{!Recip A} after Apart A. *)
#[export] Instance recip_cut : Recip Cut := cut_recip.
Global Instance isfield_cut `{Univalence} : IsField Cut.
Global Instance isconstructiveorderedfield_cut `{Univalence} : IsConstructiveOrderedField Cut.
```

**Already in Quince.**

- `Numbers/CutsOrder`: `cut_lt_irrefl`, `cut_lt_trans`,
  `cut_lt_cotrans` (weak linearity), `cut_le_refl`, `cut_le_trans`,
  `cut_le_antisym`, `cut_le_lt_trans`, `cut_lt_le_trans`.
- `Numbers/CutsField` section 1: `cut_not_lt_le`, `cut_neg_pos`;
  section 4: `cut_sub_pos`, `cut_mult_lt_l`. They sit in the classical
  file but use no `ExcludedMiddle`: `Print Assumptions` at `05b6a89`
  lists only `Univalence`, `Funext` and the kernel's axioms for
  `cut_sub_pos` and `cut_mult_lt_l`.
- `Numbers/CutsOrderAlg`: `cut_plus_lt_r`, `cut_plus_le_l`,
  `cut_zero_lt_one`, `cut_mult_pos`.
- `Numbers/CutsRing`: the operation instances and
  `iscommutativering_cut`.
- `Numbers/CutsBox`: `Box`, `corners_gt`, `min4_corners_gt`, for
  step 3's box.
- `Numbers/CutsInv`: `cut_inv_pos`, `pos_lower`, `pos_upper`;
  `Numbers/CutsInvLaw`: `cut_mult_inv_pos`.
- `Numbers/RationalsMinMax`: `Q_min`, `Q_max`, `Q_lt_min`, `Q_max_lt`,
  for step 2.
- `Hierarchy/Ring`'s sign laws (`ring_neg_mult_l`, `ring_neg_mult_r`,
  `ring_neg_neg`) for step 4's negative branch.
- `Hierarchy/DecidablePseudoOrder` builds the same five instances for
  a field with decidable trichotomy; its proofs are the template for
  the instance declarations.

**Obstacles.**

- Scope: the interface also needs min and max on cuts, which the row
  does not name; this hint includes them, and the row is left as it is.

- Gap 1 was the blocker, closed on 2026-10-21. The inverse takes
  `x ≶ 0`, and on cuts that is a sum, so step 4 is a plain match.
  Equal cuts have equal reciprocals by `field_recip_path`, whatever the
  proofs.
- `cut_not_lt_le`, `cut_neg_pos`, `cut_sub_pos` and `cut_mult_lt_l`
  live in `Numbers/CutsField`, which imports `ExcludedMiddle` and
  declares the classical instances `isdecfield_cut`,
  `isstrictorderedring_cut` and `isarchimedeanfield_cut`. Move them to
  a constructive file such as `CutsOrderAlg` instead of importing
  `CutsField`, and keep their names (naming.md, one name, one
  statement).
- `Univalence` enters through `cut_le_antisym` and the ring laws
  (`path_cut`), as a section hypothesis.
- No instance clash is expected: the classical route's apartness,
  `dec_min` and `dec_max` are `Definition`s in `DecidablePseudoOrder`,
  not instances, and no `Apart Cut`, `Meet Cut` or `Join Cut` exists
  at `05b6a89`.
- `pitfalls.md`, Other tactics: importing Stdlib `Setoid` shadows
  HoTT's `transitivity` and `irreflexivity`. Under linarith: over `Q`
  it needs `RationalsRing` and `RationalsField` imported, and a goal
  such as `lower cut_zero q` needs `change (q < 0)` first.
- Search again for `Q_pos_of_mult_pos` before adding it. If only this
  file uses it, make it `Local`.

**Split.** Two batches: (b1) steps 1–2 in `Numbers/CutsApart`
(apartness, pseudo-order, lattice), which needs nothing from the gap;
(b2) steps 3–5, strong extensionality in `CutsApart` and the field in
`Numbers/CutsConstructiveField`. Both file names are free at
`05b6a89`.

**Checked against.** HoTT Book, first edition (current online build),
pp. 379–381: the text and the rendered pages. Coq-HoTT's `Recip` and
`ApartZero` (`Classes.interfaces.canonical_names`) were read with
`Print` in the kernel Quince builds against. The gap shape is this
hint's proposal. The statements typechecked at
`05b6a89`.

## Reals, constructive (c)

**Statements.** HoTT Book, first edition (current online build),
sections 11.2.1–11.2.2, pp. 379–381, read in the text and on the
rendered pages:

- Lemma 11.2.2, p. 379: `L_x(q) ⇔ q < x` and `U_x(q) ⇔ x < q`.
- Theorem 11.2.6, p. 380: if `x < y`, there merely is a rational `q`
  with `x < q < y`. This is the Archimedean property of the
  paragraph before Theorem 11.2.8, which `IsCofArchimedean` states.
- Definition 11.2.10, p. 381: a Cauchy approximation `x : Q₊ → R_d`
  has `|x_δ - x_ε| < δ + ε`. A limit `l` has `|x_ε - l| < ε + θ` for
  all `ε, θ`.
- Theorem 11.2.12, p. 381: every Cauchy approximation in `R_d` has a
  limit. This is existence, not mere existence.

**Route.**

1. Rationals inside the cuts. Lemma 11.2.2 holds by roundedness in one
   direction and downward (or upward) closure in the other. Adding a
   rational cut shifts the predicates: `q` is lower for `x + Q_cut e`
   exactly when `q - e` is lower for `x`. One direction uses
   roundedness of `x` to split off a summand below `e`; the other uses
   closure.
2. `Q_cut` is a ring map, and `cof_of_Q` is `Q_cut`. For `Q_cut_neg`,
   `path_cut` matches the predicates after `q ↦ - q`. For
   `Q_cut_mult`, `cut_eq_sep` reduces the path to two disjointness
   facts. Each follows from the hull bounds `corner_below` and
   `corner_above`: `a b` lies between the corner products of any box,
   so it cannot be both above and below them. Then `of_int_cut`
   follows from `of_nat_cut` and `Q_cut_neg`. For `cof_of_Q_cut`, use
   quotient induction into a path (a proposition, as `Cut` is a set).
   At a fraction `n / d`, `cof_of_Q` is `of_int n / of_int d`
   (`cof_of_Q_frac`). `Q_cut (n / d) * of_int d = of_int n` holds by
   `of_int_cut`, `Q_cut_mult` and the identity in `Q` (`cof_of_Q_Q`).
   Uniqueness of the inverse finishes.
3. Closeness and the Archimedean property. After `cof_of_Q_cut`,
   `a < b + e` unfolds by step 1 to a rational `r` upper for `a` with
   `r - e` lower for `b` (`close_cut`). For the Archimedean property,
   `cut_lt a b` gives `q` with `q` upper for `a` and lower for `b`.
   Roundedness on each side makes `a < Q_cut q < b` strict, and
   `cof_of_Q_cut` rewrites the middle.
4. The limit, built as the Book builds it. `q` is lower when for some
   `ε, θ` the point `q + ε + θ` is lower for `x_ε`; upper is the
   dual, with `q - ε - θ` upper for `x_ε`.
   - Inhabited: shift a lower point of `x_1`.
   - Rounded: halve `θ`.
   - Disjoint: a lower point `q + ε + θ` of `x_ε` and an upper point
     `q - δ - σ` of `x_δ` meet one half of the closeness of `x_ε`
     and `x_δ`, giving a rational `r` with `q + ε + θ < r` and
     `r < q + ε - σ`, which is impossible.
   - Located: take `ε` an eighth of `r - q` and locate `x_ε` at
     `q + 2ε < r - 2ε`.
   - Limit: given `ε, θ`, `cut_approx` gives `c` lower and `c + θ/2`
     upper for `x_ε`. Then `s = c + ε + θ` is upper for the limit
     (with `ε` and `θ/2`) and lower for `x_ε + (ε + θ)` (step 1).
     That proves one side of the closeness; the other side is
     symmetric.
5. `IsConstructiveReals Cut` is (b)'s instance, step 3's Archimedean
   property and step 4's limit.

**Lemmas in build order.**

```coq
(* step 1–2, no field instance needed *)
Lemma lower_iff_Q_cut_lt (x : Cut) (q : Q) : lower x q <-> cut_lt (Q_cut q) x.
Lemma upper_iff_lt_Q_cut (x : Cut) (q : Q) : upper x q <-> cut_lt x (Q_cut q).
Lemma lower_plus_Q_cut (x : Cut) (e q : Q) : lower (cut_plus x (Q_cut e)) q <-> lower x (q - e).
Lemma upper_plus_Q_cut (x : Cut) (e q : Q) : upper (cut_plus x (Q_cut e)) q <-> upper x (q - e).
Lemma Q_cut_neg `{Univalence} (q : Q) : Q_cut (- q) = cut_neg (Q_cut q).
Lemma Q_cut_mult `{Univalence} (a b : Q) : Q_cut (a * b) = cut_mult (Q_cut a) (Q_cut b).
Lemma of_int_cut `{Univalence} (n : Int) : of_int (A := Cut) n = Q_cut (of_int n).

(* steps 2–5, over (b)'s instances, in a section with `{Univalence} *)
Lemma cof_of_Q_cut (q : Q) : cof_of_Q q = Q_cut q.
Lemma close_cut (e : Q) (a b : Cut)
  : close e a b
    <-> prod (merely {r : Q & prod (upper a r) (lower b (r - e))})
             (merely {r : Q & prod (upper b r) (lower a (r - e))}).
Theorem iscofarchimedean_cut : IsCofArchimedean Cut.
Definition lim_lower (x : Approximation Cut) (q : Q) : HProp
  := Build_HProp (merely {e : Qpos & {t : Qpos & lower (x e) (q + e.1 + t.1)}}).
Definition lim_upper (x : Approximation Cut) (r : Q) : HProp
  := Build_HProp (merely {e : Qpos & {t : Qpos & upper (x e) (r - e.1 - t.1)}}).
Lemma lim_disjoint (x : Approximation Cut) (q : Q)
  : lim_lower x q -> lim_upper x q -> Empty.
Lemma lim_located (x : Approximation Cut) (q r : Q) (p : q < r)
  : merely (lim_lower x q + lim_upper x r).
Definition cut_lim (x : Approximation Cut) : Cut.
Lemma cut_lim_lower (x : Approximation Cut) (q : Q)
  : lower (cut_lim x) q = lim_lower x q.
Theorem islimit_cut_lim (x : Approximation Cut) : IsApproxLimit x (cut_lim x).
Definition isconstructivereals_cut : IsConstructiveReals Cut.
```

The second group was typechecked in a section whose `Context`
(`Inv Cut` and `IsConstructiveOrderedField Cut`) stands in for (b)'s
instance, since today's classes take the total `Inv`. After gap 1 and
(b) the `Context` goes away and the statements stay as written.

**Already in Quince.**

- `Numbers/Cuts`: `cut_lower_rounded`, `cut_upper_rounded`,
  `lower_down`, `upper_up`, `lower_lt_upper`, `path_cut`.
- `Numbers/CutsApprox`: `cut_approx`, step 4's narrow interval.
- `Numbers/CutsSep`: `cut_eq_sep`; `Numbers/QIntervals`:
  `corner_below`, `corner_above`, for `Q_cut_mult`.
- `Numbers/CutsRing`: `Q_cut_plus`, `of_nat_cut`.
- `Numbers/CutsOrder`: `Q_cut_lt`, `Q_cut_lt_inv`, `Q_cut_le`.
- `Numbers/QPos` (since 2026-10-22): `Qpos`, `qpos_plus`, `path_qpos`,
  `qpos_half`, `qpos_diff`.
- `Numbers/ConstructiveReals`: `close`, its premetric closeness
  `closeness_cof` (`within e a b` is `close e.1 a b`),
  `IsCofArchimedean`, and `ispremetric_cof` (since 2026-10-23, known
  defect S2-10).
- `Numbers/Premetric`: `Approximation` (the Cauchy condition is its
  field `approx_within`), `IsApproxLimit` (`IsApproxLimit x l` is
  `within (e + d) (x d) l` for all `e`, `d`), and
  `approx_limit_unique` (the limit is unique, so the instance is a
  proposition).
- `Numbers/OfQConstructive`: `cof_of_Q_frac`, `cof_of_Q_Q`, and the
  ring-map laws of `cof_of_Q`.
- `Numbers/RationalsTactic`: `Q_mid`, `Q_mid_lt_l`, `Q_mid_lt_r`,
  `Q_two`, `Q_half_pos`.
- `Numbers/CutsOrderAlg`'s `cut_archimedean` is the naturals' form of
  the Archimedean property. `IsCofArchimedean` needs the rationals'
  form, step 3.

**Obstacles.**

- Scope: `IsConstructiveReals` also needs the Archimedean property,
  which the row does not name; this hint includes it, and the row is
  left as it is.

- The gap's effect: `cof_of_Q` divides by the image of the denominator,
  so after the gap it applies the new reciprocal to that image, with
  `cof_of_int_den_apart` as the apartness proof. `cof_of_Q_cut`'s
  proof reads through that definition. `IsConstructiveReals`'s binder
  list takes `Recip F` in place of `Inv F`.
- Neither excluded middle nor a universe raise is needed. The limit's
  predicates quantify over `Qpos` only, so they live in the universe
  of the approximants' predicates. `Numbers/CutsComplete`'s least upper
  bound quantifies over cuts and needs `ExcludedMiddle` to come back
  down (`decide_prop`).
- `pitfalls.md`, Universes: a hypothesis mentioning `Q` in a section
  `Context` fixes `Q`'s universes rigidly. Keep `IsCofArchimedean`
  and `Qpos` facts as lemma arguments. `Numbers/CutsModel` needed
  `Int` and `Q` at `Set` for the field and the bound to meet on one
  `Cut`. The instance here may meet the same constraint; only the
  statements were checked, not proofs.
- Numerals: an eighth of `r - q` is `(r - q) / 8`, every numeral
  reading in `hierarchy_scope` since 2026-10-21.
- linarith ignores equalities: rewrite `e.1 + t.1` sums into
  inequalities first (`pitfalls.md`, linarith).

**Split.** Two batches: (c1) steps 1–2 in `Numbers/CutsRationals`
(the rational cuts as a ring map; they need neither the gap nor (b),
apart from `cof_of_Q_cut`, which goes in (c2)); (c2) steps 3–5 in
`Numbers/CutsConstructiveReals`. Both file names are free at
`05b6a89`.

**Checked against.** HoTT Book, first edition (current online build),
pp. 379–381: the text and the rendered pages. Step 4 follows the
construction in the proof of Theorem 11.2.12; the limit side of
step 4 uses `cut_approx` in place of the Book's density argument,
which is this hint's choice. The statements typechecked at `05b6a89`,
the second group under a stand-in `Context`.
