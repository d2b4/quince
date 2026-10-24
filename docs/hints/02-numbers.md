# Hints: 2. Numbers

Hints for the absent original nodes of section 2 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`.

Reals, constructive (b) landed on 2026-10-23 in `Numbers/CutsApart`,
`CutsMinMax`, `CutsApartRing` and `CutsConstructiveField`; (c) builds
on their instances. Both waited
for the foundation gap on the constructive reals' inverse, closed on
2026-10-21: `IsField` takes `Recip` (in `Hierarchy/Operations`), curried
over the apartness proof, with the binder written `` `{!Recip A} `` so
it reuses the bound `Zero` and `Apart`. Positional arguments put `Recip`
right after `Apart` (`@IsConstructiveOrderedField Q _ _ _ _ _ apart_Q
recip_Q _ _ Q_meet Q_join`). The lemmas are `field_recip_r`,
`field_recip_l`, `field_recip_unique`, `field_recip_path` (equal
elements, any proofs) in `Hierarchy/ConstructiveField`, and
`cof_recip_pos`, `cof_half` in `ConstructiveOrderedField`.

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
