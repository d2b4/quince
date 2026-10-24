# Hints: 12. Topology and metric spaces

Hints for the absent original nodes of section 12 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`. Declarations marked "proposed shape" do
not exist yet; each is stated once, in the first hint that needs it, and
later hints reuse it.

Munkres, *Topology*, and Johnstone, *Stone Spaces*, which the rows
cite, were not available to read. Their results are read here in open
texts: Badzioch, *MTH 427/527 Introduction to Topology I: General
Topology*, lecture notes (University at Buffalo, dated 2018-08-07,
author's course page), whose page numbers are the PDF's; Gehrke and van
Gool, *Topological Duality for Distributive Lattices*, arXiv:2203.03286v5
(2023-04-05), cited by printed page; and the nLab page "Tychonoff
theorem" (revision of 2024-10-11). A section or theorem number given for
Munkres or Johnstone comes from the row, not from reading.

## Compact metric spaces

**Statements.** Lebl, *Basic Analysis I*, version 6.3 (2026-05-15),
chapter 7, not *Basic Analysis II*, which the row cites: volume II
(chapters 8–11) uses these results and does not prove them:

- Lemma 7.4.10 (Lebesgue covering lemma), p. 282: if every sequence in
  `K ⊂ X` has a subsequence converging in `K`, then every open cover of
  `K` has a `δ > 0` such that each `B(x, δ)`, `x ∈ K`, lies in one member.
- Theorem 7.4.11, p. 282: `K` is compact if and only if every sequence
  in `K` has a subsequence converging to a point of `K`.
- Exercise 7.4.12, p. 286: in a complete metric space, `K` is compact if
  and only if it is closed and totally bounded (for each `ε > 0`,
  finitely many `ε`-balls cover `K`).
- Theorem 7.5.11, p. 291: a continuous map from a compact metric space
  into a metric space is uniformly continuous (Heine–Cantor).

Badzioch's notes, chapter 16, pp. 98–100, give the same for whole spaces:
Theorem 16.2 (compact iff sequentially compact), Lemma 16.8 (a Lebesgue
number for every open cover of a sequentially compact space), Lemma
16.11 (a sequentially compact space has a finite `ε`-net for each `ε`)
and Corollary 16.12.

**Route.**

1. Compact gives totally bounded at once: cover `K` by the `ε`-balls
   around its own points, indexed by `{x : X & K x}`, and take a finite
   subcover.
2. The Lebesgue number of a compact `K`, directly from the cover: for each
   point choose (under the truncation) a radius `r` with `B(x, 2r)` inside
   a member; the balls `B(x, r)` cover `K`; the least radius of a finite
   subcover works. This is CompactProduct's tube argument with
   `list_rmin`, and needs no `ExcludedMiddle`.
3. Heine–Cantor from step 2, applied to the cover by the sets
   `{x | dY (f x) (f c) < e/2}`; this is Lebl's proof of 7.5.11.
4. Compact gives sequentially compact (Lebl's 7.4.11, first half): if no
   point of `K` is a cluster point of `u`, the balls that each meet `u`
   only finitely often cover `K` and a finite subcover meets `u` finitely
   often, which is absurd; this needs `ExcludedMiddle`. At a cluster
   point the subsequence is built by search, not choice: the next index
   with `d x (u k) < 1/(j+1)` past the last one exists merely, and the
   test is decidable (`Rle_lt_dec`), so Coq-HoTT's
   `Misc.BoundedSearch.minimal_n` finds it.
5. A Cauchy sequence with a convergent subsequence converges, so a
   compact space is complete (with step 4).
6. Sequentially compact gives compact (Lebl's second half, Badzioch's
   16.2 (⇐)): the Lebesgue number by contradiction, choosing a bad point
   for each `1/(n+1)` (`HasTrChoice 0 nat`); then total boundedness by the
   greedy sequence of points pairwise at least `ε` apart, which chooses a
   new point for each finite list of old ones (`HasTrChoice 0 (list X)`,
   the honest hypothesis: each step depends on all earlier ones); then the
   net at the Lebesgue radius gives the finite subcover.
7. Complete and totally bounded give sequentially compact, the diagonal
   argument: take a net for each `1/(k+1)` once (`HasTrChoice 0 nat`),
   then at each stage keep the first ball of the net that holds
   infinitely many remaining terms. "First" is defined by
   `ExcludedMiddle`, so no further choice is made. The diagonal sequence
   is Cauchy, and its limit lies in `K` because `K` is closed
   (`ClosedLimit.closed_lim`).
8. Lebl's Exercise 7.4.12 combines steps 1, 4 (with `compact_closed`), 6
   and 7.

**Lemmas in build order.**

```coq
(* in a section over d : X -> X -> R, IsMetric d, local Open X := open_metric d *)
(* proposed shapes *)
Definition IsSeqCompact (K : X -> HProp) : Type
  := forall u : nat -> X, (forall n, K (u n))
     -> merely {φ : nat -> nat & increasing_index φ
                * {x : X & K x * is_lim (fun k => u (φ k)) eventually x}}.
Definition IsTotallyBounded (K : X -> HProp) : Type
  := forall e : R, 0 < e
     -> merely {l : list X & (forall y, InList y l -> K y)
                * (forall x, K x -> merely {y : X & InList y l * (d y x < e)})}.

Lemma lebesgue_number (K : X -> HProp) (cK : IsCompact K) {I : Type}
  (U : I -> X -> HProp) (oU : forall i, is_open (U i)) (c : covers U K)
  : merely {δ : R & (0 < δ) * forall x, K x -> merely {i : I & subset (ball d x δ) (U i)}}.
Lemma compact_totally_bounded (K : X -> HProp) (cK : IsCompact K) : IsTotallyBounded K.
Lemma seq_compact_complete (u : nat -> X) (cu : IsCauchy d u)
  (φ : nat -> nat) (hφ : increasing_index φ) (x : X)
  (l : is_lim (fun k => u (φ k)) eventually x)
  : is_lim u eventually x.
Lemma compact_cluster `{ExcludedMiddle} (K : X -> HProp) (cK : IsCompact K)
  (u : nat -> X) (hu : forall n, K (u n))
  : merely {x : X & K x * forall (e : R) (N : nat), 0 < e
                             -> merely {n : nat & (N <= n)%nat * (d x (u n) < e)}}.
Theorem compact_seq_compact `{ExcludedMiddle} (K : X -> HProp) (cK : IsCompact K)
  : IsSeqCompact K.
Theorem compact_complete `{Funext} `{ExcludedMiddle}
  (cX : IsCompact (⊤ : X -> HProp)) : IsComplete d.
Lemma lebesgue_number_seq `{ExcludedMiddle} `{HasTrChoice 0 nat} (K : X -> HProp)
  (sK : IsSeqCompact K) {I : Type}
  (U : I -> X -> HProp) (oU : forall i, is_open (U i)) (c : covers U K)
  : merely {δ : R & (0 < δ) * forall x, K x -> merely {i : I & subset (ball d x δ) (U i)}}.
Lemma seq_compact_totally_bounded `{ExcludedMiddle} `{HasTrChoice 0 (list X)}
  (K : X -> HProp) (sK : IsSeqCompact K)
  : IsTotallyBounded K.
Theorem seq_compact_compact `{ExcludedMiddle} `{HasTrChoice 0 nat} `{HasTrChoice 0 (list X)}
  (K : X -> HProp) (sK : IsSeqCompact K)
  : IsCompact K.
Theorem totally_bounded_seq_compact `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  `{!IsComplete d} (K : X -> HProp) (kK : closed K) (tK : IsTotallyBounded K)
  : IsSeqCompact K.
Theorem compact_iff_closed_totally_bounded `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  `{HasTrChoice 0 (list X)} `{!IsComplete d} (K : X -> HProp)
  : IsCompact K <-> closed K * IsTotallyBounded K.

(* in a section over Funext, dX and dY metrics, local opens from both *)
Theorem heine_cantor (cX : IsCompact (⊤ : X -> HProp)) (f : X -> Y) `{!IsContinuous f}
  (e : R) (he : 0 < e)
  : merely {δ : R & (0 < δ) * forall x y, dX x y < δ -> dY (f x) (f y) < e}.
```

The file opens `type_scope` after `hierarchy_scope`, as
`Analysis/BolzanoWeierstrass` does, so that `*` is the product of types.

**Already in Quince.**

- `Compact.IsCompact`, `covers`, `covers_list`, `closed`,
  `compact_meet_closed`; `MetricCompact.compact_closed` and
  `compact_bounded`, and `list_rmin`, `list_rmin_pos`, `list_rmin_le` for
  the least radius of step 2.
- `CompactProduct.tube` is the model of step 2's index type of points
  with radii, which keeps the cover small.
- `CompleteMetric.IsCauchy`, `IsComplete`, `cauchy_of_lim`, `lim_unique`;
  `MetricLimit.is_lim_sequence_metric_iff` turns `is_lim` into
  `ε`–`N` form.
- `MonotoneSubsequence.increasing_index`, `increasing_index_compose`,
  `increasing_index_ge`, and `Sequences.Un_cv_subseq` for subsequences.
- `ClosedLimit.closed_lim` (step 7's limit stays in `K`).
- `MetricLimit.continuous_metric_iff` and `continuous_at_metric_iff` for
  step 3's continuity.
- `Analysis/UniformContinuity.Heine_cor2` is Heine–Cantor on a closed
  interval of `R`; it stays, and the general theorem should be checked
  against it on `closed_interval` (an `Example`), not used to replace it.
- `CompactBox.heine_borel` and `EuclideanCompact.heine_borel_euclid`
  already give compactness in `R`ⁿ; Bolzano–Weierstrass is not needed by
  this node.

**Obstacles.**

- `IsSeqCompact` and `IsTotallyBounded` are new names; nothing in
  `theories/` defines sequential compactness or total boundedness
  (`grep` for `sequential`, `totally`, `net`).
- `ExcludedMiddle` enters at step 4 (cluster points), step 6 and step 7;
  steps 1–3 and 5 are constructive and should stay in a section without
  it.
- `HasTrChoice 0 (list X)` is choice over the carrier's lists. It is
  implied by full choice and is weaker than it; a batch that finds a way
  round the greedy sequence should drop it. Whether countable choice
  alone suffices over ZF was not checked here.
- Writing `*` between types needs `type_scope` (or `%type`) in this
  layer: `K x * is_lim …` failed in `hierarchy_scope` ("has type Type
  while it is expected to have type HProp").

**Split.** (a) steps 1–5 and Heine–Cantor, in `Topology/CompactMetric`;
(b) steps 6–8 and the equivalence. Each is one batch.

**Landed (a)** (2026-10-24). Steps 1–3 are `Topology/CompactMetric`
(`IsTotallyBounded`, `compact_totally_bounded`, `lebesgue_number`,
`uniformly_continuous`, `heine_cantor`); steps 4–5 are
`Topology/SeqCompact` (`IsSeqCompact`, `is_cluster`, `compact_cluster`,
`cluster_subseq`, `compact_seq_compact`, `cauchy_subseq_lim`,
`compact_complete`). The search of step 4 uses `Rle_lt_dec`, so only
the cluster point takes `ExcludedMiddle`. The `Example` against
`Heine_cor2` on a closed interval was not written: it needs the
interval as a metric subspace. (b) reads `lebesgue_number`'s shape for
`lebesgue_number_seq`.

**Landed (b)** (2026-10-24). Step 6 is `Topology/SeqCompactCompact`
(`list_merely_choice`, `lebesgue_number_seq`, `greedy`,
`seq_compact_totally_bounded`, `compact_of_seq_compact_totally_bounded`,
`seq_compact_compact`, `compact_iff_seq_compact`); steps 7–8 are
`Topology/CompleteTotallyBounded` (`infinitely`, `first_infinite`,
`stage`, `center`, `totally_bounded_cluster`,
`totally_bounded_seq_compact`, `compact_iff_closed_totally_bounded`).
Step 7 builds a cluster point, the limit of the stages' centers, in
place of the diagonal subsequence, and reuses `cluster_subseq`. The
equivalence needs no `HasTrChoice 0 (list X)`: the net is a hypothesis
there, so `compact_of_seq_compact_totally_bounded` uses only the
Lebesgue number.

**Checked against.** Lebl, *Basic Analysis I*, version 6.3, pp. 282,
286 and 291, the text and the rendered pages; Badzioch's notes,
pp. 98–100, the text and the rendered pages; the choice analysis of
steps 4, 6 and 7 is this hint's; the statements typechecked at
`05b6a89`.

## The Baire category theorem

**Statements.** Axler, *Measure, Integration & Real Analysis*, Springer
GTM 282 (2020), author's PDF dated 2026-06-12, section 6E, 6.76 (Baire's
Theorem), p. 185:

- (a) a complete metric space is not the countable union of closed
  subsets with empty interior;
- (b) the countable intersection of dense open subsets of a complete
  metric space is nonempty.

The proof builds points `f_n` and radii `r_n ∈ (0, 1/n)` with nested
closed balls `B̄(f_{n+1}, r_{n+1}) ⊆ B(f_n, r_n) ∩ G_{n+1}` (6.77–6.79,
read on the rendered page; the balls are closed). The nLab page
"dependent choice" (revision of 2025-12-10) states dependent choice: an
entire relation on an inhabited set has a sequence along it; it names the
Baire category theorem for complete metric spaces as a typical
application. The row's claim that the theorem is equivalent to dependent
choice over ZF (Blair, 1977) was not read here.

**Route.**

1. State dependent choice as a class over a carrier (proposed shape),
   as `HasTrChoice 0 nat` is over its index, and derive the staged form
   (a relation that depends on the step `n`) from it at `nat * A`.
2. Shrinking a ball: given an open ball and a dense open `G`, there is a
   point of both and a closed ball around it, of radius at most
   `1/(n+1)`, inside the ball and `G`. Positive radii come from
   `open_metric_iff`, halved so that the closed ball fits.
3. Run staged dependent choice on pairs (point, radius) with the relation
   of step 2 at step `n`. The centres form a Cauchy sequence because each
   later centre lies in the earlier closed ball and the radii fall below
   `1/(n+1)`.
4. The limit lies in every closed ball (`ClosedLimit.lim_dist_le`, which
   takes no `ExcludedMiddle`, on the tail of the sequence), so in every
   `G_n` and in the first ball. This proves the usual stronger form: the
   intersection is dense. Axler's (b) is the case of an inhabited space.
5. Axler's (a) from (b): the complement of a closed set with empty
   interior is open and dense. Going from "no ball lies inside `F`" to
   "every ball has a point outside `F`" needs `ExcludedMiddle`.

**Lemmas in build order.**

```coq
(* proposed shape *)
Class HasDependentChoice (A : Type) :=
  dependent_choice : forall (Rel : A -> A -> HProp), (forall a, merely {b : A & Rel a b})
    -> forall a0 : A, merely {u : nat -> A & (u 0%nat = a0) * forall n, Rel (u n) (u (S n))}.

Lemma dependent_choice_staged {A : Type} `{HasDependentChoice (nat * A)}
  (Rel : nat -> A -> A -> HProp) (h : forall n a, merely {b : A & Rel n a b}) (a0 : A)
  : merely {u : nat -> A & (u 0%nat = a0) * forall n, Rel n (u n) (u (S n))}.
Lemma hastrchoice_nat_of_dependent_choice {A : Type} `{HasDependentChoice (nat * A)}
  (B : nat -> A -> HProp) (h : forall n, merely {a : A & B n a})
  : merely (forall n, {a : A & B n a}).

(* in a section over d : X -> X -> R, IsMetric d, local Open X := open_metric d *)
(* proposed shapes *)
Definition closed_ball (x : X) (r : R) : X -> HProp := fun y => Build_HProp (d x y ≤ r).
Definition IsDense (G : X -> HProp) : Type
  := forall (x : X) (e : R), 0 < e -> merely {y : X & ball d x e y * G y}.
Definition empty_interior (F : X -> HProp) : Type
  := forall (x : X) (e : R), 0 < e -> ~ subset (ball d x e) F.

Lemma closed_ball_ball (x : X) (r s : R) (h : r < s) : subset (closed_ball x r) (ball d x s).
Lemma shrink_ball (G : X -> HProp) (oG : is_open G) (dG : IsDense G)
  (x : X) (r : R) (hr : 0 < r) (n : nat)
  : merely {y : X & {s : R & (0 < s) * (s ≤ / INR (S n))
                            * subset (closed_ball y s) (ball d x r ⊓ G)}}.
Lemma nested_cauchy (u : nat -> X) (r : nat -> R)
  (hn : forall n, subset (closed_ball (u (S n)) (r (S n))) (closed_ball (u n) (r n)))
  (hr : forall n, r n ≤ / INR (S n))
  : IsCauchy d u.
Lemma nested_lim_in `{Funext} (u : nat -> X) (r : nat -> R)
  (hn : forall n, subset (closed_ball (u (S n)) (r (S n))) (closed_ball (u n) (r n)))
  (y : X) (l : is_lim u eventually y) (n : nat)
  : closed_ball (u n) (r n) y.

(* with Funext and IsComplete d *)
Theorem baire `{HasDependentChoice (nat * (X * R))}
  (G : nat -> X -> HProp) (oG : forall n, is_open (G n)) (dG : forall n, IsDense (G n))
  : IsDense (fun y => Build_HProp (forall n, G n y)).
Corollary baire_nonempty `{HasDependentChoice (nat * (X * R))} (h : merely X)
  (G : nat -> X -> HProp) (oG : forall n, is_open (G n)) (dG : forall n, IsDense (G n))
  : merely {y : X & forall n, G n y}.
Lemma dense_complement `{ExcludedMiddle} (F : X -> HProp) (iF : empty_interior F)
  : IsDense (complement F).
Theorem baire_closed `{ExcludedMiddle} `{HasDependentChoice (nat * (X * R))} (h : merely X)
  (F : nat -> X -> HProp) (cF : forall n, closed (F n)) (iF : forall n, empty_interior (F n))
  : ~ (forall x, merely {n : nat & F n x}).
```

**Already in Quince.**

- `CompleteMetric.IsCauchy`, `IsComplete`, `lim_complete` (the limit as
  a sigma, since limits are unique).
- `ClosedLimit.lim_dist_le` (closed balls are closed under limits) and
  `Rinv_INR_S_pos`, `Rinv_INR_S_le` for the radii `1/(n+1)`.
- `Metric.open_metric_iff`, `ball_inside`, `ball_sub`, `open_ball`.
- `Subsets.complement` for (a).
- `Interior.interior` is the general interior under `PropResizing`; the
  metric `empty_interior` above avoids it, and the two should be related
  by a lemma if both are used.

**Obstacles.**

- No dependent choice exists in Quince or in Coq-HoTT (`grep` for
  `DependentChoice`; Quince has `HasOChoice` in `Hierarchy/Projective`,
  re-proved from Coq-HoTT, and Coq-HoTT the global axiom
  `Sets.AC.Choice`, which Quince does not use).
  `HasDependentChoice` is a new hypothesis class; adding it is a
  hierarchy decision for the planning session. Urysohn's lemma below
  reuses it.
- The hypothesis is taken at `nat * (X * R)`, the staged pairs of step 3,
  so the statement says exactly where choice is used.
- Remark, from memory and not read: for a separable space the choices of
  step 3 can be made along a dense sequence, so no choice principle is
  needed there.

**Split.** One batch: `Topology/Baire`, with the class in a small file
of its own (for example `Topology/DependentChoice`, or wherever the
planning session puts choice principles), since section 27's uniform
boundedness, open mapping and closed graph rows will take it too.

**Landed** (2026-10-24). `Hierarchy/DependentChoice` (`HasDependentChoice`,
`dependent_choice_staged`, `nat_choice_of_dependent_choice`) and
`Topology/Baire` (`closed_ball`, `IsDense`, `empty_interior`,
`shrink_ball`, `nested_cauchy`, `nested_lim_in`, `baire`,
`baire_nonempty`, `dense_complement`, `baire_closed`), with the
statements above. `nested_lim_in` decides `d (u n) y ≤ r n` by
`Rle_lt_dec` instead of `lim_dist_le`, so it takes no `Funext`; the
staged relation sends a nonpositive radius anywhere, so it is entire.
`Interior.interior` was not used, so no lemma relates it to
`empty_interior`.

**Checked against.** Axler, GTM 282 (2020), p. 185, the text and the
rendered page; nLab "dependent choice" (text); Blair (1977) not read; the
statements typechecked at `05b6a89`.

## Tychonoff's theorem (a)

**Statements.** Badzioch's notes, p. 95, Theorem 15.5: if `X` and `Y`
are compact, so is `X × Y`; p. 96, Corollary 15.6: a product of finitely
many compact spaces is compact (by induction). The proof is the tube
lemma: for each `x`, finitely many basic rectangles cover `{x} × Y`, and
the meet `Z_x` of their first factors is an open set whose tube
`Z_x × Y` they cover; finitely many `Z_x` cover `X`. Munkres, section 26,
is the row's citation and was not read.

**Route.**

1. The product topology on `X * Y` generated by the rectangles of opens,
   through `Base` (`IsBase` holds: `⊤ × ⊤` covers, and the meet of two
   rectangles is a rectangle). Projections and pairs are continuous.
2. The tube lemma for subsets, as `CompactProduct.tube` does it for the
   max metric: replace the balls by rectangles, and the least radius by
   the finite meet of the first factors (`open_meet_fin`, or a fold over
   the list).
3. `compact_prod_top`: cover `K` by the tubes' open first factors and
   take a finite subcover; join the lists (`list_bind`).
4. Finite families by induction on `n`, splitting the product over
   `Fin n.+1` into the product over `Fin n` and the last factor, as
   `CompactBox.vec_snoc` does for `R`ⁿ.
5. Check the metric case against `CompactProduct`: the max-metric
   topology on `X * Y` agrees with the product topology (an `Example` or a
   lemma), so `CompactProduct.compact_prod` becomes a corollary.

**Lemmas in build order.**

```coq
(* in a section over X Y : Type, Open X, Open Y; proposed shapes *)
Definition rectangle (j : {U : X -> HProp & is_open U} * {V : Y -> HProp & is_open V})
  : X * Y -> HProp
  := fun p => (fst j).1 (fst p) ⊓ (snd j).1 (snd p).
Global Instance isbase_rectangle `{!IsTopology X, !IsTopology Y} : IsBase rectangle.
Definition open_prod : Open (X * Y) := open_base rectangle.
Definition istopology_prod `{Funext} `{!IsTopology X, !IsTopology Y}
  : @IsTopology (X * Y) open_prod
  := istopology_base rectangle.
Lemma continuous_fst : @IsContinuous (X * Y) X open_prod _ fst.
Lemma continuous_snd : @IsContinuous (X * Y) Y open_prod _ snd.
Lemma continuous_pair `{Univalence} `{!IsTopology X, !IsTopology Y} {Z : Type} `{IsTopology Z}
  (f : Z -> X) (g : Z -> Y) `{!IsContinuous f, !IsContinuous g}
  : @IsContinuous Z (X * Y) _ open_prod (fun z => (f z, g z)).
Definition top_prod_subset (K : X -> HProp) (L : Y -> HProp) : X * Y -> HProp
  := fun p => Build_HProp (K (fst p) * L (snd p)).
Lemma tube_top `{!IsTopology X} {I : Type} (U : I -> X * Y -> HProp)
  (oU : forall i, @is_open (X * Y) open_prod (U i))
  (L : Y -> HProp) (cL : IsCompact L) (x : X)
  (c : forall y, L y -> merely {i : I & U i (x, y)})
  : merely {W : X -> HProp & {l : list I & is_open W * W x
      * forall x' y, W x' -> L y -> merely {i : I & InList i l * U i (x', y)}}}.
Theorem compact_prod_top `{!IsTopology X} (K : X -> HProp) (L : Y -> HProp)
  (cK : IsCompact K) (cL : IsCompact L)
  : @IsCompact (X * Y) open_prod (top_prod_subset K L).

(* finite families; proposed shapes *)
Fixpoint fin_prod (n : nat) : (Fin n -> Type) -> Type
  := match n with
     | O => fun _ => Unit
     | S n => fun X => fin_prod n (fun i => X (inl i)) * X (inr tt)
     end.
Fixpoint open_fin_prod (n : nat) : forall (X : Fin n -> Type), (forall i, Open (X i))
  -> Open (fin_prod n X)
  := match n with
     | O => fun X _ => open_discrete Unit
     | S n => fun X oX => @open_prod _ _ (open_fin_prod n (fun i => X (inl i)) (fun i => oX (inl i)))
                                        (oX (inr tt))
     end.
Theorem compact_fin_prod (n : nat) (X : Fin n -> Type) (oX : forall i, Open (X i))
  (t : forall i, @IsTopology (X i) (oX i))
  (c : forall i, @IsCompact (X i) (oX i) ⊤)
  : @IsCompact (fin_prod n X) (open_fin_prod n X oX) ⊤.
```

**Already in Quince.**

- `Base.IsBase`, `open_base`, `istopology_base`, `open_base_member`,
  `continuous_base` (step 1's pairs).
- `Space.meet_fin`, `open_meet_fin`, `open_discrete`.
- `CompactProduct.tube`, `compact_prod`, `list_bind`, `inlist_bind`: the
  metric proof to generalise; `CompactProduct.prod_subset` is the same
  subset as `top_prod_subset` but lives in a section over two metrics,
  so the batch should move it out and use one name.
- `CompactBox.vec_snoc` and `continuous_vec_snoc` show the `Fin n.+1`
  split.
- No product topology on general spaces exists yet (`grep` for
  `product` under `Topology/`).

**Obstacles.**

- Universes. The tube lemma covers `L` by a family indexed by opens of
  `X` and `Y`, a type one universe above them, so `cL : IsCompact L` is
  used at a larger index universe than in the metric proof. The
  statements typecheck, but universe constraints come from proofs: a
  batch should check that `compact_prod_top` still applies to
  `compact_interval` (an `Example`). If it does not, index the
  rectangles by `Hausdorff.opens_with`-style lowered subsets under
  `PropResizing`, as general topology (b) did, or by the points and
  witnesses only.
- `o` is the composition notation (`pitfalls.md`, Notations): a binder
  named `o` failed to parse here, so the family of opens is `oX`.

**Split.** One batch: `Topology/ProductTopology` (steps 1, 5) and
`Topology/CompactProductTop` (steps 2–4).

**Landed** (2026-10-24). `Topology/ProductTopology` (`prod_subset`,
moved there from `CompactProduct`; `rect_index`, `rectangle`,
`isbase_rectangle`, `open_prod`, `istopology_prod`, `continuous_fst`,
`continuous_snd`, `continuous_pair`), `Topology/CompactProductTop`
(`list_meet`, `tube_top`, `compact_prod_top`, `fin_prod`,
`open_fin_prod`, `istopology_fin_prod`, `compact_fin_prod`) and
`Topology/ProductMetric` (step 5: `compact_coarser`, `open_max_dist_iff`,
`compact_prod_max`), which keeps the second file under 250 lines. The
universe obstacle came up in `continuous_pair`, not in compactness:
`Base.continuous_base` forms the union over all rectangles, whose index,
the pairs of opens, must then fit the universe of the subsets
(`u0 <= u1` in its constraints). So `continuous_pair` goes through
`Interior.open_of_neighborhood` and takes `PropResizing`.
`compact_prod_top` applies to `compact_interval` unchanged
(`CompactProductTop.compact_square`). The meet of the first factors is a
fold along the list, `list_meet`, not `open_meet_fin`.

**Checked against.** Badzioch's notes, pp. 95–96, the text and the
rendered pages; Munkres not read; the statements typechecked at
`05b6a89`.

## Tychonoff's theorem (b)

**Statements.**

- Badzioch's notes, p. 104, Theorem 17.1: a product of compact spaces is
  compact; the proof there goes through Lemma 17.5 (compact iff every
  centred family of closed sets has a common point) and Zorn's lemma
  (17.15). Proposition 17.16 and Corollary 17.17, p. 108: products of
  Hausdorff spaces are Hausdorff, so products of compact Hausdorff spaces
  are compact Hausdorff.
- nLab, "Tychonoff theorem" (revision of 2024-10-11), proof via
  ultrafilters and the remark after it: choice enters twice, once to pick
  a limit in each factor of the image ultrafilter (not needed when the
  factors are Hausdorff, since limits are then unique) and once in the
  ultrafilter theorem; so over ZF the ultrafilter principle implies
  Tychonoff's theorem for Hausdorff spaces. Section "Proof of converses":
  Tychonoff's theorem implies the axiom of choice, and its Hausdorff case
  implies the ultrafilter theorem.
- Gehrke and van Gool, p. 55 (after the proof of Theorem 3.10): over ZF
  the prime
  filter theorem is equivalent to the ultrafilter theorem for Boolean
  algebras and is strictly weaker than choice (citing Howard and Rubin,
  1998).

**Route.** Ultrafilters, not Munkres's centred families, because the
filter rows exist and the choice then splits into two named hypotheses.

1. Ultrafilters on a type as prime filters on its subsets (proposed
   shape), and the ultrafilter principle for a type as a class (proposed
   shape): every filter is coarser than an ultrafilter.
2. Under `ExcludedMiddle`, a space is compact exactly when every
   ultrafilter has a limit; the converse direction takes the ultrafilter
   principle on the space.
3. The product topology on `forall i, X i`, generated by finite meets of
   cylinders (lists of an index and an open of that factor). A filter
   converges to `f` exactly when each projected filter converges to
   `f i`.
4. The image of an ultrafilter is an ultrafilter
   (`Filter.filter_image`).
5. Tychonoff: given an ultrafilter on the product, each projection has a
   limit, merely; `HasTrChoice 0 I` assembles them into a point, and
   step 3 makes it a limit. With step 2 the product is compact.
6. Hausdorff factors: limits are unique (`FilterLimit.filter_lim_unique`),
   so the family of limits is a family of propositions and no
   `HasTrChoice` is needed.

**Lemmas in build order.**

```coq
(* in a section over I : Type, X : I -> Type, forall i, Open (X i); proposed shapes *)
Definition cylinder (j : {i : I & {U : X i -> HProp & is_open U}}) : (forall i, X i) -> HProp
  := fun f => j.2.1 (f j.1).
Fixpoint cylinder_meet (l : list {i : I & {U : X i -> HProp & is_open U}})
  : (forall i, X i) -> HProp
  := match l with
     | nil => ⊤
     | cons j l => cylinder j ⊓ cylinder_meet l
     end.
Global Instance isbase_cylinder_meet : IsBase cylinder_meet.
Definition open_pi : Open (forall i, X i) := open_base cylinder_meet.
Lemma continuous_eval (i : I) : @IsContinuous _ (X i) open_pi _ (fun f => f i).

(* proposed shapes *)
Class IsUltrafilter {X : Type} (F : (X -> HProp) -> HProp) := {
  ultrafilter_filter :: IsFilter F ;
  ultrafilter_prime : forall P Q : X -> HProp, F (P ⊔ Q) -> F P ⊔ F Q }.
Class HasUltrafilters (X : Type) :=
  ultrafilter_above : forall F : (X -> HProp) -> HProp, IsFilter F
    -> merely {G : (X -> HProp) -> HProp & IsUltrafilter G * filter_le G F}.

(* in a section over Univalence, X : Type, IsTopology X *)
Lemma compact_ultrafilter_lim `{ExcludedMiddle} (cX : IsCompact (⊤ : X -> HProp))
  (F : (X -> HProp) -> HProp) `{!IsUltrafilter F}
  : merely {x : X & is_filter_lim F x}.
Lemma compact_of_ultrafilter_lim `{ExcludedMiddle} `{!HasUltrafilters X}
  (h : forall F : (X -> HProp) -> HProp, IsUltrafilter F -> merely {x : X & is_filter_lim F x})
  : IsCompact (⊤ : X -> HProp).
Global Instance isultrafilter_image {Y : Type} (f : X -> Y)
  (F : (X -> HProp) -> HProp) `{!IsUltrafilter F}
  : IsUltrafilter (filter_image f F).

(* in a section over Univalence, ExcludedMiddle, X : I -> Type with topologies *)
Lemma pi_lim_iff (F : ((forall i, X i) -> HProp) -> HProp) `{!IsFilter F} (f : forall i, X i)
  : @is_filter_lim _ (open_pi X) F f
    <-> forall i, is_filter_lim (filter_image (fun g => g i) F) (f i).
Theorem tychonoff `{HasTrChoice 0 I} `{!HasUltrafilters (forall i, X i)}
  (c : forall i, IsCompact (⊤ : X i -> HProp))
  : @IsCompact _ (open_pi X) ⊤.
Theorem tychonoff_hausdorff `{!HasUltrafilters (forall i, X i)}
  `{forall i, IsHausdorff (X i)} (c : forall i, IsCompact (⊤ : X i -> HProp))
  : @IsCompact _ (open_pi X) ⊤.
```

**Already in Quince.**

- `Filter.IsFilter`, `IsPreFilter`, `filter_le` (finer is smaller:
  `filter_le F G` is `subset G F`), `filter_image`, `isfilter_image`,
  `filter_not_bot`.
- `FilterLimit.is_filter_lim`, `IsHausdorff`, `filter_lim_unique`,
  `locally`.
- `FilterConstructions.filter_principal`, `filter_point` (principal
  ultrafilters as examples).
- `Base` and (a)'s `open_prod`; `Hausdorff.compact_closed_hausdorff`.

**Obstacles.**

- No ultrafilters exist yet (`grep` for `ultrafilter`). The prime form of
  `IsUltrafilter` is used because `fun x => ~ P x` is a proposition only
  under `Funext`, and a class should not take it (`hierarchy.md`); under
  `ExcludedMiddle` the prime form gives `F P` or `F (complement P)`.
- The row's "axiom of choice as a hypothesis" becomes three named ones:
  `ExcludedMiddle`, `HasTrChoice 0 I` and `HasUltrafilters` on the
  product. All follow from full choice. The Hausdorff case drops the
  second, as the nLab remark says.
- Step 2's converse (ultrafilter limits give compactness) needs the
  ultrafilter principle on `X` itself; in step 5 it is taken on the
  product only.
- Universes: filters on the product are predicates on its subsets, two
  universes up; `filter_image` should be checked to stay in the universe
  of `IsCompact`'s index.

**Split.** (b1) ultrafilters and step 2; (b2) the product topology,
step 3 and both theorems. Each is one batch after (a).

**Landed (b1)** (2026-10-24). `Topology/Ultrafilter` (`IsUltrafilter`,
`HasUltrafilters`, `isultrafilter_point`, `isultrafilter_image`,
`list_join`, `ultrafilter_list_join`, `ultrafilter_compl`) and
`Topology/UltrafilterCompact` (`compact_ultrafilter_lim`,
`outside_filter`, `isfilter_outside`, `compact_of_ultrafilter_lim`,
`compact_iff_ultrafilter_lim`), with the statements above, step 4
included. The section takes `Univalence` and `ExcludedMiddle` for both
directions. The universes gave no trouble: `IsCompact` took the cover
indexed by opens that miss the ultrafilter. (b2) remains: step 3's
`open_pi`, `pi_lim_iff`, `tychonoff` and `tychonoff_hausdorff`. Step 3
should not prove continuity through `Base.continuous_base`, which
fails for a base indexed by opens (`pitfalls.md`, Universes); (a)'s
`ProductTopology.continuous_pair` shows the way around it.

**Landed (b2)** (2026-10-24). `Topology/PiTopology` (`cyl_index`,
`cylinder`, `cylinder_meet`, which is `CompactProductTop.list_meet` of
the cylinders, `isbase_cylinder_meet`, `open_pi`, `istopology_pi`,
`continuous_eval`, `pi_lim_iff`) and `Topology/Tychonoff`
(`factor_lim`, `pi_lim_of_factor_lim`, `tychonoff`,
`tychonoff_hausdorff`). One change from the shapes above: the factors
are sets (`forall i, IsHSet (X i)`). `HasTrChoice 0 I` chooses only in
families of sets, and the limits of a filter in `X i` form a set only
when `X i` is one; for Hausdorff factors, `filter_lim_unique` gives
`~~ (x = y)`, a path under `ExcludedMiddle` only when `x = y` is a
proposition. `pi_lim_iff` needs only `IsPreFilter`, and neither it nor
`continuous_eval` uses `Univalence`.

**Checked against.** Badzioch's notes, pp. 104 and 108 (text; p. 104
rendered); nLab "Tychonoff theorem" (text); Gehrke and van Gool, p. 55
(LaTeX source and the rendered page); Munkres and Kelley (1950) not read;
the statements typechecked at `05b6a89`.

## Urysohn's lemma

**Statements.** Badzioch's notes:

- 9.12, p. 62: a space is normal (`T₄`) when it is `T₁` and disjoint
  closed sets have disjoint open neighbourhoods. 9.14, p. 62: every metric
  space is normal.
- 9.19, p. 64: in a metric space, disjoint closed `A`, `B` have a
  continuous `f : X → [0, 1]` with `A = f⁻¹(0)` and `B = f⁻¹(1)`; the
  function is `d(x, A) / (d(x, A) + d(x, B))` (proof of 9.14, p. 64).
- 10.1, p. 66 (Urysohn's lemma): in a normal space, disjoint closed `A`,
  `B` have a continuous `f : X → [0, 1]` with `A ⊆ f⁻¹(0)` and
  `B ⊆ f⁻¹(1)`. The proof builds opens `V_r` for the rationals of
  `[0, 1]` with the closure of `V_r` inside `V_{r'}` when `r < r'`
  (10.2 and the proof after it).
- 11.1, p. 71 (Tietze, bounded): a continuous `f : A → [a, b]` on a
  closed subspace of a normal space extends to `X → [a, b]`; the proof,
  p. 73, sums functions `g_n` with `|g_n| ≤ (1/3)(2/3)^(n-1)` built by
  Urysohn's lemma. 11.8, p. 73 (Tietze, unbounded): a continuous
  `f : A → R` extends to `X → R`, through a homeomorphism of `R` with
  `(-1, 1)`.

Munkres, sections 33 and 35, is the row's citation and was not read.

**Route.**

1. Distance to a subset in a metric space, by the completeness axiom, as
   `NearestExists.dist_inf` does for `inner_dist`; it is 1-Lipschitz, so
   continuous, and positive off a closed subset (under `ExcludedMiddle`).
2. The metric Urysohn function `d(x, A) / (d(x, A) + d(x, B))`; the
   denominator is positive because `A` and `B` are disjoint and closed.
   If `A` or `B` is empty, a constant serves; `ExcludedMiddle` decides
   which case holds.
3. Normal spaces (proposed shape) and the shrinking lemma: a closed `A`
   inside an open `U` has an open `V ⊇ A` and an open `W` disjoint from
   `V` that contains the complement of `U` (so the closure of `V` lies in
   `U`, without naming closures).
4. The dyadic family: level `n` holds opens `V_{k/2^n}`, `k ≤ 2^n`, and
   level `n+1` inserts one open between each two neighbours by step 3.
   One level is finitely many choices (Coq-HoTT's `finite_choice`), but
   each level depends on the last, so the levels are chosen by dependent
   choice over the type of levels (the Baire hint's class).
5. `f x` is the infimum of the dyadics `r` with `x ∈ V_r` (and `1` if
   none). The sets `{f < a}` and `{f > a}` are unions of `V_r` and of
   the `W`s, so open, and `f` is continuous.
6. Tietze: the bounded case iterates step 5 on the residual, with bounds
   `c/3` and `2c/3`, by dependent choice over `X -> R`; the partial sums
   converge uniformly (`GeometricSeries.GP_infinite`), and a uniform
   limit of continuous real functions on a space is continuous. The
   unbounded case composes with a homeomorphism of `R` onto `(-1, 1)` and
   corrects the extension where it reaches `±1`, as 11.8 does.

**Lemmas in build order.**

```coq
(* in a section over Funext, d : X -> X -> R, IsMetric d, local opens open_metric d
   and open_R *)
Lemma dist_set_inf `{ExcludedMiddle} (A : X -> HProp) (ne : merely {a : X & A a}) (x : X)
  : {rho : R & (0 ≤ rho) * (forall a, A a -> rho ≤ d x a)
               * (forall e, 0 < e -> merely {a : X & A a * (d x a < (rho + e)%hierarchy)})}.
Definition dist_set `{ExcludedMiddle} (A : X -> HProp) (ne : merely {a : X & A a}) (x : X) : R
  := (dist_set_inf A ne x).1.
Lemma dist_set_lipschitz `{ExcludedMiddle} (A : X -> HProp) (ne : merely {a : X & A a})
  (x y : X) : Rabs (dist_set A ne x - dist_set A ne y) ≤ d x y.
Lemma continuous_dist_set `{ExcludedMiddle} (A : X -> HProp) (ne : merely {a : X & A a})
  : IsContinuous (dist_set A ne).
Lemma dist_set_pos `{ExcludedMiddle} (A : X -> HProp) (ne : merely {a : X & A a})
  (cA : closed A) (x : X) (nx : ~ A x) : 0 < dist_set A ne x.
Lemma continuous_real_mult (f g : X -> R) (cf : IsContinuous f) (cg : IsContinuous g)
  : IsContinuous (fun x => (f x * g x)%hierarchy).
Lemma continuous_real_inv (f : X -> R) (cf : IsContinuous f) (hf : forall x, 0 < f x)
  : IsContinuous (fun x => / f x).
Theorem urysohn_metric `{ExcludedMiddle} (A B : X -> HProp) (cA : closed A) (cB : closed B)
  (disj : forall x, A x -> B x -> Empty)
  : {f : X -> R & IsContinuous f * (forall x, (0 ≤ f x) * (f x ≤ 1))
                  * (forall x, A x -> f x = 0) * (forall x, B x -> f x = 1)}.

(* proposed shape: normality stated through opens, so that the class needs no Funext *)
Class IsNormal (X : Type) `{Open X} :=
  normal_separate : forall P Q : X -> HProp, is_open P -> is_open Q -> (forall x, P x ⊔ Q x)
    -> merely {U : X -> HProp & {V : X -> HProp & is_open U * is_open V
         * (forall x, ~ P x -> U x) * (forall x, ~ Q x -> V x)
         * (forall x, U x -> V x -> Empty)}}.
Global Instance isnormal_metric `{Funext} `{ExcludedMiddle} {X : Type} (d : X -> X -> R)
  `{!IsMetric d} : @IsNormal X (open_metric d).
Definition dyadic_stage (Y : Type) : Type := nat -> Y -> HProp.

(* in a section over Univalence, ExcludedMiddle, IsTopology X, IsNormal X *)
Lemma normal_shrink (A U : X -> HProp) (cA : closed A) (oU : is_open U)
  (s : subset A U)
  : merely {V : X -> HProp & {W : X -> HProp & is_open V * is_open W * subset A V
       * (forall x, V x -> W x -> Empty) * (forall x, ~ U x -> W x)}}.
Theorem urysohn `{HasDependentChoice (nat * dyadic_stage X)}
  (A B : X -> HProp) (cA : closed A) (cB : closed B) (disj : forall x, A x -> B x -> Empty)
  : merely {f : X -> R & IsContinuous f * (forall x, (0 ≤ f x) * (f x ≤ 1))
                         * (forall x, A x -> f x = 0) * (forall x, B x -> f x = 1)}.

(* proposed shape: the subspace topology *)
Definition open_sub {X : Type} `{Open X} (A : X -> HProp) : Open {x : X & A x}
  := fun V => merely {U : X -> HProp & is_open U * forall p, V p <-> U p.1}.

(* same section *)
Lemma continuous_uniform_lim (fn : nat -> X -> R) (cf : forall n, IsContinuous (fn n))
  (f : X -> R)
  (h : forall e, 0 < e -> merely {N : nat & forall n x, (N <= n)%nat -> Rabs (fn n x - f x) < e})
  : IsContinuous f.
Lemma tietze_step `{HasDependentChoice (nat * dyadic_stage X)} (A : X -> HProp) (cA : closed A)
  (g : {x : X & A x} -> R) (cg : @IsContinuous _ R (open_sub A) _ g) (c : R) (hc : 0 < c)
  (hg : forall p, Rabs (g p) ≤ c)
  : merely {h : X -> R & IsContinuous h * (forall x, Rabs (h x) ≤ (c / 3)%hierarchy)
                         * (forall p, Rabs (g p - h p.1) ≤ (2 * c / 3)%hierarchy)}.
Theorem tietze_bounded `{HasDependentChoice (nat * dyadic_stage X)}
  `{HasDependentChoice (nat * (X -> R))} (A : X -> HProp) (cA : closed A)
  (f : {x : X & A x} -> R) (cf : @IsContinuous _ R (open_sub A) _ f)
  (hf : forall p, Rabs (f p) ≤ 1)
  : merely {g : X -> R & IsContinuous g * (forall x, Rabs (g x) ≤ 1) * (forall p, g p.1 = f p)}.
Theorem tietze `{HasDependentChoice (nat * dyadic_stage X)}
  `{HasDependentChoice (nat * (X -> R))} (A : X -> HProp) (cA : closed A)
  (f : {x : X & A x} -> R) (cf : @IsContinuous _ R (open_sub A) _ f)
  : merely {g : X -> R & IsContinuous g * (forall p, g p.1 = f p)}.
```

**Already in Quince.**

- `NearestExists.dist_inf` proves step 1 for the inner-product distance,
  with `resize_hprop` to apply the completeness axiom in any universe.
  Generalise it to any metric in `Topology/` and derive the Hilbert case,
  rather than prove a second copy.
- `RealContinuous.continuous_real_plus`, `_minus`, `_abs`, `_max`, `_min`,
  `_scal`, `_const`, `continuous_real_iff`, `open_lt`; there is no
  product or reciprocal yet, and `Analysis/Continuity.continuity_pt_mult`
  and `Analysis/Reciprocal.continuity_pt_inv` are the models (over `R`).
- `RealMetric.open_R`, `Metric.open_metric_iff`, `ishausdorff_metric`.
- `FunctionAlgebra.uniform_closure_closed` is about uniform closures of
  an algebra, not continuity; `Analysis/UniformConvergence.cvu_continuity`
  is the uniform-limit theorem on an interval of `R`. Neither is step 6's
  lemma on a general space.
- `GeometricSeries.GP_infinite`.
- `Combinatorics/FiniteDecidable`'s `finite_choice` for one dyadic level.

**Obstacles.**

- The row puts the normal case "under propositional resizing". Here
  `ExcludedMiddle` is taken instead: the complements and the infimum of
  step 5 need it, and with it `NearestExists.resize_hprop` resizes any
  proposition, so a separate `PropResizing` adds nothing. A batch that
  reuses `Interior` or `Hausdorff.opens_with`, which are stated under
  `PropResizing`, may take both, as general topology (b)'s homeomorphism
  section does.
- Choice: step 4 and step 6 make a sequence of choices each depending on
  the previous one, so they take `HasDependentChoice`. The proposed
  hypotheses sit at `nat * dyadic_stage X` and `nat * (X -> R)`, types in
  a universe above `X`. Whether ZF proves Urysohn's lemma without
  dependent choice was not checked; the remark in
  `literature/choice-principles.md` ("chooses an open set for each dyadic
  rational") agrees that choices are made.
- `IsNormal` is stated through two opens covering the space, because
  `closed` needs `Funext`. It omits Badzioch's `T₁`, which Urysohn's
  lemma does not use; name it accordingly if `T₁` is added later.
- Numerals: `3` is available in `hierarchy_scope`; `(c / 3)%hierarchy`
  needs the scope annotation where `type_scope` is open, since `+` and
  `*` then read as type formers.
- There is no subspace topology yet; `open_sub` is the proposed one, and
  it should get its `IsTopology` instance in `Topology/` before Tietze.

**Split.** (a) steps 1–2, the metric case, in `Topology/MetricUrysohn`;
(b) steps 3–5, Urysohn's lemma for normal spaces, after the Baire node
lands `HasDependentChoice`; (c) step 6, Tietze, with the subspace
topology and the uniform-limit lemma. Each is one batch.

**Checked against.** Badzioch's notes, pp. 62, 64, 66, 71 and 73, the
text and the rendered pages; Munkres not read; the choice analysis is
this hint's; the statements typechecked at `05b6a89`.

**Landed (a), 2026-10-24.** `Topology/RealContinuousMult`
(`continuous_real_comp`, `_sq`, `_mult`, `_inv`, `_div`, by composing
with maps of `R`, so no two-variable continuity), `DistSet` (step 1:
`dist_set_inf`, `dist_set`, `dist_set_lipschitz`, `continuous_dist_set`,
`dist_set_pos`, `dist_set_zero_iff`, `dist_set_point`; `resize_hprop`
moved here, `NearestExists.dist_inf` its inner-product case), and
`MetricUrysohn` (step 2: `dist_or_one`, the distance or `1` for an
empty subset, so no case split; `urysohn_metric` with Badzioch's
`A = f⁻¹(0)` and `B = f⁻¹(1)`, not only inclusions). Its statement
differs from the shape above in the two `iff`s.
The notes' URL is the author's course page at the `nsm.buffalo.edu`
host (`~badzioch/MTH427/_static/mth427_notes.pdf`); the `acsu` host
returns an HTML page. The map row is split into (a), (b) and Tietze.

**Landed (b), 2026-10-24.** `Topology/Normal` (`IsNormal` in the shape
above; `separates W P Q`, an open `W` disjoint from `P` containing the
complement of `Q`; `separates_subset`, `_top`, `_mono`;
`normal_interpolate`, which replaces `normal_shrink` and needs no
closures; `normal_start`; `isnormal_metric`), `Topology/Dyadic`
(`dyadic k n = INR k * half_pow n`, `dyadic_above`, `interleave`),
`Topology/UrysohnStages` (`choice_below`, finite choice below a bound by
induction, in place of `finite_choice`; `dyadic_stage X`, a pair of
families, the opens and the opens separating each from the next, so
that `{f > a}` is a union over `nat * nat` rather than over opens, which
would need an index one universe up; `dyadic_stage_next` by
`interleave`; `dyadic_stage_sequence` by `dependent_choice_staged`) and
`Topology/Urysohn` (`continuous_of_level_sets` for real functions on any
space; `dyadic_inf`, the infimum by `completeness` and `resize_hprop` as
in `DistSet`; `urysohn` with the statement above, the hypothesis at
`nat * dyadic_stage X`). Every open above
`2^n` is the whole space, so `f ≤ 1` without a case split. The notes
were fetched from the `www.nsm.buffalo.edu` host; `nsm.buffalo.edu`
without `www` did not resolve this session.

**Landed Tietze (a), 2026-10-24.** The map row is split into (a),
bounded, and (b), unbounded (11.8). `Topology/Subspace` defines
`open_sub` through neighbourhoods, not as the shape above: the trace
form `merely {U & ...}` needs a choice of `U` for each member of a
union, or a union indexed by the opens of `X`, one universe up.
`closed_of_closed_sub` takes `PropResizing` for
`Interior.open_of_neighborhood`. `Topology/RealSpace` has the level-set
criterion (moved from `Urysohn`), sums, negatives, multiples and
`continuous_uniform_lim` with one `n` for each `e`. `TietzeStep` has
`tietze_step` with the statement above; `Tietze` has `tietze_bounded`
with the statement above plus `PropResizing`. The partial sums, not the
steps, are the chosen sequence. Left for (b): products of continuous
real functions on any space (composition with maps of `R`, as
`RealContinuousMult` does on a metric space, now that `RealSpace` has
sums), and the homeomorphism `t ↦ t / (1 + |t|)` of `R` with `(-1, 1)`.

**Landed Tietze (b), 2026-10-24.** `Topology/RealSpaceMult` has
`continuous_space_comp`: a continuous `f : X -> R` composed with a map
of `R` continuous at each value of `f` (`continuity_pt`), the preimage
being a union over `R * R` of level-set intervals; then `_abs`, `_sq`,
`_mult` (polarization), `_inv` and `_div`. `TietzeUnbounded` fixes the
homeomorphism as `squash t = t / (1 + |t|)` with `unsquash s = s / (1 -
|s|)` (`unsquash_squash`); `tietze_open_interval` is 11.8's first
paragraph, with `B = {1 ≤ |g1|}`, and `tietze` has (a)'s hypotheses.
`IsTopology R` is not a global instance: a section that needs it
declares `istopology_metric Rdist` locally.

## Stone's representation theorem

**Statements.** Gehrke and van Gool, arXiv:2203.03286v5:

- Lemma 3.9, p. 54: a subset `F` of a lattice is a prime filter exactly
  when its characteristic function `L → 2` is a lattice homomorphism.
- Theorem 3.10 (Stone's prime filter-ideal theorem), p. 54: in a
  distributive lattice, a filter disjoint from an ideal extends to a
  prime filter disjoint from it; the proof uses Zorn's lemma.
- Definition 3.40, p. 73: the dual space of a Boolean algebra is the set
  of its ultrafilters, topologised by the sets `â = {x | a ∈ F_x}`.
- Corollary 3.41, p. 73: `a ↦ â` is an embedding of Boolean algebras
  onto the clopen subsets of the dual space; every Boolean algebra is
  isomorphic to the algebra of clopens of its dual space.
- Definition 3.38 and Proposition 3.13, pp. 72 and 59: the dual space is
  compact (through Theorem 3.10) and totally disconnected (text only,
  not rendered).

Johnstone, *Stone Spaces*, chapter II, is the row's citation and was not
read.

**Route.**

1. Points of the Stone space are bounded-lattice homomorphisms `B → Bool`
   (Lemma 3.9 makes them the prime filters), and the basic opens are the
   `â`. They form a base, since `â ∩ b̂` is the basic open of `a ⊓ b`.
2. `a ↦ â` preserves meets, joins, top, bottom and complements: a
   homomorphism into `Bool` sends `compl a` to `negb`.
3. Hausdorff without choice: two distinct homomorphisms differ at some
   `a`, and `â` and the basic open of `compl a` separate them. Every
   basic open is closed, its complement being the basic open of the
   complement.
4. The Boolean prime ideal theorem as a hypothesis class over the algebra
   (proposed shape), in the form used: a family whose finite meets are
   all nonzero is sent to `true` by some homomorphism into `Bool`.
5. Injectivity: if `a ≠ b`, one of `a ⊓ compl b` and `b ⊓ compl a` is
   nonzero (`ExcludedMiddle`), and step 4 gives a point in one basic open
   and not the other.
6. Compactness: a cover by basic opens `â_i` with no finite subcover
   makes the complements `compl a_i` a family with nonzero finite meets;
   a point sending them all to `true` lies in no `â_i`. Covers by
   arbitrary opens reduce to basic ones through the base. This avoids
   the Alexander subbase theorem that Proposition 3.13 uses.
7. Clopens are basic: a clopen is a union of basic opens and, being
   closed in a compact space, compact, so a finite union, which is the
   basic open of a finite join.
8. The bridge to Tychonoff (b): under `ExcludedMiddle` the subsets of a
   type form a Boolean algebra, and its prime ideal theorem gives the
   ultrafilter principle for the type.

**Lemmas in build order.**

```coq
(* proposed shapes *)
Class IsBoundedLatticeHom {A B : Type} `{Meet A, Join A, Top A, Bot A}
  `{Meet B, Join B, Top B, Bot B} (f : A -> B) := {
  hom_meet : forall x y, f (x ⊓ y) = f x ⊓ f y ;
  hom_join : forall x y, f (x ⊔ y) = f x ⊔ f y ;
  hom_top : f ⊤ = ⊤ ;
  hom_bot : f ⊥ = ⊥ }.
Fixpoint list_meet {B I : Type} `{Meet B, Top B} (c : I -> B) (l : list I) : B
  := match l with
     | nil => ⊤
     | i :: l => c i ⊓ list_meet c l
     end.
Class HasPrimeFilters (B : Type) `{Meet B, Join B, Top B, Bot B} :=
  prime_filter_above : forall (I : Type) (c : I -> B), (forall l : list I, list_meet c l <> ⊥)
    -> merely {h : B -> Bool & (IsBoundedLatticeHom h * forall i, h (c i) = true)%type}.

(* in a section over B : Type, IsBooleanAlgebra B *)
Definition stone_space : Type := {h : B -> Bool & IsBoundedLatticeHom h}.
Definition stone_basic (a : B) : stone_space -> HProp
  := fun p => Build_HProp (p.1 a = true).
Global Instance isbase_stone_basic : IsBase stone_basic.
(* local Open stone_space := open_base stone_basic *)
Lemma stone_hom_compl (p : stone_space) (a : B) : p.1 (compl a) = negb (p.1 a).
Lemma stone_basic_meet (a b : B) (p : stone_space)
  : stone_basic (a ⊓ b) p <-> (stone_basic a p * stone_basic b p)%type.
Lemma stone_basic_join (a b : B) (p : stone_space)
  : stone_basic (a ⊔ b) p <-> merely (stone_basic a p + stone_basic b p)%type.
Lemma stone_basic_compl `{Funext} (a : B) (p : stone_space)
  : stone_basic (compl a) p <-> ~ stone_basic a p.
Lemma closed_stone_basic `{Funext} (a : B) : closed (stone_basic a).
Global Instance ishausdorff_stone : IsHausdorff stone_space.

(* with HasPrimeFilters B *)
Lemma stone_separate (a : B) (ne : a <> ⊥) : merely {p : stone_space & stone_basic a p}.
Theorem stone_injective `{ExcludedMiddle} `{Funext} (a b : B)
  (e : forall p, stone_basic a p <-> stone_basic b p) : a = b.
Theorem compact_stone `{ExcludedMiddle} `{Funext} : IsCompact (⊤ : stone_space -> HProp).
Theorem stone_clopen `{ExcludedMiddle} `{Univalence} (U : stone_space -> HProp)
  (oU : is_open U) (cU : closed U)
  : merely {a : B & forall p, U p <-> stone_basic a p}.

(* the bridge to Tychonoff (b), with its IsUltrafilter and HasUltrafilters *)
Global Instance isbooleanalgebra_subset `{ExcludedMiddle} `{Univalence} (X : Type)
  : IsBooleanAlgebra (X -> HProp).
Lemma hasultrafilters_of_primefilters `{ExcludedMiddle} `{Univalence} (X : Type)
  `{!HasPrimeFilters (X -> HProp)} : HasUltrafilters X.
```

**Already in Quince.**

- `Hierarchy/BooleanAlgebra`: `IsBooleanAlgebra`, `compl`, `join_compl`,
  `meet_compl`, `compl_compl`, `isbooleanalgebra_bool`;
  `Hierarchy/DistributiveLattice`, `BoundedLattice`, `Complement`, and the
  `Bool` instances (`meet_bool` is `andb`, `join_bool` is `orb`).
- `HPropLattice.isboundedlattice_hprop` (bounded lattice on `HProp`);
  `Subsets` has only the operations on `X -> HProp`, no lattice
  instances, so step 8 builds them.
- `Base.IsBase`, `open_base`; `Compact.IsCompact`; `FilterLimit.IsHausdorff`;
  `Hausdorff.compact_closed_hausdorff` (step 7, under `PropResizing`;
  with the base of clopens, step 7 can avoid it by covering the
  complement directly).
- No lattice homomorphisms exist (`grep` for `Hom` classes finds only
  algebraic ones: `IsRingHom`, `IsGroupHom`, `IsModuleHom`,
  `IsMonoidHom`).

**Obstacles.**

- `HasPrimeFilters` is a new hypothesis class. Section 27's
  Hahn–Banach (b) takes the Boolean prime ideal theorem too, so the
  class should be defined once, where both can import it.
- The family form of step 4 quantifies over an index type in the class;
  check that it can be instantiated at the index types steps 6 and 8 use
  (a cover's index; the subsets of a filter).
- The equality `â = b̂` of subsets needs `Univalence`; the statements use
  pointwise `<->` to keep `Funext` enough where possible.
- `+` and `*` between types need `%type` in `hierarchy_scope`
  (`Mult Type` was searched for otherwise).

**Split.** (a) steps 1–3 and the class of step 4, no choice; (b) steps
5–7, the representation; (c) step 8, the bridge, which Tychonoff (b)'s
Hausdorff case can use. Each is one batch.

**Checked against.** Gehrke and van Gool, arXiv:2203.03286v5, pp. 54, 55
and 73, the LaTeX source and the rendered pages; Definition 3.38 and
Proposition 3.13 in the extracted text only; nLab "prime ideal theorem"
(text); Johnstone not read; the statements typechecked at `05b6a89`.

**Landed Stone (a), 2026-10-24.** Steps 1–6. `Hierarchy/LatticeHom`
has `IsBoundedLatticeHom` (fields `latticehom_meet`, `_join`, `_top`,
`_bot`), `latticehom_compl`, `latticehom_compl_bool`, the general
`list_meet` (CompactProductTop's meets of subsets are now its instance
at `X -> HProp`), `latticehom_list_meet_true` and `_false`, and
`HasPrimeFilters` in the shape above. `Topology/Stone` has
`stone_space`, `stone_basic`, the instances `open_stone`,
`isboundedlatticehom_stone`, `isbase_stone_basic`, `istopology_stone`,
`ishausdorff_stone` (under `ExcludedMiddle`), and `stone_compl`,
`stone_basic_compl`, `closed_stone_basic`, `path_stone`,
`stone_separate`, `stone_le`, `stone_injective`, `compact_stone`. The
row's (b) is step 7, clopens are basic: with `compact_stone`, a clopen
`U` is covered by the basic opens inside it and those inside its
complement, and finitely many suffice; the join of the finitely many
inside `U` has `U` as its basic open. Then step 8. The index type of
`HasPrimeFilters` instantiated at a cover's refinement
(`{i : I & {a : A & subset (stone_basic a) (U i)}}`) without universe
trouble.

**Landed Stone (b), 2026-10-24.** Steps 7 and 8. `Hierarchy/LatticeHom`
has the general `list_join` (Topology/Ultrafilter's joins of subsets are
now its instance), `latticehom_list_join_intro` and `_true`.
`Topology/StoneClopen` has `stone_basic_join`, `stone_basic_list_join`,
`stone_clopen` (`ExcludedMiddle`, `Funext`), `stone_clopens`,
`stone_clopen_of` and `isequiv_stone_clopen_of` (`Univalence`);
`Topology/PrimeUltrafilter` has `isbooleanalgebra_subset`,
`filter_list_meet` and the instance `hasultrafilters_of_primefilters`. Step 7 covers the space by the basic
opens inside `U` and those inside its complement, as the obstacle above
suggests, so `Hausdorff.compact_closed_hausdorff` and `PropResizing` are
not needed. The index type `{P : X -> HProp & F P}` of a filter's
members instantiated `HasPrimeFilters (X -> HProp)` without universe
trouble. The clopens carry no Boolean algebra instance; the equivalence
and the three preservation lemmas stand for it.
