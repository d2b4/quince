# Hints: 12. Topology and metric spaces

Hints for the absent original nodes of section 12 of the [concept
map](../concept-map/12-topology.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs `Admitted`
unless a proof is shown, against Quince `f34319d0`.

The rows follow Badzioch, MTH 427/527 lecture notes, version 2018.08.07
(printed page = PDF page).

## Urysohn's lemma (b2)

This row takes the short form of the short hint. Badzioch's own proof of
Lemma 10.2 (pp. 66–67) is complete, one page long, and a session can
follow it. Two changes are needed for Quince: a replacement for
closures, and a way to index the family by the rationals.

**Statements.** Badzioch, MTH 427/527 notes (2018-08-07):

- (F1) Lemma 10.2, statement p. 66, proof p. 67. Let `X` be a
  topological space. For each `r ∈ [0, 1] ∩ Q`, let `V_r ⊆ X` be open,
  with `cl V_r ⊆ V_r'` when `r < r'`. Then there is a continuous
  `f : X → [0, 1]` with `f(x) ≤ r` for `x ∈ V_r` and `f(x) = 1` for
  `x ∉ V_1`.
- The proof defines `f(x) = 1` off `V_1` and `f(x) = inf{r | x ∈ V_r}`
  on `V_1` (p. 67). It then shows that `f⁻¹([0, a)) = ⋃_{r<a} V_r` and
  `f⁻¹((a, 1]) = ⋃_{r>a} (X ∖ cl V_r)` for `a ∈ [0, 1]` (p. 67).

**Restated for Quince.** These forms depart from the source on
purpose:

- Quince has no closure operator (`Topology/Normal` says so). It states
  `cl P ⊆ Q` as an open separating `P` from `Q` (`separates W P Q`:
  `W` is open, misses `P`, and contains every point outside `Q`). For
  Lemma 10.2, take `W r` to stand for `X ∖ cl V_r`. One open `W r` then
  separates `V_r` from every `V_r'` with `r' > r`, which is Badzioch's
  hypothesis. Give `W` as data, not as `merely {W & ...}`. An index
  type that contains opens `W : X -> HProp` lies one universe up, and
  `open_of_cover` refused it: a scratch file met "universe
  inconsistency" on exactly that cover (`pitfalls.md`, Universes:
  diagnosis and sections, "Particular statements").
- `f` is a real function with `0 ≤ f ≤ 1`, as in `Topology/Urysohn`.
- The rationals of `[0, 1]` are the reals `k / (m + 1)` with
  `k ≤ m + 1` (`unit_rational`). Quince's `Numbers/OfQ` maps `Q` into
  ordered fields, but Topology's real numbers are the axiomatic `R`
  of `Reals/Axioms`; the predicate avoids that bridge.
- (F2) is proved through the general form (F1'), for any index set
  `D ⊆ [0, 1]` that contains 1 and is dense in `[0, 1]`. Countability
  plays no part in Lemma 10.2: it enters only in the proof of 10.1
  (p. 68).

```coq
Definition unit_rational (r : R) : HProp
  := Build_HProp (merely {km : nat * nat & ((fst km <= S (snd km))%nat
                                             * (r = INR (fst km) / INR (S (snd km))))%type}).

(* Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsTopology X};
   #[local] Existing Instance open_R. *)
(* (F1') *)
Theorem urysohn_family (D : R -> HProp)
  (hD01 : forall r, D r -> ((0 ≤ r) * (r ≤ 1))%type) (hD1 : D 1)
  (hdense : forall a b, 0 ≤ a -> a < b -> b ≤ 1 -> merely {r : R & D r * (a < r) * (r < b)}%type)
  (V W : R -> X -> HProp) (oV : forall r, D r -> is_open (V r))
  (sep : forall r r', D r -> D r' -> r < r' -> separates (W r) (V r) (V r'))
  : merely {f : X -> R & IsContinuous f * (forall x, (0 ≤ f x) * (f x ≤ 1))
                         * (forall r x, D r -> V r x -> f x ≤ r)
                         * (forall x, ~ V 1 x -> f x = 1)}%type.
(* (F2), Badzioch's Lemma 10.2 *)
Theorem urysohn_rational_family (V W : R -> X -> HProp)
  (oV : forall r, unit_rational r -> is_open (V r))
  (sep : forall r r', unit_rational r -> unit_rational r' -> r < r'
                      -> separates (W r) (V r) (V r'))
  : merely {f : X -> R & IsContinuous f * (forall x, (0 ≤ f x) * (f x ≤ 1))
                         * (forall r x, unit_rational r -> V r x -> f x ≤ r)
                         * (forall x, ~ V 1 x -> f x = 1)}%type.
```

**Route.** It follows Badzioch's proof, with these Quince steps:

1. Define `f x` as the infimum of `J` over `{r : R & D r * V r x} + Unit`,
   with `J (inl r) = r` and `J (inr tt) = 1`. Use `DistSet.fun_inf`:
   `inr tt` inhabits the type and 0 is a lower bound. Adding 1 to the
   set replaces Badzioch's case split on `x ∈ V_1`, which would need
   `ExcludedMiddle` at every point.
2. (L1) Nesting: `V r ⊆ V r'` for `r < r'` in `D`, by
   `separates_subset`. This one is proved in a scratch file:
   ```coq
   Lemma urysohn_family_mono (D : R -> HProp) (V W : R -> X -> HProp)
     (sep : forall r r', D r -> D r' -> r < r' -> separates (W r) (V r) (V r'))
     (r r' : R) (hr : D r) (hr' : D r') (l : r < r') (x : X) (v : V r x)
     : V r' x.
   Proof. exact (separates_subset _ _ _ (sep r r' hr hr' l) x v). Qed.
   ```
3. Show that `f ≤ r` on `V r`, and `0 ≤ f ≤ 1`. Off `V 1`, every
   `r ∈ D` with `x ∈ V r` has `r ≥ 1`: if `r < 1`, then step 2 would
   put `x` in `V 1`. So `f x = 1` there.
4. `{f < a}`. For `a > 1`, this is the whole space; use `open_ext` with
   `open_top`, as `Urysohn.open_dyadic_inf_gt` does for `a < 0`. For
   `a ≤ 1`, it is the union of the `V r` with `r ∈ D` and `r < a`. The
   approximation from `fun_inf` cannot land on `inr tt`, since
   `1 < a` is false.
5. `{a < f}`. For `a < 0`, this is the whole space; for `a ≥ 1`, it is
   empty. For `0 ≤ a < 1`, it is the union of the `W r` with `r ∈ D`
   and `a < r < 1`. Each such `W r` is open by `sep r 1`. On `W r`,
   `f ≥ r`: a point of `V s` with `s < r` would lie in `V r` (step 2),
   which `W r` misses. Conversely, if `a < f x`, apply `hdense` twice
   to get `a < r < r' < f x`. Then `x ∉ V r'`, so `x ∈ W r`. The
   cover's index `{r : R & D r * (a < r)}` is small, as the scratch
   lemma shows:
   ```coq
   Lemma urysohn_family_gt_open (D : R -> HProp) (W : R -> X -> HProp) (a : R) (g : X -> R)
     (oW : forall r, D r -> a < r -> is_open (W r))
     (sW : forall r x, D r -> a < r -> W r x -> a < g x)
     (c : forall x, a < g x -> merely {r : R & D r * (a < r) * W r x}%type)
     : is_open (fun x => Build_HProp (a < g x)).
   Proof.
     refine (open_of_cover _ (fun i : {r : R & D r * (a < r)}%type => W i.1) _ _ _).
     - intros [r [hr l]]. exact (oW r hr l).
     - intros [r [hr l]] x w. exact (sW r x hr l w).
     - intros x l. pose proof (c x l) as h. strip_truncations. destruct h as [r [[hr l'] w]].
       exact (tr ((r; (hr, l')); w)).
   Qed.
   ```
   In the theorem, add `r < 1` to the index, so that `oW` comes from
   `sep r 1`.
6. Continuity by `RealSpace.continuous_of_level_sets`.
7. (F2) from (F1') at `D = unit_rational`. That a `unit_rational` lies
   in `[0, 1]` takes a short computation; `unit_rational 1` holds at
   `k = 1, m = 0`. For density, take a dyadic from `Dyadic.dyadic_above`
   between `a` and `b`, written as `k / (2ⁿ - 1 + 1)`. This needs
   `dyadic k n = INR k / INR (S (2ⁿ - 1))`, a numeral identity over
   `nat_pow`.

**Already in Quince.** `Topology/Normal`: `separates`,
`separates_subset`. `Topology/DistSet`: `fun_inf` (under
`ExcludedMiddle`). `Topology/Space`: `open_of_cover`, `open_ext`.
`Topology/RealSpace`: `continuous_of_level_sets`. `Topology/Dyadic`:
`dyadic`, `dyadic_above`. `Topology/Urysohn` proves the same lemma for
its dyadic stages (`dyadic_inf`, `open_dyadic_inf_lt`,
`open_dyadic_inf_gt`, `continuous_dyadic_inf`). Steps 3–5 follow those
proofs closely. `urysohn` could be re-derived from (F1') at the dyadic
`D`, but the row does not ask for that.

**Obstacles.** `ExcludedMiddle` enters through `fun_inf` and
`separates_subset`, as it does in `Topology/Urysohn`. The universe
problem with a cover indexed by opens is the reason to take `W` as
data (see "Restated for Quince").

**Split.** One session: (b2) is one file, `Topology/UrysohnFamily`,
holding `unit_rational`, (L1), (F1') and (F2).

**Faults in the source.** In the proof of Theorem 10.1 (p. 68, not
Lemma 10.2), the first step sets `V_{r₁} = X ∖ B`, takes an open `V`
with `A ⊆ V` and `V̄ ⊆ V_{r₀}`, and then defines `V_{r₁} = V`. The
last two subscripts are swapped: it should be `V̄ ⊆ V_{r₁}` and
`V_{r₀} = V`. Checked on the rendered p. 68, with `r₀ = 0` and
`r₁ = 1` as the notes fix them on the same page. I found no fault in
Lemma 10.2. One step is implicit there: the inference from `x ∉ V̄_r`
to `f(x) ≥ r` (p. 67) uses the nesting of step 2.

**Checked against.** Badzioch, MTH 427/527 lecture notes, 2018.08.07, pp.
66–68 (rendered pages). The Quince declarations named were found by `git
grep` at `5b0ed38c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.
