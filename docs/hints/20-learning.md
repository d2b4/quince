# Hints: 20. Statistical learning theory

Hints for the absent original nodes of section 20 of the
[concept map](../concept-map/20-learning.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`.

`Learning/` has no row in the layer table of
[standards/imports-and-layers.md](../standards/imports-and-layers.md);
the first batch adds one. The hints below import `Hierarchy/`,
`Combinatorics/`, `Reals/`, `Analysis/`, `Algebra/`, `LinearAlgebra/`,
`Measure/` and `Probability/`; PAC-Bayes also wants `Optimization/`
(Jensen). `Learning/` does not import the share-alike `StatsBook/`
(the owner's decision, 2026-10-22), so PAC-Bayes defines its own
divergence in `Probability/`. Several nodes share proposed shapes. PAC learning (a)
introduces the sample (`IndependentSeq`, `IdenticalLaws`), VC
dimension (a) introduces `finite_bool`, and VC dimension (b)
introduces the sign space (`sign_space`, `signed_sum`). Later hints
repeat them only in their scratch files.

## PAC learning (a)

**Landed, 2026-10-31.** `Probability/IndependentSample` has
`IndependentSeq`, `IdenticalLaws`, `independent_seq_map`,
`independent_seq_real` (the hint's `independent_seq_compose`) and
`prob_sample_all`, and since (b) `expectation_identical`. `Learning/FiniteRealizable` has the shapes below, without the
`0 ≤ eps` hypotheses, plus `prob_consistent_realizable` and
`erm_realizable`, Corollary 2.3 for an ERM rule `erm : X -> nat` that is
consistent whenever some hypothesis is. `consistent` uses `sel_inter`.
On the reals, `Rle_lt_dec` decides `x ≤ y` or `y < x`; `not_lt_le_flip`
finds no `IsFullPseudoOrder R` instance.

**Statements.** Shalev-Shwartz and Ben-David, *Understanding Machine
Learning* (Cambridge University Press, 2014), read in the authors'
online copy (its page numbers differ from print, its section numbers
do not), section 2.3.1, pp. 38–41:

- Definition 2.1 (realizability): some `h* ∈ H` has `L_(D,f)(h*) = 0`.
- Corollary 2.3, p. 40–41: for finite `H`, `δ ∈ (0, 1)`, `ε > 0` and
  `m ≥ log(|H|/δ) / ε`, for every labelling `f` and distribution `D`
  under realizability, with probability at least `1 - δ` over an i.i.d.
  sample of size `m`, every ERM hypothesis has `L_(D,f)(h_S) ≤ ε`.
- The proof, pp. 39–40: the failure event lies in the union over bad
  hypotheses of `{L_S(h) = 0}`; each has probability
  `(1 - L(h))^m ≤ (1 - ε)^m ≤ e^{-εm}`; the union bound gives
  `|H| e^{-εm}`.

**Route.**

1. A sample is a sequence `z : nat -> X -> Z` of random elements of a
   measurable space `Z` (instances and labels together), mutually
   independent in the sense of `Independence.MutuallyIndependent` on
   preimages of measurable sets, with equal laws. This generalises
   `IndependentRVSeq` from `Z = R`; composing with measurable
   `g k : Z -> R` gives back an `IndependentRVSeq`.
2. Hypotheses `0, ..., n` are given by their error sets
   `err i ⊆ Z` (where `h_i` mislabels), so `L(h_i) = P(z₀ ∈ err i)`.
   Consistency with the first `m` points is the all-true selection
   `sel_inter` of the complements' preimages.
3. Independence turns its probability into `Π (1 - L(h_i))`, and
   `prod_one_minus_le_exp` gives `e^{-m L(h_i)}`.
4. A misleading event for `i` is "`ε < L(h_i)` and consistent"; under
   `ExcludedMiddle` the constant proposition makes it measurable, with
   probability at most `e^{-mε}`.
5. The exceptional set `B` is `union_upto` of the misleading events, and
   `prob_union_upto_le` bounds it by `(n + 1) e^{-mε}`. Off `B` every
   consistent hypothesis has risk at most `ε`. Stating the theorem this
   way avoids proving the ERM map measurable, the issue Tassarotti et al.
   discuss. Realizability makes an ERM output consistent
   almost surely, which is what the corollary uses.
6. Solve `(n + 1) e^{-mε} ≤ δ` for `m` with `exp_ln`.

**Lemmas in build order.**

```coq
(* proposed shapes, in a new Probability/ file since they generalise
   IndependentRVSeq *)
Definition IndependentSeq {X Z : Type} `{Measurable Z} (P : (X -> HProp) -> R)
  (z : nat -> X -> Z) : Type
  := forall A : nat -> Z -> HProp, (forall k, is_measurable (A k))
     -> MutuallyIndependent P (fun k => preimage (z k) (A k)).
Definition IdenticalLaws {X Z : Type} `{Measurable Z} (P : (X -> HProp) -> R)
  (z : nat -> X -> Z) : Type
  := forall (k : nat) (V : Z -> HProp), is_measurable V
     -> P (preimage (z k) V) = P (preimage (z 0%nat) V).

(* in a section over P, IsProbabilityMeasure P, z measurable,
   hi : IndependentSeq P z, hl : IdenticalLaws P z *)
Lemma independent_seq_compose (g : nat -> Z -> R) (hg : forall k, IsMeasurableMap (g k))
  : IndependentRVSeq P (fun k x => g k (z k x)).
Lemma expectation_identical (g : Z -> R) `{!IsMeasurableMap g} (k : nat)
  : expectation P (fun x => g (z k x)) = expectation P (fun x => g (z 0%nat x)).
Lemma prob_sel_inter_all (A : Z -> HProp) (mA : is_measurable A) (m : nat)
  : P (sel_inter (fun k => preimage (z k) A) (fun _ => true) m)
    = prod_range (fun _ => P (preimage (z 0%nat) A)) m.

(* err : nat -> Z -> HProp, each measurable *)
Definition true_risk (i : nat) : R := P (preimage (z 0%nat) (err i)).
Definition consistent (i m : nat) : X -> HProp
  := sel_inter (fun k => preimage (z k) (complement (err i))) (fun _ => true) m.
Lemma measurable_consistent (i m : nat) : is_measurable (consistent i m).
Lemma prob_consistent_le (i m : nat) : P (consistent i m) ≤ exp (- (INR m * true_risk i)).
Definition misleading (eps : R) (i m : nat) : X -> HProp
  := fun x => Build_HProp (eps < true_risk i) ⊓ consistent i m x.
Lemma prob_misleading_le (eps : R) (he : 0 ≤ eps) (i m : nat)
  : P (misleading eps i m) ≤ exp (- (INR m * eps)).
Theorem realizable_finite (n m : nat) (eps : R) (he : 0 ≤ eps)
  : {B : X -> HProp & prod (is_measurable B)
      (prod (P B ≤ INR (S n) * exp (- (INR m * eps)))
        (forall (x : X) (i : nat), (i <= n)%nat -> ~ B x -> consistent i m x
         -> true_risk i ≤ eps))}.
Corollary realizable_sample_complexity (n m : nat) (eps delta : R) (he : 0 < eps)
  (hd : 0 < delta) (hm : ln (INR (S n) / delta) / eps ≤ INR m)
  : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
      (forall (x : X) (i : nat), (i <= n)%nat -> ~ B x -> consistent i m x
       -> true_risk i ≤ eps))}.
```

**Already in Quince.**

- `Independence.MutuallyIndependent`, `IndependentRVSeq`, and
  `FiniteSelection.sel_inter`, `sel_prod` for step 3;
  `IndependentComplements.mutual_upto` already gives
  `P (inter_upto U n) = prod_upto (P ∘ U) n` for mutually independent
  events, so `prob_sel_inter_all` is that lemma plus the equal laws.
  Defining `consistent` with `inter_upto` instead of `sel_inter` may
  save the conversion its proof does.
- `Hoeffding.independent_seq_compose` is the real-valued case of
  `independent_seq_compose`; the general one is the same one-line proof.
- `Analysis/ProductDivergent.prod_one_minus_le_exp` (and
  `Analysis/Exp.one_minus_le_exp`) is step 3's inequality.
- `Subsets.union_upto`, `SigmaAlgebra.measurable_union_upto` and
  `UnionBound.prob_union_upto_le` are step 5.
- `Measure/ChangeOfVariables.integral_pushforward` gives
  `expectation_identical` from `IdenticalLaws`; `StrongLawIID`'s
  `law P (f k) = law P (f 0)` is the real-valued form of the same
  hypothesis.

**Obstacles.**

- `ExcludedMiddle` enters for measurability of the constant proposition
  in `misleading` and for complements, as everywhere in `Probability/`.
- `*` inside `{B : _ & ...}` reads as the ring's product in
  `hierarchy_scope`; write `prod`. `(i <= n)%nat` needs
  `Spaces.Nat.Core` imported, or it looks for `Le nat`.
- Neither the kernel nor Quince has independence for random elements of
  a general measurable space; `IndependentSeq` is new. It uses only
  `MutuallyIndependent`, not the generated σ-algebra, so
  `IndependentSelection`'s choice does not reach it.

**Split.** One batch: the sample file in `Probability/` and
`Learning/FiniteRealizable`. PAC learning (b) is small enough to share
the batch (see there).

**Checked against.** Shalev-Shwartz and Ben-David, authors' online
copy, pp. 38–41 (text, and the rendered p. 41); Tassarotti et al.,
CPP 2021, sections 3 and 8 (text), for why the exceptional-set form;
the statements typechecked at `05b6a89`.

## PAC learning (b)

**Landed, 2026-10-31.** `Learning/FiniteAgnostic` has `risk`,
`emp_sum`, `emp_risk`, `centred_sum_loss`,
`uniform_convergence_finite`, `erm_of_representative` (with `<` in
place of `≤` in its hypothesis), `agnostic_finite`, and Corollary 4.6's
two sample sizes, `uniform_convergence_sample_complexity` and
`agnostic_sample_complexity`. `expectation_identical` needed
`Measure/MeasureAgree.integral_agree`: `IdenticalLaws` speaks of
measurable sets only, while a measure here is a function on all sets,
so the two pushforwards are not equal as functions. Constants are
written `1 + 1`; `Rlt_0_2` discharges `field_paths` side conditions on
it, which `linarith` cannot read in their `Rplus R1 R1` form.

**Statements.** Shalev-Shwartz and Ben-David (2014), authors' online
copy, chapter 4:

- Definition 4.1, p. 54: `S` is `ε`-representative when
  `|L_S(h) - L_D(h)| ≤ ε` for every `h ∈ H`.
- Lemma 4.2, pp. 54–55: on an `ε/2`-representative sample every ERM
  output has `L_D(h_S) ≤ min_h L_D(h) + ε`.
- Corollary 4.6, p. 57: for finite `H` and a loss with values in
  `[0, 1]`, uniform convergence holds with
  `m_UC(ε, δ) ≤ ⌈log(2|H|/δ) / (2ε²)⌉`, and ERM learns agnostically
  with `m(ε, δ) ≤ ⌈2 log(2|H|/δ) / ε²⌉`. The proof is Hoeffding
  (Lemma 4.5) for each `h` and the union bound.

**Route.**

1. `Hoeffding.hoeffding_union` already is the union step: for
   `F i k x = loss i (z k x)` with `a = 0`, `b = 1`, the width is `m`,
   and at `t = m ε` the bound is `2 (n + 1) e^{-2 m ε²}`.
2. Rewrite `centred_sum` as `m (L_S - L_D)` by
   `expectation_identical` (each term has the mean of `z₀`).
3. Lemma 4.2 is deterministic: two triangle steps around the minimiser.
4. Combine at `ε/2`: off the exceptional set, the empirical minimiser
   over `0, ..., n` is within `ε` of every hypothesis.

**Lemmas in build order.**

```coq
(* section with the sample of (a), and
   loss : nat -> Z -> R measurable with 0 ≤ loss i w ≤ 1 *)
Definition risk (i : nat) : R := expectation P (fun x => loss i (z 0%nat x)).
Definition emp_sum (i m : nat) (x : X) : R := sum_range (fun k => loss i (z k x)) m.
Definition emp_risk (i m : nat) (x : X) : R := emp_sum i m x / INR m.
Lemma centred_sum_loss (i m : nat) (x : X)
  : centred_sum P (fun k x => loss i (z k x)) m x = emp_sum i m x - INR m * risk i.
Theorem uniform_convergence_finite (n m : nat) (hm : (0 < m)%nat) (eps : R) (he : 0 ≤ eps)
  : {B : X -> HProp & prod (is_measurable B)
      (prod (P B ≤ INR (S n) * (2 * exp (- (2 * (INR m * (eps * eps))))))
        (forall (x : X) (i : nat), (i <= n)%nat -> ~ B x
         -> Rabs (emp_risk i m x - risk i) < eps))}.
Lemma erm_of_representative (n : nat) (e r : nat -> R) (eps : R)
  (hrep : forall i, (i <= n)%nat -> Rabs (e i - r i) ≤ eps / 2)
  (j : nat) (hj : (j <= n)%nat) (hmin : forall i, (i <= n)%nat -> e j ≤ e i)
  : forall i, (i <= n)%nat -> r j ≤ r i + eps.
Theorem agnostic_finite (n m : nat) (hm : (0 < m)%nat) (eps : R) (he : 0 < eps)
  : {B : X -> HProp & prod (is_measurable B)
      (prod (P B ≤ INR (S n) * (2 * exp (- (INR m * (eps * eps)) / 2)))
        (forall (x : X) (j : nat), (j <= n)%nat -> ~ B x
         -> (forall i, (i <= n)%nat -> emp_risk j m x ≤ emp_risk i m x)
         -> forall i, (i <= n)%nat -> risk j ≤ risk i + eps))}.
```

**Already in Quince.**

- `Hoeffding.hoeffding_union`, `hoeffding_abs`, `centred_sum`,
  `hoeffding_width`: the whole probabilistic content. This node must
  not re-prove them.
- `MarkovIntegral.ge_event`, `SubGaussian.abs_ge_event` are the events
  `hoeffding_union` speaks of.
- `independent_seq_compose` and `expectation_identical` from (a).

**Obstacles.**

- `hoeffding_union` asks `0 < hoeffding_width`, so `0 < m`.
- The empirical risk divides by `INR m`; keep the theorem in terms of
  `emp_sum` where possible so `field_paths` side conditions stay few.

**Split.** One batch, and small: it fits in the same batch as (a), in
`Learning/FiniteAgnostic`.

**Checked against.** Shalev-Shwartz and Ben-David, authors' online
copy, pp. 54–57 (text, and the rendered p. 57); the statements
typechecked at `05b6a89`.

## VC dimension (a)

**Landed (a1), 2026-10-31.** The map row is split into (a1) and (a2).
(a1) is in three files: `Combinatorics/PatternCount` (`npatterns`,
`npatterns_le`, `npatterns_ext`, `npatterns_or_and`,
`npatterns_fcard`, `pattern_all`, `pattern_any` with their intro and
elim lemmas), `SubsetsBySize` (`size_is`, `size_le`, `count_size`,
`count_size_le`) and `Shattering` (`agree_on`, `agreeb`, `shatters`,
`shattersb`, `decidable_shatters`, `nshattered`, `pajor`,
`sauer_shelah`). Departures from the plan below:
- `npatterns m A` is a recursion on `m` through `fin_snoc` (last point
  `false`, then `true`), not `fcard`; `npatterns_fcard` proves them
  equal. The recursion makes `|A| = |Y0| + |Y1|` definitional up to
  `npatterns_or_and`, and lets the Examples compute.
- Shattering is decided by `shattersb`, a boolean search over all
  patterns, with `shattersb_shatters` and `shatters_shattersb`; so
  `decidable_shatters` needs only `Funext`, and `nshattered` needs no
  decidability hypothesis. `CompactClosure` was not needed.
- `size` is `FinSubsets.subset_size`. `count_size` counts the boolean
  test `size_is i`, not `fcard {B & size B = i}`.
- `sauer_shelah` has no `Decidable` argument.
- `finite_bool` already exists, in `FiniteSumTypes`; the obstacle
  below is wrong.

**Landed (a2), 2026-10-31.** `Learning/VcDimension` has `realised`,
`VCdimLe`, `GrowthLe` as in the shapes below, `shattered_realised_le`
(a shattered `B` re-indexed by `Fin |B|` through `merely_equiv_fin`)
and `growth_of_vcdim`. `Learning/SauerPolynomial` has
`sum_choose_le_pow`, proved by step 5 below, and `growth_of_vcdim_pow`,
the second bound of Lemma 6.10 for `0 < d <= m`.

**Statements.** Shalev-Shwartz and Ben-David (2014), authors' online
copy, chapter 6:

- Definition 6.2 (restriction `H_C`), Definition 6.3 (`H` shatters a
  finite `C` when `H_C` is all of `{0, 1}^C`), p. 69; Definition 6.5
  (VC dimension, the largest shattered size), p. 70.
- Definition 6.9, p. 74: the growth function
  `τ_H(m) = max_{|C| = m} |H_C|`.
- Lemma 6.10 (Sauer–Shelah–Perles), p. 74: if `VCdim(H) ≤ d` then
  `τ_H(m) ≤ Σ_{i=0}^{d} C(m, i)`, and `τ_H(m) ≤ (em/d)^d` when
  `m > d + 1`.
- The proof, pp. 74–75, goes through the stronger claim (6.3): for any
  `C`, `|H_C| ≤ |{B ⊆ C : H shatters B}|`, by induction on `|C|`,
  splitting `H_C` by the first point into `Y₀` and `Y₁`.
- Lemma A.5, p. 420: `Σ_{k=0}^{d} C(m, k) ≤ (em/d)^d` for positive
  `d ≤ m - 2`.

**Route.**

1. Work with patterns, not hypotheses: a set of labellings of `m`
   points is a decidable subset `A : (Fin m -> Bool) -> Bool`; a subset
   `B` of the points is also `Fin m -> Bool`. `A` shatters `B` when
   every labelling is matched on `B` by some member of `A`.
2. Claim (6.3) for `A`: induct on `m` through `Fin (S m) = Fin m + Unit`.
   Split `A` by the last point into the patterns of the rest that occur
   with at least one value there (`Y₀`) and with both (`Y₁`). Count
   `|A| = |Y₀| + |Y₁|`. Shattering by `Y₁` lifts to shattering with the
   last point added. Injections give the inequalities (the kernel's
   `leq_inj_finite`).
3. Subsets of size `i` of `Fin m` number `C(m, i)`: induct on `m`
   with Pascal's rule, which the kernel's `nat_choose` computes.
4. Sauer–Shelah: if every shattered `B` has size at most `d`, the
   shattered sets inject into subsets of size at most `d`.
5. The polynomial form. A route suggested here, not UML's induction:
   multiply by `(d/m)^d ≤ (d/m)^i` for `i ≤ d`, use the binomial
   theorem to get `(1 + d/m)^m`, and `1 + x ≤ e^x`. It needs only
   `1 ≤ d ≤ m`, not UML's `d ≤ m - 2`.
6. For a class `h : I -> D -> Bool`, the restriction to `c : Fin m -> D`
   is the set of realised labellings. `VCdimLe d` and `GrowthLe m t`
   are stated as bounds, so no maximum over all `C` is defined.

**Lemmas in build order.**

```coq
(* proposed: neither the kernel nor Quince has it *)
Global Instance finite_bool : Finite Bool.

(* in a section with Funext and m : nat *)
Definition agree_on (B u v : Fin m -> Bool) : Type := forall j, B j = true -> u j = v j.
Definition shatters (A : (Fin m -> Bool) -> Bool) (B : Fin m -> Bool) : Type
  := forall v : Fin m -> Bool, merely {u : Fin m -> Bool & ((A u = true) * agree_on B u v)%type}.
Global Instance ishprop_shatters (A : (Fin m -> Bool) -> Bool) (B : Fin m -> Bool)
  : IsHProp (shatters A B).
Definition size (B : Fin m -> Bool) : nat := fcard {j : Fin m & B j = true}.
Definition npatterns (A : (Fin m -> Bool) -> Bool) : nat
  := fcard {u : Fin m -> Bool & A u = true}.
(* given forall B, Decidable (shatters A B) *)
Definition nshattered : nat := fcard {B : Fin m -> Bool & shatters A B}.
Theorem pajor : (npatterns A <= nshattered)%nat.

Lemma count_size (m i : nat) `{Funext}
  : fcard {B : Fin m -> Bool & @size m B = i} = nat_choose m i.
Theorem sauer_shelah `{Funext} (m d : nat) (A : (Fin m -> Bool) -> Bool)
  `{forall B, Decidable (shatters A B)}
  (hd : forall B, shatters A B -> (size B <= d)%nat)
  : (npatterns A <= sum_range (fun i => nat_choose m i) (S d))%nat.
Lemma sum_choose_le_pow (m d : nat) (hd : (0 < d)%nat) (hm : (d <= m)%nat)
  : INR (sum_range (fun i => nat_choose m i) (S d)) ≤ pow (exp 1 * INR m / INR d) d.

(* a class h : I -> D -> Bool *)
Definition realised {m : nat} (c : Fin m -> D) (u : Fin m -> Bool) : Type
  := merely {i : I & forall j, h i (c j) = u j}.
Definition VCdimLe (d : nat) : Type
  := forall (m : nat) (c : Fin m -> D), (forall v : Fin m -> Bool, realised c v) -> (m <= d)%nat.
Definition GrowthLe (m t : nat) : Type
  := forall (c : Fin m -> D) (A : (Fin m -> Bool) -> Bool),
     (forall u, A u = true -> realised c u) -> (npatterns A <= t)%nat.
Theorem growth_of_vcdim `{forall m (A : (Fin m -> Bool) -> Bool) B, Decidable (shatters A B)}
  (d : nat) (hv : VCdimLe d) (m : nat)
  : GrowthLe m (sum_range (fun i => nat_choose m i) (S d)).
```

**Already in Quince.**

- The kernel's `Finite`, `fcard`, `finite_forall`, `finite_sigma`,
  `finite_detachable_subset`, `fcard_domain`, `leq_inj_finite` and
  `nat_choose` (all imported, not re-proved).
- `Combinatorics/Counting.fcard_subset_fin`, `fcard_sigma_fin`,
  `indicator`; `Combinatorics/Binomial.binomial_theorem`,
  `sum_choose_row`; `Combinatorics/KFiniteDecidable.decidable_sigma_fin`
  (decidable search over `Fin n`); `FiniteSumTypes.fsum_sum`, `fsum_prod`
  and `fsum_equiv` for splitting sums along `Fin (S m) = Fin m + Unit`.
- `Analysis/Exp.exp_tangent` at `0` gives `1 + x ≤ e^x`;
  `Reals/Pow.pow`.

**Obstacles.**

- No `Finite Bool` instance exists anywhere; add it in
  `Combinatorics/` (through `Bool ≃ Unit + Unit`), not in `Learning/`.
- Decidability of `shatters A B` is a hypothesis above. Constructively
  it is a `forall` over `Fin m -> Bool` of a search over the same type.
  That needs searching a finite type other than `Fin n`: section 4's
  compact types row, landed 2026-10-22 in `Combinatorics/CompactTypes`
  and `CompactClosure`, gives `issigmacompact_fin`, `issigmacompact_prod` and
  `ispicompact_issigmacompact` for an enumerated type, and
  `decidable_forall_finite` for a `Finite` one with a family of
  propositions. With `ExcludedMiddle` it is immediate. The same holds
  for `realised` in `growth_of_vcdim`. The combinatorial core can stay
  free of `ExcludedMiddle` through those.
- Counts are in `nat` with local `Plus nat`/`Zero nat` instances, as
  `Combinatorics/Counting` does; numerals above `4` are unavailable in
  `hierarchy_scope` (`pitfalls.md`, Notations).
- `exp 1` rests on defect S5-8's axioms until that fix lands.

**Split.** (a1) patterns, shattering, Pajor's claim and `count_size`,
in `Combinatorics/` (they mention no reals); (a2) Sauer–Shelah, the
polynomial bound and the class-level definitions in `Learning/Vc`. Two
batches.

**Checked against.** Shalev-Shwartz and Ben-David, authors' online
copy, pp. 69–70, 74–75 and 420 (text, and the rendered pp. 74, 75,
420); step 5's proof is this hint's suggestion; the statements
typechecked at `05b6a89`.

## VC dimension (b)

**Landed (b1), 2026-10-31.** `Learning/SignAverage` has `rsign` (named
so because `Algebra/Sign` declares `sign`, the sign of a permutation),
`signed_sum`, `sign_ext`, `equiv_sign_ext`, `sign_mass` (`pow (/ 2) m`,
not `/ pow 2 m`), `sign_space`, `expect_sign_succ`, `cosh_le_exp`
(needs `ExcludedMiddle`, through `hoeffding_real`), `sign_mgf`,
`exp_expect_le` and `expect_fsum`. `Learning/SignMassart` has
`massart_abs_lam`, `massart_abs` (Lemma 26.8 for the
vectors `± a_i`, `r ≥ 0`, with `ln (2N)`) and `sign_max_abs` as below; its
`exp_abs_le` moved to `Analysis/ExpBounds` (S22-5, 2026-11-11).
(b2) and (b3) remain; the shapes below say `sign`, read `rsign`.

**Landed (b2a), 2026-10-31.** Step 3 of the route below:
`Probability/FiniteCylinders` (`IsFiniteCylinder`, a π-system
generating `measurable_seq`; `sel_prod_involution`),
`Probability/SampleExchange` (`law_permuted`, `expectation_permuted`
for any involution of the first `N0` places fixing the rest) and
`Probability/SampleSwap` (`swap_halves`, the hint's `flip`, renamed
because `Algebra/FreeGroupWords` declares `flip`; and `exchange`, for
any measurable `G`, no bound needed). All need `HasTrChoice 0 nat`:
`measure_unique_pi` reads the generated σ-algebra one universe above
the one `integral_agree` asks for, and `measure_unique_choice` does
not. (b2b), steps 2 and the sign average of `ghost_dev`, remained;
step 2 landed as (b2b1), below, without the freezing lemma.

**Landed (b2b1), 2026-10-31.** Step 2 of the route below, with the
row (b2b) split into (b2b1), present, and (b2b2), the sign average,
absent. `Probability/SampleBlock` has `block_event` (the first `n`
points' events, any measurable `Z`), `block_independent` and
`measurable_block_term`. `Learning/Symmetrisation` has `loss01 err`
(error sets `err : nat -> Z -> HProp`, not `Bool`), `ghost_risk z err`,
`unif_dev P z err`, `ghost_dev z err` (the hint's shapes, with
FiniteAgnostic's `risk` and `emp_risk` at `loss01 err`), their bounds
in `[0, 1]` and measurability, and `symmetrisation_ghost P z mz hi hl
err merr m hm`. The proof does not use a conditional expectation: an
`L²` one on the first block's generated σ-algebra does not fit the
universe of `X`'s (pitfalls, Universes, 2026-10-31). It conditions by
hand on each set `C` of the block (`ec_ghost`, `ec_adev`), extends to
finite maxima by splitting `C` (`ec_vmax`) and to the supremum by
`lintegral_sup_seq` (`sup_vmax`).

**Landed (b2b2), 2026-10-31.** `Learning/GhostSigns` has the ghost
gap of a sequence `seq_gap err m y`, measurable on `measurable_seq`,
the signed gap `seq_signed err m t y` (`signed_sum t` over `Fin m`,
divided by `m`), `sign_seq t` (signs extended by `false` past `m`),
`swap_gap` (`seq_gap` after `swap_halves m (sign_seq t)` is
`seq_signed`), `signed_dev z err m t x`, `expectation_fsum_sign` and
`ghost_signed P z mz hi hl err merr m hm : expectation P (ghost_dev z
err m) = expectation P (fun x => expect (sign_space m) (fun t =>
signed_dev m t x))`. Under `HasTrChoice 0 nat`, as `exchange` is.
Since S20-6 (2026-11-05) `signed_dev`, `expectation_fsum_sign` and
`ghost_signed` are in `Learning/GhostSignAverage`.

For (b3): for fixed `x`, each term of `signed_dev m t x` is
`|signed_sum t a_i| / m` with `a_i j ∈ [-1, 1]`, and only the patterns
of the class on the `2m` points differ; bound the `E_σ` of the
supremum by `SignMassart.sign_max_abs` (or `massart_abs`) over those
patterns, counted by the growth function from `Learning/VcDimension`,
then combine with `symmetrisation_ghost` and `ghost_signed`, and
apply `markov`.

**Landed (b3), 2026-10-31.** `Learning/GrowthDeviation` has
`err_bool` (the class as maps to `Bool`, by `LEM`), `points`,
`labelling`, `realised_on`, `gap_vec`, `GrowthBound err n T` (the
growth on `n` points bounded by a real `T`, so that `growth_of_vcdim`
and `growth_of_vcdim_pow` both feed it: `growth_bound_of_le`,
`growth_bound_of_vcdim`), `signed_growth` (the fixed-sample sign
average, the shape below's `signed_dev_bound`, with `T` real and no
`0 < t`), `expected_dev_growth`, `uc_growth`, `erm_growth`, and the
corollaries `uc_vcdim`, `erm_vcdim` for `0 < d <= 2m`. Two `Finite`
instances on `{u & A u = true}` (`finite_sigma` and the one in
`npatterns_fcard`) give unequal-looking `fcard`s; `rewrite` timed out,
and `fcard_equiv' equiv_idmap` bridges them. The book's
Theorem 6.7 equivalences beyond "finite VC dimension gives uniform
convergence and ERM" (the no-free-lunch direction) are not built.
Since S20-6 (2026-11-05) `expected_dev_growth` and everything after it
are in `Learning/GrowthUniform`.

**Statements.** Shalev-Shwartz and Ben-David (2014), authors' online
copy:

- Theorem 6.7, p. 72–73: for binary classes and the 0–1 loss, uniform
  convergence, agnostic PAC learnability by ERM and finite VC
  dimension are equivalent (among six conditions).
- Theorem 6.11, p. 75: with probability at least `1 - δ`,
  `|L_D(h) - L_S(h)| ≤ (4 + √(log τ_H(2m))) / (δ √(2m))` for all `h`.
- Its proof, pp. 76–77, bounds
  `E sup_h |L_D(h) - L_S(h)|` by `(4 + √(log τ_H(2m))) / √(2m)` (6.4),
  then applies Markov. Two steps lead there. A ghost sample `S'` and
  Jensen give `E sup_h |L_{S'}(h) - L_S(h)|` (6.5). Swapping `z_i`
  with `z'_i` leaves the law unchanged, so random signs may be put in.
  For fixed `S, S'` the supremum is a maximum over the at most
  `τ_H(2m)` patterns. UML then uses Hoeffding, the union bound and
  Lemma A.4.
- Chapter 28, section 28.1, pp. 392–393, proves the sharper
  quantitative bound through Theorem 26.5 (McDiarmid) and Massart's
  Lemma 26.8. That route needs both Rademacher rows.

**Route.** Chapter 6's route, which needs no McDiarmid. The map's
earlier prerequisite "concentration (b)" holds only for chapter 28's
route.

1. Ghost sample in the one-space model: `S` is `z₀ … z_{m-1}`, `S'` is
   `z_m … z_{2m-1}`. For a countable class, take the supremum in
   `[0, ∞]` (`sup_seq` of `of_real`, then `to_real`), which is
   measurable by `measurable_sup_seq`. An uncountable class has no
   measurable supremum in general (Tassarotti et al., section 3, after
   Blumer et al. and Dudley). The countable index is the Lean
   development's choice too.
2. Symmetrisation `E unif_dev ≤ E ghost_dev`. It needs
   `E[L_{S'}(h) | S] = L_D(h)` and the conditional Jensen
   step. Either do it on a product of two probability spaces with
   `Measure/ProductMeasure` and `Tonelli`/`Fubini`, or with the
   freezing lemma that McDiarmid's hint (section 6, (b2) step 4) also
   needs. The second is shared work.
3. Exchangeability: the law of the sample sequence on `nat -> Z` is
   unchanged by the permutation `flip m s` that swaps `k` and `m + k`
   where `s k` holds. Both laws agree on finite intersections of
   cylinders by independence and equal laws, and
   `MeasureUnique.measure_unique_pi` extends this to
   `SequenceSigma.measurable_seq`. Averaging over `s` turns
   `ghost_dev` into a sign average.
4. The sign average, with this hint's constant in place of UML's
   Hoeffding-and-Lemma-A.4 step. For fixed `x`, the signed vectors
   take at most `t` values (the growth bound on the `2m` points). By
   Massart's argument (exponential moment, `cosh u ≤ e^{u²/2}`, `log`
   of a finite sum), `E_σ max_i |Σ_j σ_j a_ij| ≤ c √(2 m ln(2t))`. So
   `E unif_dev ≤ √(2 ln(2t) / m)`.
5. Markov: `P(unif_dev ≥ ε) ≤ √(2 ln(2t)/m) / ε`; with (a)'s
   `growth_of_vcdim` and `sum_choose_le_pow` at `2m` points this is
   uniform convergence for finite VC dimension. PAC learning (b)'s
   `erm_of_representative` then gives agnostic learnability by ERM
   (Theorem 6.7, 6 ⇒ 1 ⇒ 2).

**Lemmas in build order.**

```coq
(* proposed: uniform signs on m coordinates *)
Definition sign (b : Bool) : R := if b then 1 else - (1 : R).
Lemma sign_mass_nonneg (m : nat) (s : Fin m -> Bool) : 0 ≤ / pow 2 m.
Lemma sign_mass_sum `{Funext} (m : nat) : fsum (fun _ : Fin m -> Bool => / pow 2 m) = 1.
Definition sign_space `{Funext} (m : nat) : FinProbSpace
  := Build_FinProbSpace (Fin m -> Bool) _ (fun _ => / pow 2 m) (sign_mass_nonneg m)
       (sign_mass_sum m).
Definition signed_sum {m : nat} (s : Fin m -> Bool) (a : Fin m -> R) : R
  := sum_fin m (fun j => sign (s j) * a j).
Theorem sign_max_abs `{Funext} {I : Type} `{Finite I} (m : nat) (a : I -> Fin m -> R) (c : R)
  (hI : (0 < fcard I)%nat) (hc : forall i j, Rabs (a i j) ≤ c)
  : expect (sign_space m) (fun s => fmax (fun i => Rabs (signed_sum s (a i))))
    ≤ c * sqrt (2 * INR m * ln (2 * INR (fcard I))).

(* the sample of PAC learning (a); err : nat -> Z -> Bool, each
   {w | err i w = true} measurable *)
Definition loss (i : nat) (w : Z) : R := if err i w then 1 else 0.
Definition sample (x : X) : nat -> Z := fun k => z k x.
Definition risk (i : nat) : R := expectation P (fun x => loss i (z 0%nat x)).
Definition emp_risk (i m : nat) (x : X) : R := sum_range (fun k => loss i (z k x)) m / INR m.
Definition ghost_risk (i m : nat) (x : X) : R
  := sum_range (fun k => loss i (z (m + k)%nat x)) m / INR m.
Definition unif_dev (m : nat) (x : X) : R
  := to_real (sup_seq (fun i => of_real (Rabs (emp_risk i m x - risk i)))).
Definition ghost_dev (m : nat) (x : X) : R
  := to_real (sup_seq (fun i => of_real (Rabs (ghost_risk i m x - emp_risk i m x)))).
Lemma measurable_unif_dev (m : nat) : IsMeasurableMap (unif_dev m).
Definition flip (m : nat) (s : nat -> Bool) (k : nat) : nat
  := match dec (k < m)%nat with
     | inl _ => if s k then (m + k)%nat else k
     | inr _ => match dec (k < m + m)%nat with
                | inl _ => if s (k - m)%nat then (k - m)%nat else k
                | inr _ => k
                end
     end.
Lemma exchange (m : nat) (s : nat -> Bool)
  (G : (nat -> Z) -> R) (mG : @IsMeasurableMap (nat -> Z) R measurable_seq _ G)
  (c : R) (hG : forall y, Rabs (G y) ≤ c)
  : expectation P (fun x => G (fun k => sample x (flip m s k)))
    = expectation P (fun x => G (sample x)).
Lemma symmetrisation_ghost (m : nat) (hm : (0 < m)%nat)
  : expectation P (unif_dev m) ≤ expectation P (ghost_dev m).
Definition signed_dev (m : nat) (s : Fin m -> Bool) (x : X) : R
  := to_real (sup_seq (fun i => of_real (Rabs (signed_sum s
       (fun j => loss i (z (m + fin_to_nat j)%nat x) - loss i (z (fin_to_nat j) x))) / INR m))).
Lemma ghost_signed (m : nat) (hm : (0 < m)%nat)
  : expectation P (ghost_dev m)
    = expectation P (fun x => expect (sign_space m) (fun s => signed_dev m s x)).
Definition GrowthOnSample (m t : nat) : Type
  := forall (x : X) (A : (Fin (m + m) -> Bool) -> Bool),
     (forall u, A u = true -> merely {i : nat & forall j, err i (z (fin_to_nat j) x) = u j})
     -> (fcard {u : Fin (m + m) -> Bool & A u = true} <= t)%nat.
Lemma signed_dev_bound (m t : nat) (hm : (0 < m)%nat) (ht : (0 < t)%nat)
  (hg : GrowthOnSample m t) (x : X)
  : expect (sign_space m) (fun s => signed_dev m s x) ≤ sqrt (2 * ln (2 * INR t) / INR m).
Theorem expected_dev_growth (m t : nat) (hm : (0 < m)%nat) (ht : (0 < t)%nat)
  (hg : GrowthOnSample m t)
  : expectation P (unif_dev m) ≤ sqrt (2 * ln (2 * INR t) / INR m).
Theorem uc_growth (m t : nat) (hm : (0 < m)%nat) (ht : (0 < t)%nat)
  (hg : GrowthOnSample m t) (eps : R) (he : 0 < eps)
  : P (ge_event (unif_dev m) eps) ≤ sqrt (2 * ln (2 * INR t) / INR m) / eps.
```

**Already in Quince.**

- `Measure/ExtendedSup.sup_seq`, `Measure/MeasurableExtended.measurable_sup_seq`,
  `Measure/ExtendedSeries.of_real`, `Measure/IntegralScaling.to_real`;
  `MartingaleConvergence.upc_sup` is a supremum built the same way.
- `Measure/SequenceSigma.measurable_seq`, `measurable_coord`,
  `measurable_into_seq`; `Measure/MeasureUnique.measure_unique_pi`
  (and `Dynkin`) for step 3.
- `Measure/ProductMeasure.prod_measure`, `Tonelli.tonelli_l`,
  `Fubini.fubini_l`; or `IndependentSelection.generated_block_independent`
  with `Probability/CondExpIndependent` and `Measure/CondExpOrder` for
  the conditional route of step 2.
- `Probability/FiniteSpace.FinProbSpace` and `Expectation.expect` for
  the sign average; `Analysis/FiniteMax.fmax` for the maximum (it is a
  maximum with `0`, harmless for absolute values).
- `Analysis/HoeffdingBound.hoeffding_real` at `p = 1/2`,
  `h = 2u` is `cosh u ≤ e^{u²/2}`.
- `MarkovIntegral.markov` for step 5; (a)'s `growth_of_vcdim`,
  `sum_choose_le_pow`; PAC learning (b)'s `erm_of_representative`.

**Obstacles.**

- Measurability of suprema: the class must be countable (here indexed
  by `nat`) or carry a measurability hypothesis. Say so in the node's
  file header. UML's Remark 3.1 asks only that each `ℓ(h, ·)` be
  measurable and does not treat the supremum.
- Step 2 waits on the freezing lemma, or on the product-space detour.
  The product route meets the universe raise of a swap of factors
  (`Measure/IteratedIntegral` header, backlog line "measure and
  probability universes"); state it in the order that needs no swap.
- The growth bound must hold for every `x` and every finite set of
  realised patterns. Under `ExcludedMiddle` the set of realised
  patterns is decidable; otherwise see (a)'s compactness remark.
- `- 1` in `sign` must be written `- (1 : R)` (`pitfalls.md`,
  Notations).
- A batch that follows UML's own step instead should know that p. 77
  applies Hoeffding with exponent `-2mρ²` to averages of terms in
  `[-1, 1]`. Width `2` gives `-mρ²/2`, which changes the constant of
  Theorem 6.11. The Massart route above does not meet this.
- The sign-average lemmas are Massart's lemma in all but name, and
  Rademacher complexity (b) needs them too. Build them here, in a
  shared `Learning/SignAverage`, so that (b) only adds its definitions.

**Split.** (b1) `sign_space` and the maximal inequality
`sign_max_abs` (with Massart's lemma, see Rademacher (b)); (b2) the
ghost sample: `exchange` and `symmetrisation_ghost`, after the
freezing lemma; (b3) `signed_dev_bound`, `expected_dev_growth`,
`uc_growth` and the corollaries for finite VC dimension. Three batches.

**Checked against.** Shalev-Shwartz and Ben-David, authors' online
copy, pp. 72–77 and 392–393 (text, and the rendered pp. 75, 77); step
4's constant is this hint's, from Massart's proof (p. 380); Tassarotti
et al. (2021), sections 3 and 8; the statements typechecked at
`05b6a89`.

## VC dimension (b5)

Continues "VC dimension (b)". Blocked on (b4), which is absent: Quince has
no sample complexity `m_H(ε, δ)` to bound. Parts of it are a far target
(steps 4 and 5 of the split). Short hint: statements, the block and a
split.

**Statements.** Shalev-Shwartz and Ben-David (2014), online copy,
Theorem 6.8, pp. 72-73. Hypotheses (p. 72): `H` a class of functions from
`X` to `{0, 1}`, the 0-1 loss, `VCdim(H) = d < ∞`. Then there are
absolute constants `C1`, `C2` with:

- F1 (Theorem 6.8, 1, p. 73). `C1 (d + log(1/δ))/ε² ≤ m^UC_H(ε, δ) ≤ C2 (d + log(1/δ))/ε²`.
- F2 (Theorem 6.8, 2, p. 73). `C1 (d + log(1/δ))/ε² ≤ m_H(ε, δ) ≤ C2 (d + log(1/δ))/ε²`
  (agnostic PAC).
- F3 (Theorem 6.8, 3, p. 73). `C1 (d + log(1/δ))/ε ≤ m_H(ε, δ) ≤ C2 (d log(1/ε) + log(1/δ))/ε`
  (realizable PAC).

The book's proof is chapter 28 (pp. 392-401), and it is partial. It proves:

- F2's upper bound only in the looser form (28.1) (p. 392),
  `m_H(ε, δ) ≤ C (d log(d/ε) + ln(1/δ))/ε²`, from Theorem 26.5, Massart's
  lemma and Sauer's lemma. The tight form needs chaining, which the book
  calls beyond its scope (p. 392).
- F2's lower bound, section 28.2 (pp. 393-398): 28.2.1 (p. 393) gives
  `m(ε, δ) ≥ 0.5 log(1/(4δ))/ε²` for `ε < 1/√2`; 28.2.2 (pp. 395-398)
  gives the `d` term, with Lemma 28.1 (p. 396).
- F3's upper bound, section 28.3: ε-nets, Theorem 28.3 (p. 398) and
  Theorem 28.4 (p. 401).

It does not prove F3's lower bound ("left as an exercise", p. 392; chapter
28 has no exercises section), nor F1, which the book does not treat
separately. F1's lower bound follows from F2's, since uniform convergence
with `m^UC(ε/2, δ)` gives agnostic learning (Corollary 4.4, p. 55:
`m_H(ε, δ) ≤ m^UC_H(ε/2, δ)`). F1's upper bound in the tight form needs chaining.

**Already in Quince.** `Learning/GrowthDeviation`, `GrowthUniform` (row
(b3)), `VcDimension`, `SauerPolynomial`. Missing: (b4)'s `m_H(ε, δ)`,
Rademacher complexity (a2c) (Theorem 26.5 with `|ℓ| ≤ c`, which (28.1)
uses), VC dimension (b1b) (centred Massart), and any ε-net theory.

**Obstacles.** The class is a countable sequence in Quince (`loss i`);
F2's lower bound builds distributions over `d` shattered points, finitely
supported, so it fits. F3's constants depend on how (b4) defines `m_H`
(least `m`, or any `m` that works). No statement here is typechecked:
there is no `m_H` to state it with.

**Split.** All need (b4) first.

1. (x1) F2 lower bound: 28.2.1 (p. 393) and 28.2.2 with Lemma 28.1
   (pp. 395-398), with the corrected constant below. About six files.
2. (x2) F3 upper bound: ε-nets, Theorems 28.3 (p. 398) and 28.4 (p. 401).
3. (x3) F2 upper bound in the form (28.1) (p. 392); needs Rademacher
   complexity (a2c) and VC dimension (b1b).
4. (x4) F3 lower bound: far target; the book gives no proof.
5. (x5) F1 and F2 upper bounds in the tight form `(d + log(1/δ))/ε²`:
   far target; needs a source for chaining, which is not stored.

**Faults in the source.** Checked on the rendered pp. 393, 395 and 398.

1. Section 28.2 (p. 393) announces, and the heading of 28.2.2 (p. 395)
   states, `m(ε, 1/8) ≥ 8d/ε²`. The proof ends (p. 398) with: if
   `m < d/(512 ε²)`, then with probability at least `1/8` the excess error
   is at least `ε`. So the proof gives `m(ε, δ) ≥ d/(512 ε²)` for
   `δ < 1/8`, not `8d/ε²`. The theorem's `C1` absorbs it; a session should
   state the proved constant.
2. 28.2.1 uses `h₋(c) = −1` for a `{0, 1}`-valued class (p. 393); read the
   labels as `{0, 1}` with `0` in place of `−1`.

**Checked against.** Shalev-Shwartz and Ben-David, *Understanding Machine
Learning* (2014), authors' online copy, pp. 72–73, 392–393, 395, 398
(rendered pages), pp. 55, 396, 398, 401 (page text). The Quince declarations
named were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Rademacher complexity (a2b)

(a1), the representativeness and its McDiarmid tail, landed on
2026-11-05 in `Learning/Representativeness`: `rep_of loss r m y`, the
supremum in `[0, ∞]` of `rep_term m y i = max (0, r i - seq_risk loss i m y)`
(GhostSigns' empirical risk on a sequence),
`rep_bounded_difference` (`1/m`) and `rep_concentration`,
`P (ge_event (deviation P z (rep m)) t) ≤ exp (- (2 * (INR m * (t * t))))`
with `rep m := rep_of loss (risk P z loss) m`. Steps 3 and 4 of the
route below are done.

(a2a) landed the same day: `Symmetrisation` and `GhostSigns` are
stated over any `loss` in `[0, 1]` (`loss01 err` is the 0-1 instance),
and `GhostSigns` reads the gap through an outer `phi` (`Rabs` or
`fun a => Rmax 0 a`). `RepresentativenessGhost.rep_signed` is
`E rep_of(sample) ≤ E (expect (sign_space m) (fun t => signed_dev z loss
(fun a => Rmax 0 a) m t x))`, where `signed_dev` at `t` is
`sup_i max (0, signed_sum t (fun j => ℓ_i(z j) - ℓ_i(z (m + j))) / m)`.
(a2b) is the rest of step 2 and the theorem: split the signed sum,
`max (0, u + v) ≤ max (0, u) + max (0, v)` inside the supremum, so the
sign average is at most `rad_count` of the first block plus that of the
ghost block with the signs negated; negation is a bijection of
`sign_space m`, and the ghost block's term has the first block's
expectation (`SampleExchange.exchange`, or `IdenticalLaws` of the
blocks). `RademacherLinear.rad_count` is already the `A ∪ {0}`
complexity of step 1.

**Statements.** Shalev-Shwartz and Ben-David (2014), authors' online
copy, section 26.1:

- (26.4)–(26.5), p. 376: `R(A) = (1/m) E_σ sup_{a ∈ A} Σ σ_i a_i` for
  `A ⊆ R^m` and uniform signs; `R(F ∘ S)` for a class on a sample.
- Lemma 26.2, p. 376–377: `E_S Rep_D(F, S) ≤ 2 E_S R(F ∘ S)`, where
  `Rep_D(F, S) = sup_f (L_D(f) - L_S(f))`.
- Lemma 26.4 (McDiarmid), p. 378, for variables in any set `V`.
- Theorem 26.5, p. 378: for `|ℓ(h, z)| ≤ c`, with probability at least
  `1 - δ`, for all `h`,
  `L_D(h) - L_S(h) ≤ 2 E_{S'} R(ℓ ∘ H ∘ S') + c √(2 ln(2/δ) / m)`; and
  two data-dependent forms. The proof: `Rep` has bounded differences
  `2c/m`, then McDiarmid and Lemma 26.2.
- Sonoda et al., arXiv 2503.19605v5 (ITP 2026), sections 3–4: a Lean
  development with signs as `Fin n → {±1}` averaged finitely, a
  countable index, `expectation_le_rademacher`,
  `uniformDeviation_bounded_difference` (`2b/n`) and the tail bound
  `exp(-ε² n / (2 b²))`; read for statement shapes only.

**Route.**

1. The empirical complexity of a countable class is a finite average
   over `sign_space m` of a supremum taken in `[0, ∞]`. That reads
   `R(A)` at `A ∪ {0}`, which is at least `R(A)` and equals it for a
   class closed under negation. Every bound below is an upper bound, so
   nothing is lost.
2. Lemma 26.2 is VC dimension (b)'s symmetrisation with the signs kept
   inside the supremum and a triangle step splitting `S` from `S'`.
   Reuse `exchange` and the ghost-sample lemma; do not prove them again.
3. Bounded differences: changing one coordinate of the sample sequence
   moves `rep_of m` by at most `1/m` for losses in `[0, 1]`. This is
   deterministic, a supremum of functions each moving by at most `1/m`.
4. McDiarmid with the sharp constant gives
   `P(rep ≥ E rep + t) ≤ e^{-2 m t²}`; with step 2, the theorem. With
   only (b2a)'s Azuma constant the exponent is `- m t² / 2`.

**Lemmas in build order.**

```coq
(* the sample of PAC learning (a); loss : nat -> Z -> R measurable in [0, 1];
   sign_space and signed_sum of VC dimension (b) *)
Definition rad_count (m : nat) (a : nat -> Fin m -> R) : R
  := expect (sign_space m)
       (fun s => to_real (sup_seq (fun i => of_real (signed_sum s (a i))))) / INR m.
Definition risk (i : nat) : R := expectation P (fun x => loss i (z 0%nat x)).
Definition rep_of (m : nat) (y : nat -> Z) : R
  := to_real (sup_seq (fun i =>
       of_real (risk i - sum_range (fun k => loss i (y k)) m / INR m))).
Definition emp_rad (m : nat) (x : X) : R
  := rad_count m (fun i j => loss i (z (fin_to_nat j) x)).
Lemma measurable_emp_rad (m : nat) : IsMeasurableMap (emp_rad m).
Theorem symmetrisation (m : nat) (hm : (0 < m)%nat)
  : expectation P (fun x => rep_of m (sample x)) ≤ 2 * expectation P (emp_rad m).
Lemma rep_bounded_difference (m : nat) (hm : (0 < m)%nat) (y y' : nat -> Z) (k : nat)
  (agree : forall j, j <> k -> y j = y' j)
  : Rabs (rep_of m y - rep_of m y') ≤ / INR m.
Theorem rademacher_bound (m : nat) (hm : (0 < m)%nat) (t : R) (ht : 0 ≤ t)
  : P (ge_event (fun x => rep_of m (sample x)) (2 * expectation P (emp_rad m) + t))
    ≤ exp (- (2 * (INR m * (t * t)))).
```

**Already in Quince.**

- VC dimension (b)'s `sign_space`, `signed_sum`, `exchange`,
  `symmetrisation_ghost`; PAC learning (a)'s sample.
- `Measure/ExtendedSup.sup_seq` and its measurability, as in VC
  dimension (b).
- Section 6's McDiarmid: `McDiarmidSharp.mcdiarmid` (sharp) or
  `McDiarmid.mcdiarmid_azuma`, over any measurable space.

**Obstacles.**

- Section 6's McDiarmid is stated for coordinates in any measurable
  space `Z` since 2026-11-05 (Concentration (d)):
  `McDiarmidSharp.mcdiarmid` takes `f : nat -> X -> Z` with
  `IndependentSeq P f` and `g : (nat -> Z) -> R`, and needs no point of
  `Z`. A real loss sample is `IndependentRVSeq`, its case `Z := R`.
- The supremum in `[0, ∞]` is not UML's `R` for classes not closed
  under negation (step 1); say so in the file header.
- In the block sections of `SymmetrisationBlock` and
  `SymmetrisationGhost`, a fact proved through a map
  measurable for the block's σ-algebra `G` lifts the universe of the
  events of `R`, and a later use at `X`'s σ-algebra then fails with a
  universe inconsistency (met 2026-11-05 in `ec_point` and
  `expectation_sup_block`). Prove `X`-measurability directly, not from
  `G`-measurability, and read events of `G` set by set.

**Split.** (a1), (a2a) and (a2b) landed, all on 2026-11-05. (a2b) is
`Learning/Rademacher`: `seq_rad` and `emp_rad` (`rad_count` of the
losses), `sign_average_le`, `rademacher_symmetrisation` (Lemma 26.2)
and `rademacher_bound`,
`P (ge_event (fun x => rep (fun k => z k x)) (2 * expectation P emp_rad + t)) ≤ exp (- (2 * (INR m * (t * t))))`.
Not done: Theorem 26.5's two data-dependent forms (`R(ℓ ∘ H ∘ S)` of
the sample itself in place of its expectation, by McDiarmid on
`emp_rad`, whose bounded difference is also `1/m`) and the bound for
`|ℓ| ≤ c`.

**Checked against.** Shalev-Shwartz and Ben-David, authors' online
copy, pp. 375–379 (text, and the rendered p. 378); Sonoda et al.,
arXiv 2503.19605v5, sections 3–4 (LaTeX source, for shapes); the
statements typechecked at `05b6a89`.

## Rademacher complexity (a2b2)

Continues "Rademacher complexity (a2b)". Short hint: the source's proof is
complete and short; prerequisites (a2b) are present.

**Statements.** Shalev-Shwartz and Ben-David (2014), Theorem 26.3,
pp. 377-378, with `R` defined at (26.4)-(26.5), p. 376.

- F1 (p. 377). `E_S [L_D(ERM_H(S)) − L_S(ERM_H(S))] ≤ 2 E_S R(ℓ ∘ H ∘ S)`.
- F2 (p. 377). For any `h*` in `H`,
  `E_S [L_D(ERM_H(S)) − L_D(h*)] ≤ 2 E_S R(ℓ ∘ H ∘ S)`.
- F3 (p. 378, not in the row). For `h* = argmin_h L_D(h)` and
  `δ ∈ (0, 1)`, with probability at least `1 − δ`,
  `L_D(ERM_H(S)) − L_D(h*) ≤ 2 E R / δ`.

**Proof.** p. 378: F1 from Lemma 26.2; F2 since `L_D(h*) = E L_S(h*) ≥
E L_S(ERM_H(S))`; F3 by Markov's inequality. No gap, except that the book
presupposes that an ERM exists and is measurable; over a countable class
neither is automatic, so both are hypotheses (`erm`, `merm`, `herm`).

**Route.**

1. L1, `measurable_at_index`: glue `x ↦ f (erm x) x` over the events
   `{erm = i}`, as `MeasurableArgmax.measurable_fin_argmax` handles
   events of an index.
2. Pointwise, `L_D(h_i) − L_S(h_i) ≤ rep(S)` for every `i`: `rep_of` is
   the supremum of `rep_term = max(0, r_i − seq_risk)` (`le_sup_seq`);
   `emp_risk z loss i m x` and `seq_risk loss i m (fun k => z k x)` are the
   same quotient.
3. F1: `expectation_mono`, then `Rademacher.rademacher_symmetrisation`.
4. F2: split as F1 plus `E [L_S(erm) − L_S(h_i)] ≤ 0` (`herm`) plus
   `E L_S(h_i) = L_D(h_i)` (`expectation_sum_range`, `risk_at`).
   Integrability of every term from `integrable_bounded` (losses in
   `[0, 1]`).
5. F3, optional: `MarkovIntegral.markov` on the non-negative gap. When
   `E R = 0` the threshold is `0` and Markov needs a positive one; either
   assume `0 < E R` or show the gap is `0` almost surely.

**Lemmas in build order.**

L1. A measurable index glued over its level sets is measurable.

```coq
Lemma measurable_at_index `{Funext} {X : Type} `{IsSigmaAlgebra X} (j : X -> nat)
  (mj : forall i, is_measurable (fun x => Build_HProp (j x = i)))
  (f : nat -> X -> R) (mf : forall i, IsMeasurableMap (f i))
  : IsMeasurableMap (fun x => f (j x) x).
```

L2-L4 in a section with the context of `Rademacher`'s section `Bound`
plus the ERM:

```coq
  Context `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X}
    `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1))
    (m : nat) (hm : (0 < m)%nat)
    (erm : X -> nat) (merm : forall i, is_measurable (fun x => Build_HProp (erm x = i)))
    (herm : forall x i, emp_risk z loss (erm x) m x ≤ emp_risk z loss i m x).
```

L2 (F1). `E [L_D(ERM) − L_S(ERM)] ≤ 2 E R`.

```coq
  Theorem erm_rademacher_gap
    : expectation P (fun x => risk P z loss (erm x) - emp_risk z loss (erm x) m x)
      ≤ 2 * expectation P (emp_rad z loss m).
```

L3 (F2). `E L_D(ERM) − L_D(h_i) ≤ 2 E R`.

```coq
  Theorem erm_rademacher_excess (i : nat)
    : expectation P (fun x => risk P z loss (erm x)) - risk P z loss i
      ≤ 2 * expectation P (emp_rad z loss m).
```

L4 (F3, not in the row). With probability at most `δ`, the excess
exceeds `2 E R / δ`.

```coq
  Theorem erm_rademacher_tail (i : nat) (hi_min : forall j, risk P z loss i ≤ risk P z loss j)
    (delta : R) (hd : 0 < delta)
    : P (fun x => Build_HProp (2 * expectation P (emp_rad z loss m) / delta
                               < risk P z loss (erm x) - risk P z loss i))
      ≤ delta.
```

**Already in Quince.** `Learning/Rademacher` (`emp_rad`,
`rademacher_symmetrisation`, which bounds
`E rep_of loss (risk P z loss) m (z · x)` by `2 E emp_rad`),
`Representativeness` (`rep_of`, `rep_term`), `GhostSigns` (`seq_risk`),
`FiniteAgnostic` (`risk`, `emp_risk`, `emp_sum`), `Symmetrisation`
(`risk_at`), `MeasurableArgmax` (`measurable_fin_argmax`),
`Measure/ExtendedSup` (`le_sup_seq`), `Probability/LebesgueExpectation`
(`expectation`, `expectation_mono`, `expectation_plus`,
`expectation_const`, `integrable_bounded`), `VarianceSum`
(`expectation_sum_range`), `MarkovIntegral` (`markov`, `ge_event`),
`Measure/Borel` (`measurable_R`). Missing: L1, and a lemma
`E emp_risk i = risk i` (step 4).

**Obstacles.** `#[local] Existing Instance measurable_R` is needed to
state anything with `IsMeasurableMap` into `R` (`pitfalls.md`, Instance
search: missing or wrong instances). The section needs `HasTrChoice 0
nat` because `rademacher_symmetrisation` does; it comes from
`Hierarchy/Projective`. `pitfalls.md`, Universes: measures and σ-algebras,
applies to L1.

**Split.** One session: (x1), L1-L3 (F1, F2), with L4 optional;
locators Theorem 26.3, pp. 377-378.

**Faults in the source.** None found.

**Checked against.** Shalev-Shwartz and Ben-David, *Understanding Machine
Learning* (2014), authors' online copy, p. 376 (page text), pp. 377–378
(rendered pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Rademacher complexity (b)

**Statements.** Shalev-Shwartz and Ben-David (2014), authors' online
copy, section 26.1.1 and 26.2:

- Lemma 26.6, p. 379: `R({c a + a₀ : a ∈ A}) ≤ |c| R(A)`.
- Lemma 26.8 (Massart), p. 380: for `A = {a₁, …, a_N} ⊆ R^m` with mean
  `ā`, `R(A) ≤ max_{a ∈ A} ‖a - ā‖ √(2 log N) / m`. Proof: centre, then
  `m R(λA) ≤ log E Σ e^{⟨σ, a⟩}` by Jensen, each coordinate's
  `E e^{σ_i a_i} = cosh a_i ≤ e^{a_i²/2}` (Lemma A.6), optimise `λ`.
- Lemma 26.10, p. 382: for vectors `x₁, …, x_m` of a Hilbert space and
  `H₂ = {x ↦ ⟨w, x⟩ : ‖w‖ ≤ 1}`,
  `R(H₂ ∘ S) ≤ max_i ‖x_i‖ / √m`, by Cauchy–Schwarz, Jensen for the
  square root, and orthogonality of the signs.
- Sonoda et al., arXiv 2503.19605v5, section 5: `linear_predictor_l2_bound`
  (`XW/√n`), for shapes.

**Route.**

1. Massart without centring: with `amax` (a true maximum, from
   `Analysis/FiniteArgmax`) the centred form follows by Lemma 26.6; with
   `fmax` (maximum with `0`) the uncentred bound with `N + 1` is what
   the same proof gives. The scratch statement uses `fmax`. Prefer
   `amax` if the batch states UML's form exactly.
2. Exponential moment of a signed sum: the sign space is a product,
   `Fin (S m) -> Bool ≃ (Fin m -> Bool) * Bool`, so the average of
   `e^{λ Σ σ_j a_j}` factors; bound each factor by `cosh`.
3. `exp(λ E max) ≤ E exp(λ max) ≤ 1 + Σ_i E e^{λ ⟨σ, a_i⟩}`; take `ln`
   and choose `λ`.
4. Linear class: `E_σ ‖Σ σ_j x_j‖² = Σ ‖x_j‖²` (cross terms cancel by
   flipping one sign), `E √Y ≤ √(E Y)`, and `⟨w, v⟩ ≤ ‖w‖ ‖v‖`.

**Lemmas in build order.**

```coq
(* sign_space and signed_sum of VC dimension (b) *)
Lemma cosh_le_exp (x : R) : (exp x + exp (- x)) / 2 ≤ exp (x * x / 2).
Lemma sign_mgf (m : nat) (a : Fin m -> R) (lam : R)
  : expect (sign_space m) (fun s => exp (lam * signed_sum s a))
    ≤ exp (lam * lam * sum_fin m (fun j => a j * a j) / 2).
Lemma exp_expect_le {P : FinProbSpace} (g : fp_outcome P -> R)
  : exp (expect P g) ≤ expect P (fun w => exp (g w)).
Lemma exp_fmax_le {I : Type} `{Finite I} (f : I -> R) (lam : R) (hl : 0 ≤ lam)
  : exp (lam * fmax f) ≤ 1 + fsum (fun i => exp (lam * f i)).
Definition rad_fin {I : Type} `{Finite I} (m : nat) (a : I -> Fin m -> R) : R
  := expect (sign_space m) (fun s => fmax (fun i => signed_sum s (a i))) / INR m.
Theorem massart {I : Type} `{Finite I} (m : nat) (hm : (0 < m)%nat) (a : I -> Fin m -> R)
  (r : R) (hr0 : 0 ≤ r) (hr : forall i, sum_fin m (fun j => a i j * a i j) ≤ r * r)
  : rad_fin m a ≤ r * sqrt (2 * ln (INR (S (fcard I)))) / INR m.

(* with ExcludedMiddle, rad_count of Rademacher complexity (a) *)
Lemma sign_orthogonal (m d : nat) (x : Fin m -> fvec (R := R) d)
  : expect (sign_space m)
      (fun s => dot (sum_fin m (fun j => scalar (sign (s j)) (x j)))
                    (sum_fin m (fun j => scalar (sign (s j)) (x j))))
    = sum_fin m (fun j => dot (x j) (x j)).
Lemma expect_sqrt_le {P : FinProbSpace} (g : fp_outcome P -> R) (hg : forall w, 0 ≤ g w)
  : expect P (fun w => sqrt (g w)) ≤ sqrt (expect P g).
Theorem linear_rademacher (m d : nat) (hm : (0 < m)%nat) (x : Fin m -> fvec (R := R) d)
  (cx : R) (hx : forall j, dot (x j) (x j) ≤ cx * cx) (hcx : 0 ≤ cx)
  (w : nat -> fvec (R := R) d) (hw : forall i, dot (w i) (w i) ≤ 1)
  : rad_count m (fun i j => dot (w i) (x j)) ≤ cx / sqrt (INR m).
```

**Already in Quince.**

- `Analysis/HoeffdingBound.hoeffding_real` (at `p = 1/2`) is
  `cosh_le_exp`.
- `Analysis/FiniteMax.fmax`, `fmax_ge`, `fmax_le`;
  `Analysis/FiniteArgmax.amax`, `amax_ge`, `amax_le` for the centred
  form.
- `FiniteSumTypes.fsum_equiv`, `fsum_prod` for the factorisation of
  step 2; `Probability/Expectation.expect_le`, `expect_plus`,
  `expect_scal`.
- `LinearAlgebra/DotProduct.dot` and its laws,
  `LinearAlgebra/EuclideanNorm.cauchy_schwarz`, `dot_le_norm`,
  `Analysis/VectorBounds.sum_fin_cauchy_schwarz`;
  `Analysis/Sqrt.sqrt_le_mono`, `sqrt_sqrt`.
- `Optimization/Jensen.jensen` is over `sum_f_R0` weights;
  `Probability/Expectation.pmf_space` links the two, or prove
  `exp_expect_le` directly from `exp_tangent` at the mean.

**Obstacles.**

- This node needs only (a)'s definition `rad_count`, not McDiarmid.
  With the sign-average file built by VC dimension (b), it can land
  before the rest of (a).
- `EuclideanNorm.norm` takes `sqrt` as a parameter over an ordered
  field; at `R` the instances need the imports `pitfalls.md` (Instance
  search) lists, until open gap 2 lands. The statements above avoid the
  norm by bounding `dot`.
- `ln` and `exp` are axioms until defect S5-8 is fixed.

**Split.** One batch after VC dimension (b1): the definitions,
`massart` (the uncentred form for signed sums without absolute values;
(b1) proved `SignMassart.massart_abs`, whose proof it follows), and the
linear class, in `Learning/RademacherBounds`. `cosh_le_exp`,
`sign_mgf`, `exp_expect_le` and `expect_fsum` are in
`Learning/SignAverage`.

**Checked against.** Shalev-Shwartz and Ben-David, authors' online
copy, pp. 379–383 (text, and the rendered pp. 380, 382); Sonoda et al.,
arXiv 2503.19605v5, section 5 (LaTeX source); the statements
typechecked at `05b6a89`.

**Landed (b), 2026-10-31.** `Learning/RademacherMassart` has
`rad_fin` (with `fmax`, so `R(A ∪ {0})`), `bound_of_lam` (the choice of
`λ`, generic), `massart_lam` and `massart`, with `ln (N + 1)` and
`0 < fcard I`. `Learning/RademacherLinear` has `rad_count` (the
supremum in `[0, ∞]`, for (a) to reuse), `to_real_sup_le_of`,
`expect_sum_fin`, `sign_square`, `expect_sqrt_le`, `signed_point`,
`sign_orthogonal`, `signed_sum_dot` and `linear_rademacher`. The
vectors are `fvec d` with `dot`, so no norm instance was needed.
`sqrt_mult` wants both factors positive; with `c = 0` allowed, use
`sqrt_mult_nonneg`. Lemma 26.6 and the centred form are not built.

## Rademacher complexity (b2)

Continues "Rademacher complexity (b)". Short hint: the source's proof is
complete; (b) is present.

**Statements.** Shalev-Shwartz and Ben-David (2014), Lemma 26.10, p. 382,
with `H₂` defined at (26.14), p. 382, and `R(A)` at (26.5), p. 376.

- F1 (p. 382). For vectors `x_1, …, x_m` of a Hilbert space and
  `H₂ ∘ S = {(⟨w, x_1⟩, …, ⟨w, x_m⟩) : ‖w‖₂ ≤ 1}`,
  `R(H₂ ∘ S) ≤ max_i ‖x_i‖₂ / √m`.

**Proof.** pp. 382-383: Cauchy-Schwarz turns the supremum into
`E ‖Σ_i σ_i x_i‖`; Jensen gives `≤ (E ‖Σ_i σ_i x_i‖²)^{1/2}`; the cross
terms average to `0`; `Σ_i ‖x_i‖² ≤ m max_i ‖x_i‖²`. No gap. The proof uses
no completeness, so the statements are over any real inner product space;
this is more general than the source's Hilbert space. The bound is written
with `c ≥ 0` and `‖x_i‖² ≤ c²`, as `linear_rademacher` does, in place of
`max_i ‖x_i‖`.

**Route.**

1. L1, `signed_sum_inner`, as `signed_sum_dot`, by induction on `m` with
   `inner_plus_r` and `inner_scalar_r`.
2. L2, `ball_values_lub`: the supremum over the whole ball is attained.
   Upper bound by `inner_abs_le_norm` and `ip w w ≤ 1`; least, at
   `w = v/‖v‖` when `0 < ‖v‖`, and at `w = 0` otherwise (`Rle_lt_dec`).
   This replaces the countable family of `rad_count`: `R(H₂ ∘ S)` is
   `E ‖Σ_i σ_i x_i‖ / m`.
3. L3, `sign_orthogonal_inner`, as `sign_orthogonal`, through
   `((A + c)² + (A − c)²)/2 = A² + c²` in `ip` form.
4. L4 from L3, `RademacherLinear.expect_sqrt_le` and
   `Σ_i ‖x_i‖² ≤ m c²`, as in `linear_rademacher`.

**Lemmas in build order.** In a section with

```coq
  Context `{Funext} {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip} (m : nat) (x : Fin m -> V).

  Definition signed_vector (s : Fin m -> Bool) : V
    := sum_fin m (fun j => scalar (rsign (s j)) (x j)).
```

L1. `Σ_j σ_j ⟨w, x_j⟩ = ⟨w, Σ_j σ_j x_j⟩`.

```coq
  Lemma signed_sum_inner (w : V) (s : Fin m -> Bool)
    : signed_sum s (fun j => ip w (x j)) = ip w (signed_vector s).
```

L2. The values on the unit ball have least upper bound `‖Σ_j σ_j x_j‖`.

```coq
  Definition ball_values (s : Fin m -> Bool) (t : R) : HProp
    := Build_HProp (merely {w : V & ((ip w w ≤ 1) * (t = signed_sum s (fun j => ip w (x j))))%type}).

  Theorem ball_values_lub (s : Fin m -> Bool)
    : is_lub (ball_values s) (inner_norm ip (signed_vector s)).
```

L3. `E_σ ‖Σ_j σ_j x_j‖² = Σ_j ‖x_j‖²`.

```coq
  Lemma sign_orthogonal_inner
    : expect (sign_space m) (fun s => ip (signed_vector s) (signed_vector s))
      = sum_fin m (fun j => ip (x j) (x j)).
```

L4 (F1). `R(H₂ ∘ S) ≤ c/√m`.

```coq
  Theorem ball_rademacher (hm : (0 < m)%nat) (c : R) (hc0 : 0 ≤ c)
    (hx : forall j, ip (x j) (x j) ≤ c * c)
    : expect (sign_space m) (fun s => inner_norm ip (signed_vector s)) / INR m ≤ c / sqrt (INR m).
```

A check that `signed_vector` computes, on the line (`V = R`):

```coq
Example signed_vector_one `{Funext} (a : R) (s : Fin 1 -> Bool)
  : signed_vector (V := R) 1 (fun _ => a) s = 0 + scalar (rsign (s (inr tt))) a
  := idpath.
```

**Already in Quince.** `Learning/RademacherLinear` (`rad_count`,
`signed_point`, `sign_square`, `expect_sqrt_le`, `sign_orthogonal`,
`signed_sum_dot`, `linear_rademacher`: the lemma for `fvec d` and a
countable family of `w`), `SignAverage` (`rsign`, `signed_sum`,
`sign_space`), `LinearAlgebra/InnerProduct` (`IsInnerProduct`,
`inner_plus_r`, `inner_scalar_r`, `inner_cauchy_schwarz`),
`Topology/InnerNorm` (`inner_norm`, `inner_norm_nonneg`,
`inner_norm_square`, `inner_norm_scalar`, `inner_norm_unique`,
`inner_abs_le_norm`, `inner_norm_R`), `Topology/Hilbert` (`IsHilbert`, not
needed), `Analysis/Sqrt` (`sqrt_sqrt`, `sqrt_le_mono`),
`Reals/Completeness` (`is_lub`), `Probability/Expectation` (`expect`),
`Combinatorics/ListSum` (`sum_fin`), `Reals/Derived` (`Rle_lt_dec`).

**Obstacles.** No choice or excluded middle: the supremum is attained.
`rad_count` reads a supremum through `to_real (sup_seq …)`; L2 avoids the
extended reals. Whether L4 should also be stated as `rad_count` of a
countable dense family is a choice for the session; the row asks for the
whole ball, which L2 gives.

**Split.** One session: (x1), L1-L4; locator Lemma 26.10, pp. 382-383.

**Faults in the source.** None found.

**Checked against.** Shalev-Shwartz and Ben-David, *Understanding Machine
Learning* (2014), authors' online copy, pp. 382–383 (rendered pages), p. 376
(page text). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Online learning and bandits (a)

**Landed, 2026-11-01.** `Learning/Hedge` has `hoeffding_weights`, the
definitions `cum`, `potential`, `hedge_weight` and `hedge_reward` over
`Fin k`, and `potential_pos`, `hedge_weight_nonneg`, `hedge_weight_sum`,
`potential_step`, `ln_potential_le`, `cum_le_ln_potential`,
`hedge_regret` and `hedge_regret_tuned`, as planned below. Step 3 needs
no centring: the chord on `[0, 1]` and then `hoeffding_chord` on
`[-μ, 1 - μ]`. `field_paths` states its side conditions on unfolded
numerals, so `0 < 2 * 4` from `linarith` does not discharge them; pass
`Rmult_lt_0_compat _ _ Rlt_0_2 (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2)`.

**Statements.** Lattimore and Szepesvári, *Bandit Algorithms*
(Cambridge University Press, 2020), read in the authors' free online
edition (same content, page numbers differ from print):

- Section 11.5, note 3, pp. 157–158: with full information (the whole
  reward vector `x_t ∈ [0, 1]^k` seen after round `t`), exponential
  weighting on the true rewards is Hedge. The proof of Theorem 11.2
  goes through with Hoeffding's lemma in place of the polynomial bound
  on `exp`, and gives regret `√(n log(k) / 2)`.
- Algorithm 9 and (11.7), pp. 152–153: weights
  `P_ti = exp(η S_{t-1,i}) / Σ_j exp(η S_{t-1,j})`.
- Theorem 11.2, p. 156 (Exp3), whose telescoping of
  `log W_t` the note reuses.
- The book states no separate Hedge theorem. The statement below is
  the note's, the constants checked here.

**Route.**

1. Everything is deterministic: rewards are a fixed table
   (oblivious adversary), and the expected reward of Hedge is
   `Σ_t Σ_i P_ti x_ti`. No probability space is needed.
2. `W_t = Σ_i e^{η S_ti}`; `W_{t+1} = W_t Σ_i P_ti e^{η x_ti}`.
3. Finite Hoeffding lemma: for weights `p` and values in `[0, 1]`,
   `Σ p_i e^{η y_i} ≤ e^{η Σ p_i y_i + η²/8}`. Centre at the mean `μ`,
   bound `e^{η (y - μ)}` by its chord on `[-μ, 1 - μ]`, average (the
   chord is affine, so its average is its value at the mean `0`), and
   `hoeffding_chord`.
4. Telescoping: `ln W_n ≤ ln k + η Σ_t ⟨P_t, x_t⟩ + n η²/8`, and
   `η S_ni ≤ ln W_n`. Divide by `η`.
5. `η = √(8 ln k / n)` gives `√(n ln k / 2)`.

**Lemmas in build order.**

```coq
Lemma hoeffding_weights (k : nat) (p y : Fin k -> R) (hp : forall i, 0 ≤ p i)
  (hs : sum_fin k p = 1) (hy : forall i, (0 ≤ y i) * (y i ≤ 1)) (eta : R)
  : sum_fin k (fun i => p i * exp (eta * y i))
    ≤ exp (eta * sum_fin k (fun i => p i * y i) + eta * eta / (2 * 4)).

(* k : nat, 0 < k, x : nat -> Fin k -> R with values in [0, 1] *)
Definition cum (t : nat) (i : Fin k) : R := sum_range (fun s => x s i) t.
Definition potential (eta : R) (t : nat) : R := sum_fin k (fun i => exp (eta * cum t i)).
Definition hedge_weight (eta : R) (t : nat) (i : Fin k) : R
  := exp (eta * cum t i) / potential eta t.
Definition hedge_reward (eta : R) (n : nat) : R
  := sum_range (fun t => sum_fin k (fun i => hedge_weight eta t i * x t i)) n.
Lemma potential_pos (eta : R) (t : nat) : 0 < potential eta t.
Lemma potential_step (eta : R) (t : nat)
  : potential eta (S t)
    = potential eta t * sum_fin k (fun i => hedge_weight eta t i * exp (eta * x t i)).
Lemma ln_potential_le (eta : R) (n : nat)
  : ln (potential eta n) ≤ ln (INR k) + eta * hedge_reward eta n + INR n * (eta * eta) / (2 * 4).
Lemma cum_le_ln_potential (eta : R) (n : nat) (i : Fin k) : eta * cum n i ≤ ln (potential eta n).
Theorem hedge_regret (eta : R) (he : 0 < eta) (n : nat) (i : Fin k)
  : cum n i - hedge_reward eta n ≤ ln (INR k) / eta + eta * INR n / (2 * 4).
Corollary hedge_regret_tuned (hk2 : (1 < k)%nat) (n : nat) (hn : (0 < n)%nat) (i : Fin k)
  : cum n i - hedge_reward (sqrt (2 * 4 * ln (INR k) / INR n)) n ≤ sqrt (INR n * ln (INR k) / 2).
```

**Already in Quince.**

- `Analysis/HoeffdingBound.exp_chord` and `hoeffding_chord` are step
  3's two halves; the measure-theoretic `SubGaussian.hoeffding_lemma`
  is the same argument and the model.
- `MDP/BanditSoftmax.bandit_pi` is the same softmax over a listed
  support, with `bandit_pi_sum` and `bandit_pi_nonneg`. Reusing it
  needs `Learning/` to import `MDP/` (a layer-table decision); otherwise
  state `hedge_weight` over `Fin k` as above.
- `Analysis/Ln.ln_le`, `ln_mult`, `ln_exp`, `exp_ln`; `Analysis/Sqrt`.

**Obstacles.**

- Numerals: `8` and `16` are `2 * 4` and `4 * 4` in `hierarchy_scope`
  (`pitfalls.md`, Notations).
- `ln k > 0` needs `k ≥ 2` for the tuned rate; for `k = 1` the regret
  is `0` and `η` may be anything.
- Defect S5-8 (axiomatic `exp`, `ln`).

**Split.** One batch: `Learning/Hedge`.

**Checked against.** Lattimore and Szepesvári, free online edition,
pp. 152–153, 156–158 (text, and the rendered pp. 157, 158); the
constants of step 5 computed here; the statements typechecked at
`05b6a89`.

## Online learning and bandits (b)

**Landed (b1), 2026-11-01.** The map row is split into (b1)-(b4), as
the Split below asks. `Probability/SubGaussian` has `subgaussian_scal`.
`Learning/ExploreCommit` has `ind`, `explore_mean`, `commit`,
`etc_action`, `etc_count`, `gap`, `explore_gap_subgaussian`;
`ExploreCommitRegret` has `prob_commit_le`, `etc_count_split`,
`expect_etc_count`, `etc_regret` (any measurable argmax `c`) and
`etc_regret_fin_argmax`; `MeasurableArgmax` has `fin_argmax_succ` and
`measurable_fin_argmax` (split by S20-6, 2026-11-05); `measurable_iff`
and `measurable_fin_meet` are `Measure/SigmaAlgebra`'s (since the 2026-11-01 fix of S13-14). The schedule is a parameter `arm` with the
hypothesis that each arm has `m` plays among the first `m (k + 1)`
rounds; the round robin `t mod (k + 1)` is not built as an instance
(`nat_mod_unique` would give its count). `explore_mean` sums
`ind (arm t = i) * f t x` over all of those rounds, so the gap is one
`sum_range` of `c_t (f t - μ_{arm t})` and `subgaussian_sum` applies
directly. For (b2)-(b3), `fin_argmax_succ` unfolds one step of
`fin_argmax` in terms of `Rle_lt_dec`; `cbn` on `fin_argmax` prints its
whole `nat_rect`, so rewrite with it and then `change` the goal.

**Landed (b2), 2026-11-01.** `Learning/UCB` has `stack_mean`,
`ucb_index` (with `δ` a section variable, so `ucb_index delta y i s`),
`unplayed`, `ucb_choice`, `bump`, `ucb_counts`, `ucb_arm`,
`sum_fin_bump`, `ucb_counts_sum`, `ucb_counts_le`,
`ucb_choice_unplayed`, `ucb_choice_played` and `ucb_good_event`. The
book's index `∞` at count `0` is the rule "play an unplayed arm first":
`ucb_choice` takes `z`, the `fin_argmax` of `unplayed c` (`1` at count
`0`), and plays `z` if its count is `0`, else the `fin_argmax` of the
index. `ucb_good_event` takes `mu_best : R` and states `h1`, `h2` with
`ucb_index`, where the lemma list below takes `mu` and spells the index
out. For (b3): the counts are
`ucb_counts delta (table x) t i`, by recursion on `t`, with
`ucb_counts (S t) = bump (ucb_counts t) (ucb_arm t)` by `cbn
[ucb_counts]`; measurability of the count goes through `ucb_choice`,
which compares the measurable `unplayed` indicator and the indices
through two `fin_argmax`, so `MeasurableArgmax.measurable_fin_argmax`
applies to each. A real `/ 1 = 1`
and `INR 1 ≠ 0` go through `field_paths` with `Rlt_Req_neq'` and
`INR_S_pos 0`.

**Landed (b3), 2026-11-01.** In three files. `Learning/UCBCounts`
has `table` (`table x i s = rw i s x`), `measurable_at_level` (a
bounded `nat`-valued `f` with measurable levels makes
`x ↦ h (f x) x` measurable; since the 2026-11-01 fix of S13-15 it is
`Measure/MeasurableSelect`'s `measurable_select` at `FinNat (S N)`, and
`sum_range_ind_eq` is gone),
`measurable_index`, `measurable_ucb_arm`, `measurable_counts` (the
levels `{T_j(t) = v}`, by induction on `t`) and `measurable_count`.
`Learning/UCBTails` has `stack_mean_subgaussian` (proxy `/ INR s`),
`prob_index_low`, `prob_index_high` and `expect_count_le`, which is
(7.9) for any `δ ∈ (0, 1]`, `u ≥ 1` and `ε ≥ 0` with
`√(2 ln (1/δ)/u) ≤ Δ_i - ε`. `Learning/UCBRegret` has
`ucb_arm_regret` and `ucb_regret`, the statement proposed below with
`gap mu best i` for `mu best - mu i`. The arms' sequences `rw i` are
each `IndependentRVSeq`; independence across arms is not assumed.
`sum_range_const` and `sum_range_minus_const` state `of_nat`, which
`INR_of_nat` turns into `INR`; `INR 1` is `1 + 0` by `change`, not
`1`. For (b4): the expected counts are
`expectation P (fun x => INR (ucb_counts delta (table k rw x) n i))`.
The book's Theorem 7.2 (p. 108), the gap-free bound
`R_n ≤ 8 √(n k log n) + 3 Σ Δ_i`, follows from `ucb_arm_regret` and
`ucb_counts_sum`: map row (b5). Its proof splits the arms at a
threshold `Δ`, bounds `Σ_{Δ_i < Δ} Δ_i T_i(n) ≤ n Δ`, and takes
`Δ = √(16 k ln n / n)` (p. 108, rendered page read 2026-11-01); its
`k` is the number of arms, `S k` here.

**Landed (b5), 2026-11-01.** `Learning/UCBGapFree` has
`expect_counts_sum` (`Σ_i E T_i(n) = n`, through
`FiniteLebesgue.integral_sum_fin`, as `expectation` unfolds to
`integral (pmeasure P)`), `ucb_arm_threshold` (for any `D > 0`,
`Δ_i E T_i(n) ≤ D E T_i(n) + 3 Δ_i + 16 ln n / D`, by cases on
`D ≤ Δ_i`), `ucb_regret_threshold` (the book's middle line,
`n D + 16 K ln n / D + 3 Σ Δ_i`) and `ucb_regret_gap_free`, Theorem 7.2
for the pseudo-regret with `K = INR (S k)`. The book's
`Δ = √(16 K ln n / n)` is taken as `4 s / n` with `s = √(n K ln n)`,
so that `field_paths` and `sqrt_sqrt` close both halves without a
square root of a quotient. `rewrite sum_fin_plus` without its function
arguments also splits `gap mu best i`, which unfolds to a sum: give the
first function explicitly.

**Landed (b4a), 2026-11-04.** The map row (b4) is split into (b4a),
UCB, and (b4b), ETC. `Learning/StackRun` has a run whose choice
`ch t c` depends on the round and the counts (`play_counts`,
`play_arm`, `stack_reward`, `play_counts_sum`) and
`stack_reward_below`: `Σ_{t<n} X_t = Σ_i Σ_{s<n} 1{s < T_i(n)} y_i s`.
`Learning/UCBLocal` has `ucb_reward`, `ucb_reward_below`,
`ucb_counts_local` (runs on tables agreeing below the counts agree) and
`ucb_count_gt_local`. `Learning/UCBEntry` takes the stacks as one
independent sequence `Z` with arm `i`'s `s`-th entry `Z (enc i s)`,
`enc` injective, and has `gt_ind_independent` (`1{s < T_i(n)}` is a
function of `table_off`, the table with the other entries, so it lies
in `measurable_generated (select_event Z (all_but (enc i s)) N)`).
`Learning/UCBDecomposition` has `ucb_regret_decomposition` (Lemma 4.5)
and `ucb_regret_bound`
(Theorem 7.1 for the regret, with `independent_seq_inj` giving
`UCBRegret`'s per-arm independence).
Universes: build the generated σ-algebra's measurability in lemmas of
their own (`measurable_table_off`, `measurable_gt_ind_off`), not in an
`assert` or after `set`; the constant `0` there by `measurable_iff`
with `measurable_top`/`measurable_bot`, not `measurable_real_const`;
and the identity on the entry's side through `borel_continuous_R`, not
`measurable_idmap`, when `independent_product` takes the independence.

**Landed (b4b), 2026-11-04.** `Learning/StackRegret` has Lemma 4.5
for any stack run given, for each `(n, i, s)`, the integrability of
`1{s < T_i(n)}` and `E[1{s < T_i(n)} X_{s,i}] = μ_i E 1{s < T_i(n)}`
(`stack_expected_reward`, `stack_regret_decomposition`);
`UCBDecomposition.ucb_regret_decomposition` now goes through it, and
`ucb_expected_reward` is gone. `Learning/ETCStack` has `sched_choice`,
`stack_commit`, `etc_choice`, `sched_reward`, `sched_inj`,
`explore_mean_stack`, `commit_stack` and `etc_count_stack`;
`Learning/ETCEntry` has `measurable_etc_gt`, `etc_gt_off`,
`etc_gt_const` and `etc_gt_independent`; `Learning/ETCDecomposition`
has `etc_regret_decomposition` and `etc_regret_bound` (Theorem 6.1 for
the regret). ETC's commit reads only the entries below `m`, so for
`s ≥ m` the event `{s < T_i(n)}` is measurable for the other terms, and
for `s < m` it does not depend on the outcome. `measurable_select` takes
the levels of the commit with another `Build_HProp` instance than
`measurable_fin_argmax` gives: bridge them with `measurable_iff`.
`INR_inj` is in `Reals/Archimedean` since this batch.

**Statements.** Lattimore and Szepesvári (2020), free online edition:

- Definition 5.2, p. 77: `X` is `σ`-subgaussian when
  `E e^{λX} ≤ e^{λ²σ²/2}` for all `λ`, which is Quince's
  `SubGaussian P f σ²`. Lemma 5.4, p. 78: `cX` is `|c|σ`-subgaussian,
  sums of independent ones add `σ²`; Corollary 5.5, p. 78: the mean of
  `n` independent `σ`-subgaussian variables deviates by `ε` with
  probability at most `e^{-nε²/(2σ²)}`.
- Lemma 4.5, p. 62: `R_n = Σ_a Δ_a E[T_a(n)]`.
- Section 4.6, p. 65: the random table and reward-stack models,
  `X_t = X_{T_{A_t}(t), A_t}`.
- Theorem 6.1, p. 92 (ETC with `1 ≤ m ≤ n/k` on 1-subgaussian arms):
  `R_n ≤ m Σ_i Δ_i + (n - mk) Σ_i Δ_i exp(-m Δ_i² / 4)`.
- Theorem 7.1, p. 105 (UCB with `δ = 1/n²`):
  `R_n ≤ 3 Σ_i Δ_i + Σ_{i : Δ_i > 0} 16 log(n) / Δ_i`. Its proof uses
  the reward-stack model and the good event `G_i` (pp. 105–107).

**Route.**

1. Bound the pseudo-regret `Σ Δ_i E T_i(n)` first; Lemma 4.5 (regret
   equals it) is a separate step (see Split).
2. ETC on the canonical model of its exploration phase. One
   independent sequence `f` with round `t` exploring arm
   `t mod (k + 1)`. The explore means are weighted sums of the `f t`,
   so `μ̂_i - μ_i - (μ̂_* - μ_*)` is sub-Gaussian with proxy `2/m`
   (`subgaussian_sum` after `subgaussian_scal`).
   `P(commit = i) ≤ P(μ̂_i ≥ μ̂_*)` and `subgaussian_tail` give
   `e^{-mΔ_i²/4}`. Then `T_i(n) = m + (n - m(k+1)) 1{commit = i}`.
3. UCB on the reward-stack model: a deterministic run `ucb_counts` on
   a table `y : Fin (S k) -> nat -> R`. The key lemma is
   deterministic: on `G_i` (the optimal arm's index above `μ_*` at
   every count `s ≤ n`, and arm `i`'s index at count `u` below `μ_*`)
   `T_i(n) ≤ u`.
4. `P(G_iᶜ) ≤ n δ + e^{-u c² Δ_i² / 2}` needs, for each fixed count
   `s`, the tail of a stack prefix mean: `subgaussian_sum` within one
   arm's stack, a union over `s ≤ n`. Independence across arms is not
   used for the pseudo-regret.
5. `E T_i(n) ≤ u + n P(G_iᶜ)` and L-S's choice of `u` and `c = 1/2`
   give the theorem.

**Lemmas in build order.**

```coq
Lemma subgaussian_scal (f : X -> R) (s2 c : R) (h : SubGaussian P f s2)
  : SubGaussian P (fun x => c * f x) (c * c * s2).

(* ETC: mu : Fin (S k) -> R; f : nat -> X -> R measurable, IndependentRVSeq P f *)
Definition arm_of (t : nat) : Fin (S k).                       (* t mod (k + 1) *)
(* hsg : forall t, SubGaussian P (fun x => f t x - mu (arm_of t)) 1 *)
Definition explore_mean (m : nat) (i : Fin (S k)) (x : X) : R.  (* proposed *)
Definition commit (m : nat) (x : X) : Fin (S k)
  := (fin_argmax k (fun i => explore_mean m i x)).1.
Definition gap (i : Fin (S k)) : R := mu best - mu i.
Lemma explore_mean_gap_subgaussian (m : nat) (hm : (0 < m)%nat) (i : Fin (S k))
  : SubGaussian P (fun x => (explore_mean m i x - mu i) - (explore_mean m best x - mu best))
      (2 / INR m).
Lemma prob_commit_le (m : nat) (hm : (0 < m)%nat) (i : Fin (S k))
  : P (fun x => Build_HProp (commit m x = i)) ≤ exp (- (INR m * (gap i * gap i)) / 4).
Definition etc_count (m n : nat) (i : Fin (S k)) (x : X) : R
  := INR m + (INR n - INR m * INR (S k)) * (if dec (commit m x = i) then 1 else 0).
Theorem etc_regret (m n : nat) (hm : (0 < m)%nat) (hmn : INR m * INR (S k) ≤ INR n)
  : sum_fin (S k) (fun i => gap i * expectation P (etc_count m n i))
    ≤ INR m * sum_fin (S k) gap
      + (INR n - INR m * INR (S k))
        * sum_fin (S k) (fun i => gap i * exp (- (INR m * (gap i * gap i)) / 4)).

(* UCB, deterministic part: k : nat, delta : R *)
Definition stack_mean (y : Fin (S k) -> nat -> R) (i : Fin (S k)) (s : nat) : R
  := sum_range (y i) s / INR s.
Definition ucb_counts (y : Fin (S k) -> nat -> R) (t : nat) : Fin (S k) -> nat.  (* proposed *)
Lemma ucb_counts_sum (y : Fin (S k) -> nat -> R) (t : nat)
  : sum_fin (S k) (fun i => INR (ucb_counts y t i)) = INR t.
Lemma ucb_good_event (y : Fin (S k) -> nat -> R) (mu : Fin (S k) -> R)
  (best i : Fin (S k)) (n u : nat) (hu : (0 < u)%nat)
  (h1 : forall s, (0 < s)%nat -> (s <= n)%nat
        -> mu best < stack_mean y best s + sqrt (2 * ln (/ delta) / INR s))
  (h2 : stack_mean y i u + sqrt (2 * ln (/ delta) / INR u) < mu best)
  : (ucb_counts y n i <= u)%nat.

(* UCB, probabilistic part: rw : Fin (S k) -> nat -> X -> R measurable, each
   rw i an IndependentRVSeq, rw i s - mu i 1-subgaussian *)
Definition table (x : X) : Fin (S k) -> nat -> R := fun i s => rw i s x.
Lemma measurable_ucb_count (delta : R) (n : nat) (i : Fin (S k))
  : IsMeasurableMap (fun x => INR (ucb_counts k delta (table x) n i)).
Theorem ucb_regret (n : nat) (hn : (1 < n)%nat)
  : sum_fin (S k) (fun i => (mu best - mu i)
      * expectation P (fun x => INR (ucb_counts k (/ (INR n * INR n)) (table x) n i)))
    ≤ 3 * sum_fin (S k) (fun i => mu best - mu i)
      + sum_fin (S k) (fun i => match Rle_lt_dec (mu best - mu i) 0 with
                                 | inl _ => 0
                                 | inr _ => 4 * 4 * ln (INR n) / (mu best - mu i)
                                 end).
```

**Already in Quince.**

- `SubGaussian.SubGaussian` (L-S's definition exactly),
  `subgaussian_tail`, `subgaussian_opp`, `chernoff`;
  `Hoeffding.subgaussian_sum`, `independent_seq_compose`;
  `UnionBound.prob_union_upto_le`.
- `Analysis/FiniteArgmax.fin_argmax` (ties to a fixed arm, computably)
  for `commit` and for UCB's choice.
- `IndependentSelection.generated_block_independent` and
  `generated_select_independent` (with `IndependentLeaveOut.all_but`)
  for Lemma 4.5 (Split).

**Obstacles.**

- There is no `subgaussian_scal` (L-S Lemma 5.4 (b)); it is a
  substitution `λ ↦ cλ` in the definition.
- `explore_mean` and `ucb_counts` are left abstract above; define them
  by recursion on the round with `fin_argmax`, and prove the
  measurability of the counts (`measurable_ucb_count`). Each count is
  a finite case split on comparisons of measurable functions.
- Lemma 4.5 in the stack model needs `E[X_{s,i} 1{A_t = i, T_i(t-1) = s}]
  = μ_i P(A_t = i, T_i(t-1) = s)`. The event depends only on entries
  other than `(s, i)` and on none after them in arm `i`'s stack, and
  showing it measurable for the leave-one-out σ-algebra is the work.
  That needs one independent family over all `(i, s)`; the reindexing
  is `Probability/IndependentReindex` since 2026-11-04, and (b4a) uses
  the event `{s < T_i(n)}` in place of `{A_t = i, T_i(t-1) = s}`.
- LeanBandits was not read for this hint.

**Split.** (b1) ETC's pseudo-regret; (b2) UCB's deterministic run and
good-event lemma; (b3) UCB's pseudo-regret; (b4) Lemma 4.5 for both
policies, with the reindexing lemma. Four batches; (b4) may wait.

**Checked against.** Lattimore and Szepesvári, free online edition,
pp. 62, 65, 77–78, 92, 105 (text, and the rendered pp. 78, 92, 105);
the statements typechecked at `05b6a89`.

## Online learning and bandits (b1b)

**Statements.** Lattimore and Szepesvári (2020), free online edition.
`X` is `σ`-subgaussian when `E[exp(λX)] ≤ exp(λ²σ²/2)` for all `λ ∈ ℝ`
(Definition 5.2, p. 77); Quince's `SubGaussian P f s2` is this with the
proxy `s2 = σ²` and the integrability of every `exp(λ f)` made explicit.

- F1 (Lemma 5.4 (a), p. 78). If `X` is `σ`-subgaussian, `E[X] = 0`.
- F2 (Lemma 5.4 (a), p. 78). `V[X] ≤ σ²`.

The book leaves the proof as Exercise 5.7 (p. 82), with the hint to use
Taylor series. (b) is `SubGaussian.subgaussian_scal` and (c) is
`Hoeffding.subgaussian_sum` (two variables as the first two terms of an
independent sequence padded with `0`), as the row says.

**Route.** No Taylor series: two pointwise inequalities and a choice of
`λ` do it.

1. Pointwise: `1 + y ≤ e^y` (`exp_ineq1_le`), `e^u - 1 ≤ u e^u`
   (`exp_tangent` at `m = u`, `x = 0`), and
   `2 + y² ≤ e^y + e^{-y}` (L1). For L1 at `y ≥ 0`, apply
   `MeanValue.deriv_compare` twice: `2y ≤ e^y - e^{-y}` from
   `2 ≤ e^y + e^{-y}` (sum of `exp_ineq1_le` at `y` and `-y`), then
   `2 + y² ≤ e^y + e^{-y}`; for `y < 0` use evenness.
2. The proxy is non-negative (L3): at `λ = ±1`,
   `2 ≤ E e^f + E e^{-f} ≤ 2 e^{σ²/2}`, so `exp 0 ≤ exp (σ²/2)`.
3. Integrability (L4): `|f| ≤ e^f + e^{-f}`
   (`abs_le_exp_plus_exp_neg`) and `f² ≤ e^f + e^{-f}` (L1) dominate `f`
   and `f²` by an integrable function (`integrable_dominated`).
4. Mean (L5, L6): integrate `1 + λf ≤ e^{λf}` to get
   `λ E f ≤ e^u - 1 ≤ u e^u` with `u = λ²σ²/2`, so for `λ > 0`,
   `E f ≤ (λσ²/2) e^{λ²σ²/2}` (L5). If `m = E f > 0`, take
   `λ = t/(1 + σ²)` with `t = min(1, m)`: then `λ²σ² ≤ 1`,
   `e^{λ²σ²/2} ≤ e^{1/2} ≤ 2` (`exp_mult_1_sub_le` at `1/2`), and L5 gives
   `m ≤ λσ² = tσ²/(1 + σ²) < t ≤ m`. The case `m < 0` is the same for
   `-f` (`subgaussian_opp`). Decide the sign with `Rle_lt_dec`.
5. Variance (L7, L8): integrate L1 at `λf` and use step 2's bound on both
   tails: `2 + λ² E f² ≤ 2 e^u`, so `E f² ≤ σ² e^u` (L7). If
   `v = E f² > σ²`, take `λ = min(1, (v - σ²)/(v(1 + σ²)))`; then
   `u ≤ λσ²/2 < (v - σ²)/v`, and with `e^u ≤ 1/(1 - u)` this gives
   `σ² e^u < v`. Finally `variance P f = E f² - (E f)² = E f²` by
   `variance_formula` and F1.

Tests, by hand. A Rademacher sign (`±1`, each with probability `1/2`)
is 1-subgaussian (L-S Example 5.6 (b), pp. 78-79), has mean 0 and variance 1,
so F2 holds with equality. L1 at `y = 1` and `y = 2`: `3 ≤ 3.086…` and
`6 ≤ 7.524…`. Step 4 at `m = 1/2`, `σ² = 1`: `λ = 1/4`, and L5's bound
is `0.125 e^{1/32} ≈ 0.129 < 1/2`, the contradiction. Step 5 at `v = 2`,
`σ² = 1`: `λ = 1/4`, `σ² e^u = e^{1/32} ≈ 1.032 < 2`.

**Lemmas in build order.**

L1, L2. Two exponential inequalities, for `Analysis/ExpBounds.v`.

```coq
Lemma cosh_ge_quadratic (y : R) : 2 + y * y ≤ exp y + exp (- y).
Lemma exp_sub_one_le (u : R) : exp u - 1 ≤ u * exp u.
```

L3-L8, in a new `Probability/SubGaussianMoments.v`, over
`` {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} ``.

```coq
Lemma subgaussian_proxy_nonneg (f : X -> R) (s2 : R) (h : SubGaussian P f s2) : 0 ≤ s2.

Lemma subgaussian_integrable (f : X -> R) `{!IsMeasurableMap f} (s2 : R)
  (h : SubGaussian P f s2)
  : IsIntegrable (pmeasure P) f * IsIntegrable (pmeasure P) (fun x => f x * f x).

Lemma subgaussian_mean_le (f : X -> R) `{!IsMeasurableMap f} (s2 : R)
  (h : SubGaussian P f s2) (lam : R) (hl : 0 < lam)
  : expectation P f ≤ lam * s2 / 2 * exp (lam * lam * s2 / 2).

Theorem subgaussian_mean (f : X -> R) `{!IsMeasurableMap f} (s2 : R)
  (h : SubGaussian P f s2)
  : expectation P f = 0.

Lemma subgaussian_square_le (f : X -> R) `{!IsMeasurableMap f} (s2 : R)
  (h : SubGaussian P f s2) (lam : R) (hl : 0 < lam)
  : expectation P (fun x => f x * f x) ≤ s2 * exp (lam * lam * s2 / 2).

Theorem subgaussian_variance (f : X -> R) `{!IsMeasurableMap f} (s2 : R)
  (h : SubGaussian P f s2)
  : variance P f ≤ s2.
```

**Already in Quince.**

- `Probability/SubGaussian.v`: `SubGaussian`, `subgaussian_opp`,
  `subgaussian_scal` (Lemma 5.4 (b)). The file header says a
  sub-Gaussian `f` "has mean zero", but no declaration proves it; F1 is
  new.
- `Probability/Hoeffding.v`: `subgaussian_sum` (Lemma 5.4 (c)).
- `Probability/MarkovIntegral.v`: `variance`, `variance_formula`.
- `Probability/LebesgueExpectation.v`: `expectation_plus`,
  `expectation_scal`, `expectation_mono`, `expectation_const`,
  `expectation_nonneg`. `Measure/Integrable.v`: `integrable_dominated`.
- `Analysis/Exp.v`: `exp_0`, `exp_ineq1_le`, `exp_tangent`,
  `exp_le_inv`, `abs_le_exp_plus_exp_neg`. `Analysis/ExpDerivative.v`:
  `exp_mult_1_sub_le`, `derivable_pt_lim_exp`. `Analysis/MeanValue.v`:
  `deriv_compare`.
- `Learning/SignAverage.v`: `cosh_le_exp`, the upper bound
  `(e^x + e^{-x})/2 ≤ e^{x²/2}`; L1 is the matching lower bound.

The row's prerequisite (b1) is present. Not blocked.

**Obstacles.**

- `SubGaussian` does not ask `f` measurable; the statements take
  `` `{!IsMeasurableMap f} `` (needed for `integrable_dominated`).
- The conclusions need no limit: steps 4 and 5 pick an explicit `λ`, so
  `ExcludedMiddle` enters only through `expectation`, which already asks
  for it, and the sign split is `Rle_lt_dec`.
- L5 and L7 divide by `λ > 0` or `λ²`; keep them as products until the
  end (`cfield_paths` with `Rlt_neq`).

**Split.** None: one session, two files.

**Faults in the source.** None found. The book gives no proof to check.

**Checked against.** Lattimore and Szepesvári, PDF pp. 86-88, 91 (text)
and the rendered PDF p. 87; the statements typechecked at `f34319d0`.

**Checked against.** Lattimore and Szepesvári, *Bandit Algorithms* (2020),
authors' free online edition, pp. 77, 79, 82 (page text), p. 78 (rendered
pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Online learning and bandits (b4d)

**Statements.** Lattimore and Szepesvári (2020), free online edition.

- The regret `R_n = n μ* - E[Σ_{t=1}^n X_t]` ((4.1), p. 60), with
  `μ* = max_a μ_a` attained (the standing assumption on p. 60), and
  `Δ_a = μ* - μ_a` (p. 62).
- `G(U) = E[Σ_{t=1}^n 1{A_t ∈ U}]` on a measurable action space
  `(A, 𝒢)` (p. 63).
- F1, F2 (Lemma 4.6, p. 63). "Provided that everything is well defined
  and appropriately measurable", `R_n = E[Σ_{t=1}^n Δ_{A_t}]` (F1)
  `= ∫_A Δ_a dG(a)` (F2).
- What makes it well defined is Section 4.7 (p. 66): `ν` a probability
  kernel from `(A, 𝒢)` to `(ℝ, 𝔅(ℝ))`, each `π_t` a kernel from
  `(Ω_{t-1}, ℱ_{t-1})` to `(A, 𝒢)`, the canonical measure by
  Ionescu-Tulcea (Theorem 3.3); Exercise 4.6 (p. 70) asks for (a) the
  well-definedness, (b) the proof of Lemma 4.6, (c) Proposition 4.8 in
  this setting.

**Block.** The row is listed over (b4c), which is absent, and F1 as the
canonical model gives it needs probability kernels, which Quince does
not have (no file in `theories/`, no row in `docs/concept-map`). F2
and F1 from the conditional mean are not blocked: the proof of Lemma 4.5
(p. 63) uses only that the expected reward in round `t`, given `A_t`, is
`μ_{A_t}`, and so can (b4d1) below. Report: (b4d1) can go now; (b4d2) is
blocked on kernels and on the canonical model of (b4c) or (b4e1).

**Route** (for (b4d1)).

1. `G` as a measure: the countable sum (`MeasureSum.measure_sum`) of the
   image measures `epushforward (act t) (pmeasure P)` for `t < n` and
   `0` after; `ismeasure_sum` and `ismeasure_epushforward` give L1.
2. L2: for measurable `g ≥ 0`, `lintegral_measure_sum` and
   `lintegral_pushforward` give `∫ g dG = Σ_{t<n} E g(A_t)` in
   `[0, ∞]`; with each `g ∘ A_t` integrable, read it back in `ℝ`
   (`integral_nonneg_eq`, `integral_sum_fin`-style linearity).
3. F1 (L3): linearity and the hypothesis `E X_t = E μ(A_t)`, which is the
   step the book takes from the conditional expectation.
4. F2 (L4): L2 at `g = Δ`, which is non-negative because `best` attains
   the maximum.

**Lemmas in build order** (b4d1), over
`` {Om : Type} `{IsSigmaAlgebra Om} (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P} {A : Type} `{Measurable A} `{!IsSigmaAlgebra A} (act : nat -> Om -> A) (mact : forall t, IsMeasurableMap (act t)) (n : nat) ``.

L1. The measure `G` (departure: rounds are `0, …, n-1`, as in
`StackRun`, where the book counts `1, …, n`).

```coq
Definition action_measure : (A -> HProp) -> ennreal
  := measure_sum (fun t U => if dec (t < n)%nat then epushforward (act t) (pmeasure P) U
                             else 0).
Global Instance ismeasure_action_measure : IsMeasure action_measure.
```

L2. Integrals against `G`.

```coq
Lemma integral_action_measure (g : A -> R) `{!IsMeasurableMap g} (hg : forall a, 0 ≤ g a)
  (ig : forall t, IsIntegrable (pmeasure P) (fun w => g (act t w)))
  : integral action_measure g
    = expectation P (fun w => sum_range (fun t => g (act t w)) n).
```

L3, L4. F1 and F2, with the context extended by
`(rew : nat -> Om -> R) (irew : forall t, IsIntegrable (pmeasure P) (rew t)) (mu : A -> R) `{!IsMeasurableMap mu} (best : A) (hbest : forall a, mu a ≤ mu best) (imu : forall t, IsIntegrable (pmeasure P) (fun w => mu (act t w))) (hcond : forall t, expectation P (rew t) = expectation P (fun w => mu (act t w)))`.
`hcond` is a departure: the book's hypothesis is the canonical model's
condition (b); (b4d2) derives `hcond` from it.

```coq
Theorem regret_action_sum
  : INR n * mu best - expectation P (fun w => sum_range (fun t => rew t w) n)
    = expectation P (fun w => sum_range (fun t => mu best - mu (act t w)) n).
Theorem regret_action_integral
  : expectation P (fun w => sum_range (fun t => mu best - mu (act t w)) n)
    = integral action_measure (fun a => mu best - mu a).
```

(b4d2), not typechecked, no kernel type to state it against: for a
probability kernel `ν` from `(A, 𝒢)` to `ℝ` with `∫ |x| ν_a(dx)` finite
and `a ↦ μ_a = ∫ x ν_a(dx)` measurable, and an outcome satisfying the
book's condition (b) in Section 4.7's sense, `E[X_t] = E[μ_{A_t}]` for
each `t ≤ n` (Exercise 4.6 (a), p. 70). With L3 this is Lemma 4.6 as
stated.

**Already in Quince.** `Measure/ChangeOfVariables.v`: `epushforward`,
`ismeasure_epushforward`, `lintegral_pushforward`,
`integral_pushforward`. `Measure/MeasureSum.v`: `measure_sum`,
`ismeasure_sum`, `lintegral_measure_sum`. `Measure/Pushforward.v`:
`pushforward`. `Learning/ExploreCommit.v`: `gap` (`mu best - mu i` on
`Fin (S k)`). Missing: probability kernels, the canonical model for a
measurable action space, Ionescu-Tulcea.

**Obstacles.**

- `μ* = sup_a μ_a` need not be attained on an uncountable `A`; the book
  assumes it is (p. 60), and the statements take `best` with `hbest`.
- Measurability of `a ↦ μ_a` for a kernel needs the kernel integral of a
  measurable function to be measurable, by simple approximation
  (`Measure/SimpleApproximation`); that is (b4d2)'s work.
- Universes for the countable sum and the image measures:
  `pitfalls.md`, Universes: measures and σ-algebras.

**Split.**

- (b4d1): L1-L4: Lemma 4.6 (p. 63) from the conditional mean, the
  definition of `G` (p. 63). File `Learning/ActionMeasure.v`. Not
  blocked.
- (b4d2): probability kernels (a record over explicit carriers in
  `Probability/`), the kernel mean, and `hcond` from the canonical
  model's condition (b) (Section 4.7, p. 66; Exercise 4.6 (a), (b),
  p. 70). Blocked on (b4c) or (b4e1) for the canonical model.

**Faults in the source.** None found in Lemma 4.6; it is stated under
an unspecified proviso, which the hypotheses above make precise.

**Checked against.** Lattimore and Szepesvári, PDF pp. 69-75, 78-79
(text), the rendered PDF pp. 72, 75 and 79; the (b4d1) statements typechecked
at `f34319d0`.

**Checked against.** Lattimore and Szepesvári, *Bandit Algorithms* (2020),
authors' free online edition, pp. 48, 60, 62 (page text), pp. 63, 66, 70
(rendered pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Online learning and bandits (b4e)

**Statements.** Lattimore and Szepesvári (2020), free online edition,
section 4.6 (pp. 63-65).

- Histories: `Ω_t = ([k] × ℝ)^t`, `ℱ_t = 𝔅(Ω_t)`, `A_t`, `X_t` the
  coordinates (p. 64).
- Definition 4.7 (p. 64): a policy is `(π_t)_{t=1}^n`, `π_t` a
  probability kernel from `(Ω_{t-1}, ℱ_{t-1})` to `([k], 2^{[k]})`.
- Conditions (p. 64): (a) the conditional distribution of `A_t` given
  `A_1, X_1, …, A_{t-1}, X_{t-1}` is `π_t(· | A_1, …, X_{t-1})` almost
  surely; (b) the conditional distribution of `X_t` given
  `A_1, X_1, …, A_t` is `P_{A_t}` almost surely.
- F1 (Proposition 4.8, p. 64). If two probability measures `ℙ`, `ℚ` on
  any `(Ω, ℱ)` both satisfy (a) and (b) for random variables
  `A_1, X_1, …, A_n, X_n` (`A_t ∈ [k]`, `X_t ∈ ℝ`), the laws of the
  outcome under `ℙ` and `ℚ` agree (Exercise 4.2, p. 69).
- F2 ((4.7), p. 65). For `λ` `σ`-finite with every `P_i ≪ λ` and
  `p_i = dP_i/dλ`, the density
  `p_{νπ}(a_1, x_1, …, a_n, x_n) = Π_{t=1}^n π(a_t | a_1, x_1, …, a_{t-1}, x_{t-1}) p_{a_t}(x_t)`
  against `(ρ × λ)^n`, `ρ` counting measure, defines `ℙ_{νπ}`, which
  satisfies (a) and (b) (Exercise 4.3, p. 69).
- F3 (p. 65 and Exercise 4.4, p. 69). The random table model
  (`X_t = X_{t,A_t}`) and the reward-stack model
  (`X_t = X_{T_{A_t}(t), A_t}`), with `(X_{si})` independent and `X_{si}`
  of law `P_i`, satisfy (b), so by F1 they give the outcome the canonical
  law.

**Block.** The row is listed over (b4c), which is absent. F1 does not
use Lemma 4.5; it needs only the history space, the policies and
conditions (a) and (b), which (b4c) is also to define. Report: (b4e1) is
not blocked mathematically; whichever of (b4c) and (b4e1) lands first
defines them and the other imports them. (b4e2) and (b4e3) need (b4e1).

**Route** (short, for (b4e1)).

1. For `[k]` finite, a kernel to `[k]` is a family `π(i | h)` of
   measurable functions, non-negative, summing to 1 over `i`. Restate
   (a) and (b) without regular conditional distributions, on purpose:
   (a) `ℙ(H_{t-1} ∈ C, A_t = i) = E_ℙ[1_C(H_{t-1}) π_t(i | H_{t-1})]`;
   (b) `ℙ(H_{t-1} ∈ C, A_t = i, X_t ∈ B) = P_i(B) ℙ(H_{t-1} ∈ C, A_t = i)`,
   for all measurable `C`, `B`. For a finite action set these say what
   the book's (a) and (b) say, since `σ(H_{t-1})` consists of the sets
   `H_{t-1}^{-1}(C)`.
2. Induction on `t`: if `H_{t-1}` has one law under `ℙ` and `ℚ`, the two
   laws of `(H_{t-1}, (A_t, X_t))` agree on the rectangles
   `C × ({i} × B)`, by (a), (b) and the change of variables of
   `E[1_C(H) π(i | H)]` to the law of `H`. Any measurable `E` of
   `[k] × ℝ` is the finite union of `{i} × E_i` with measurable sections
   (`ProductSigma`), so the laws agree on the π-system of rectangles,
   then everywhere by `measure_unique`.

**Lemmas** (b4e1). The one-round step typechecks, over
`` `{HasTrChoice 0 nat} {Om : Type} `{IsSigmaAlgebra Om} (P Q : (Om -> HProp) -> R) `{!IsProbabilityMeasure P} `{!IsProbabilityMeasure Q} {Hs : Type} `{Measurable Hs} `{!IsSigmaAlgebra Hs} (k : nat) (h : Om -> Hs) `{!IsMeasurableMap h} (a : Om -> Fin (S k)) (x : Om -> R) `{!IsMeasurableMap x} (pol : Fin (S k) -> Hs -> R) (mpol : forall i, IsMeasurableMap (pol i)) (nu : Fin (S k) -> (R -> HProp) -> R) (pnu : forall i, IsProbabilityMeasure (nu i)) ``,
with `Fin (S k)` given `measurable_discrete` locally:

```coq
Definition protocol_action (M : (Om -> HProp) -> R) : Type
  := forall (i : Fin (S k)) (C : Hs -> HProp), is_measurable C ->
       M (fun w => Build_HProp (C (h w) * (a w = i))%type)
       = integral (pmeasure M) (fun w => rind (preimage h C) w * pol i (h w)).

Definition protocol_reward (M : (Om -> HProp) -> R) : Type
  := forall (i : Fin (S k)) (C : Hs -> HProp) (B : R -> HProp), is_measurable C ->
       is_measurable B ->
       M (fun w => Build_HProp (C (h w) * (a w = i) * B (x w))%type)
       = nu i B * M (fun w => Build_HProp (C (h w) * (a w = i))%type).

Lemma protocol_law_step
  (hP : forall C, is_measurable C -> pushforward h P C = pushforward h Q C)
  (aP : protocol_action P) (aQ : protocol_action Q)
  (bP : protocol_reward P) (bQ : protocol_reward Q)
  (E : Hs * (Fin (S k) * R) -> HProp)
  (mE : @is_measurable _ (@measurable_prod Hs (Fin (S k) * R) _
                            (@measurable_prod (Fin (S k)) R _ _)) E)
  : P (fun w => E (h w, (a w, x w))) = Q (fun w => E (h w, (a w, x w))).
```

Not typechecked, for want of the history type: the history space
`hist 0 = Unit`, `hist (S t) = hist t * (Fin (S k) * R)` with its
product σ-algebra by recursion (the "built from the left" shape of
`Probability/BernoulliHistory`'s `hist`), the policy record, and F1 as
the iteration of `protocol_law_step`. The policy's laws (`0 ≤ π`,
`Σ_i π(i | h) = 1`) are not used by the step.

**Already in Quince.** `Measure/ProductSigma.v`: `measurable_prod`,
`ispisystem_rectangle`, the sections' measurability.
`Measure/MeasureUnique.v`: `measure_unique` (under `HasTrChoice 0 nat`).
`Measure/Pushforward.v`: `pushforward`; `Measure/ChangeOfVariables.v`:
`integral_pushforward`. `Measure/SigmaAlgebra.v`: `measurable_discrete`.
`Measure/IndicatorReal.v`: `rind`. For F2: `Measure/ProductMeasure.v`
(`prod_measure`), `Measure/RadonNikodym.v` (`radon_nikodym`, under
`HasTrChoice 0 nat`), `Measure/Tonelli.v`. For F3:
`Probability/OptionalStopping.v` (`optional_stopping`, the book's hint
for the stack model) and `Learning/UCBEntry.v`'s
`gt_ind_independent`, which already proves the independence F3 needs
for UCB's stack. Missing: the history type, policies, conditions (a)
and (b), and an `n`-fold product of `ρ × λ`.

**Obstacles.**

- `HasTrChoice 0 nat` in a section `Context` is rigid; give each lemma
  its own binder (`pitfalls.md`, Universes: measures and σ-algebras,
  "Integrals and choice on `R`"), and expect the generated σ-algebra's
  level issues there ("Generated σ-algebras").
- The random table model as the book builds it, `Ω = ℝ^{nk}` with `A_t`
  `ℱ_{t-1}`-measurable (p. 65), carries no randomness for the policy, so
  it realises only deterministic policies. F3 therefore holds for a
  policy that is a function of the history; a randomised `π` needs an
  extra independent coordinate. State F3 for deterministic policies, as
  Quince's UCB and ETC are, and say so.
- F2's density needs every `P_i ≪ λ`; the book's choice `λ = Σ_i P_i`
  (p. 65) always works.

**Split.**

- (b4e1): the history space, policies (Definition 4.7, p. 64), conditions
  (a) and (b) in the form of route step 1, Proposition 4.8 (p. 64).
  Files `Learning/BanditHistory.v`, `Learning/BanditLaw.v`. Shared with
  (b4c).
- (b4e2): (4.7) (p. 65): the `n`-fold product `(ρ × λ)^n`, the density,
  and that `ℙ_{νπ}` satisfies (a) and (b) (Exercise 4.3, p. 69). Needs
  (b4e1).
- (b4e3): the random table and reward-stack models (p. 65) satisfy (a)
  and (b) for a deterministic policy, so give the canonical law
  (Exercise 4.4, p. 69). Needs (b4e1).

**Faults in the source.**

- (4.7) and the Bernoulli display above it (pp. 64-65) write
  `π(a_t | …)` for `π_t(a_t | …)`; the policy is a sequence (Definition
  4.7). Read on the rendered PDF pp. 73-74.
- Exercise 4.4 asks only for condition (b); F1 needs (a) as well, and
  (a) holds for the table model only for deterministic policies (see
  Obstacles). Read on PDF p. 78 (text) and the rendered PDF p. 74.

**Checked against.** Lattimore and Szepesvári, PDF pp. 72-75, 78-79
(text), the rendered PDF pp. 72-75; the step typechecked at `f34319d0`.

**Checked against.** Lattimore and Szepesvári, *Bandit Algorithms* (2020),
authors' free online edition, pp. 64–65 (rendered pages), p. 69 (page text).
The Quince declarations named were found by `git grep` at `5b0ed38c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Online learning and bandits (b5b)

**Skip rule.** The proof of Theorem 7.2 (p. 108) is complete except at
`n = 1`, and Quince has every piece: `UCBGapFree.ucb_regret_gap_free`
(Theorem 7.2 for the pseudo-regret, `n ≥ 2`) and
`UCBDecomposition.ucb_regret_decomposition` (Lemma 4.5 for UCB). A
session composes them as `ucb_regret_bound` composes Theorem 7.1.

**Statement.** F1 (Theorem 7.2, p. 108). UCB with `δ = 1/n²` on a
1-subgaussian `k`-armed bandit has
`R_n ≤ 8 √(n k log n) + 3 Σ_{i=1}^k Δ_i`. In Quince `K = S k` arms and
the regret is `n μ* - E[Σ_{t<n} X_t]` on the reward-stack model.

**Notes.**

1. `n ≥ 2`: rewrite with `ucb_regret_decomposition` and apply
   `ucb_regret_gap_free`; each arm's stack is independent by
   `independent_seq_inj`. The scratch file proves this (shown below).
2. `n = 1`: the right-hand side is `3 Σ_i Δ_i`, since `ln 1 = 0` and
   `√0 = 0` (`ln_1`, `sqrt_0`; `INR 1` is `1 + 0` up to `change`, so
   rewrite it to `1` before `ln_1`). The pseudo-regret is at most
   `Σ_i Δ_i`, since `T_i(1) ≤ 1` (`ucb_counts_le`) and `Δ_i ≥ 0`. Then
   the decomposition at `n = 1`.
3. Test by hand at `n = 1`, two arms with means `1` and `0`: UCB plays
   an unplayed arm (`ucb_choice`, through `fin_argmax` of `unplayed`), so
   `R_1` is `0` or `1`, and either is at most `3 Σ_i Δ_i = 3`.

**Lemmas** (proposed file `Learning/UCBGapFreeRegret.v`, context that of
`UCBDecomposition`'s section `Bound`; `regret n` abbreviates
`INR n * mu best - expectation P (fun x => sum_range (ucb_reward (/ (INR n * INR n)) (table k (stack_rw k Z enc) x)) n)`).

```coq
Lemma ucb_regret_gap_free_ge_two (n : nat) (hn : (1 < n)%nat)
  : regret n
    ≤ 8 * sqrt (INR n * INR (S k) * ln (INR n)) + 3 * sum_fin (S k) (gap mu best).
Proof.
  rewrite (ucb_regret_decomposition P k Z mZ hZ enc henc mu iZ hmu _ best n).
  refine (ucb_regret_gap_free P k mu best hbest (stack_rw k Z enc) (fun i s => mZ _) _ hsg n hn).
  intro i. exact (independent_seq_inj P Z hZ (enc i) (fun s s' e => snd (henc _ _ _ _ e))).
Qed.

Lemma ucb_gap_free_rhs_one
  : 8 * sqrt (INR 1 * INR (S k) * ln (INR 1)) + 3 * sum_fin (S k) (gap mu best)
    = 3 * sum_fin (S k) (gap mu best).

Lemma ucb_pseudo_regret_one
  : sum_fin (S k) (fun i => gap mu best i
      * expectation P (fun x => INR (ucb_counts (/ (INR 1 * INR 1))
                                       (table k (stack_rw k Z enc) x) 1 i)))
    ≤ sum_fin (S k) (gap mu best).

Theorem ucb_regret_gap_free_bound (n : nat) (hn : (0 < n)%nat)
  : regret n
    ≤ 8 * sqrt (INR n * INR (S k) * ln (INR n)) + 3 * sum_fin (S k) (gap mu best).
```

**Already in Quince.** `Learning/UCBGapFree.v`: `ucb_regret_gap_free`,
`expect_counts_sum`. `Learning/UCBDecomposition.v`:
`ucb_regret_decomposition`, `ucb_regret_bound` (the model to copy).
`Learning/UCB.v`: `ucb_counts_le`, `ucb_counts_sum`.
`Probability/IndependentReindex.v`: `independent_seq_inj`.
`Analysis/Ln.v`: `ln_1`; `Analysis/Sqrt.v`: `sqrt_0`. Prerequisites
(b4a) and (b5) are present. Not blocked.

**Faults in the source.** Proof of Theorem 7.2 (p. 108, rendered PDF
p. 117): it fixes `Δ > 0` and then takes `Δ = √(16 k log(n)/n)`, which
is `0` at `n = 1`, where the middle term `16 k log(n)/Δ` is `0/0`. The
theorem still holds at `n = 1`, by note 2; that is why the row names
`n = 1`.

**Checked against.** Lattimore and Szepesvári, PDF p. 117 (rendered);
the statements typechecked at `f34319d0`, the `n ≥ 2` lemma with its
proof.

**Checked against.** Lattimore and Szepesvári, *Bandit Algorithms* (2020),
authors' free online edition, p. 108 (rendered pages). The Quince
declarations named were found by `git grep` at `5b0ed38c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Online convex optimisation (a)

Present since 2026-11-19 as `Learning/OnlineGradientDescent`. The file
states everything in a real inner product space `V` with `ip`
(`IsInnerProduct V ip`), not `fvec n` with `dot`; `R`ⁿ is the instance
`isinnerproduct_dot`. `C`, `cC`, `proj` and `hproj` are section
variables, so outside the section the lemmas take them first. It adds
`ogd_regret_sharp`, Theorem 2.13 times `2η` with its last term:
`2η Σ (ℓ_t(x_t) - ℓ_t(u)) + ‖x_T - u‖² ≤ ‖x_1 - u‖² + η² Σ ‖g_t‖²`.
The plan below is the route record.

**Statements.** Orabona, *Online Learning: A Modern Introduction Using
Convex Optimization*, arXiv 1912.13213v10 (2026); pages are the printed
ones, twelve less than the PDF's:

- Proposition 2.11, p. 12: for a non-empty closed convex `V ⊆ Rᵈ` and
  `Π_V(x)` the point of `V` nearest `x`, `‖Π_V(x) - y‖ ≤ ‖x - y‖` for
  every `y ∈ V`. The proof goes through the optimality condition
  `⟨Π_V(x) - x, y - Π_V(x)⟩ ≥ 0`.
- Lemma 2.12, p. 13: for convex differentiable `ℓ_t`, `η_t > 0`,
  `g_t = ∇ℓ_t(x_t)` and `x_{t+1} = Π_V(x_t - η_t g_t)`, for every
  `u ∈ V`,
  `η_t (ℓ_t(x_t) - ℓ_t(u)) ≤ η_t ⟨g_t, x_t - u⟩ ≤ ½‖x_t - u‖² - ½‖x_{t+1} - u‖² + (η_t²/2) ‖g_t‖²`.
- Theorem 2.13, p. 13: with `x_1 ∈ V`, `V` of diameter `D` and
  non-increasing steps, the regret against `u` is at most
  `D²/(2η_T) + Σ_t (η_t/2) ‖g_t‖²`; with a constant step `η`, at most
  `‖u - x_1‖²/(2η) + (η/2) Σ_t ‖g_t‖²`. Both bounds carry a further
  `- ‖x_{T+1} - u‖²/(2η_T)`.
- (2.1), p. 15: with `‖g_t‖ ≤ L`, `‖u - x_1‖ ≤ D` and `η = D/(L √T)`,
  regret `D L √T`.
- Lemma 2.31, p. 19: Lemma 2.12 with a subgradient `g_t ∈ ∂ℓ_t(x_t)`
  in place of the gradient.

**Route.**

1. Distance to the set. With `p` nearest `x` in `C` and `y ∈ C`,
   `‖x - y‖² = ‖x - p‖² + ‖p - y‖² - 2 ⟨x - p, y - p⟩`, and
   `inner_of_nearest` gives `⟨x - p, y - p⟩ ≤ 0`.
2. One step. Expand `‖x - η g - u‖²` and apply step 1 at `y = u`. The
   sign of `η` plays no part here.
3. Regret. The supporting inequality `hsub` bounds each round's gap
   `ℓ_t(x_t) - ℓ_t(u)` by `⟨g_t, x_t - u⟩`. Divide step 2 by `2η`,
   telescope, and drop the last square.
4. Tuning. With `‖u - x_1‖² ≤ D²` and `‖g_t‖² ≤ L²`, the step
   `η = D/(L √T)` makes each half of step 3's bound `D L √T / 2`.

Everything is deterministic. The losses `l t` and the vectors `g t` are
arbitrary sequences, so the bound covers an adversary that chooses them
after seeing the iterates. The statements take Lemma 2.31's subgradient
form through `hsub`, an inequality at the iterate only, so no derivative
is needed. Squared norms are written as `dot v v`, so no square root is
taken until step 4. The theorem takes the projection as a map `proj`
with `IsNearest` at every point; the constant-step bound does not need
`x_1 ∈ C`.

**Lemmas in build order.**

```coq
Section OGD.
  Context `{Funext} {n : nat} (C : fvec (R := R) n -> HProp) (cC : IsConvex R C).

  Lemma nearest_dist_le (x p y : fvec n) (h : IsNearest dot C x p) (cy : C y)
    : dot (p - y) (p - y) ≤ dot (x - y) (x - y).

  Context (proj : fvec n -> fvec n) (hproj : forall x, IsNearest dot C x (proj x)).

  Fixpoint ogd (eta : R) (g : nat -> fvec n) (x1 : fvec n) (t : nat) : fvec n
    := match t with
       | 0%nat => x1
       | S t => proj (ogd eta g x1 t - scalar eta (g t))
       end.

  Lemma ogd_one_step (eta : R) (x u gt : fvec n) (cu : C u)
    : 2 * eta * dot gt (x - u)
      ≤ dot (x - u) (x - u)
        - dot (proj (x - scalar eta gt) - u) (proj (x - scalar eta gt) - u)
        + eta * eta * dot gt gt.

  Theorem ogd_regret (eta : R) (he : 0 < eta) (l : nat -> fvec n -> R) (g : nat -> fvec n)
    (x1 u : fvec n) (cu : C u)
    (hsub : forall t, l t (ogd eta g x1 t) + dot (g t) (u - ogd eta g x1 t) ≤ l t u)
    (T : nat)
    : sum_range (fun t => l t (ogd eta g x1 t) - l t u) T
      ≤ dot (u - x1) (u - x1) / (2 * eta)
        + eta / 2 * sum_range (fun t => dot (g t) (g t)) T.

  Corollary ogd_regret_tuned (D L : R) (hD : 0 < D) (hL : 0 < L) (T : nat) (hT : T <> 0%nat)
    (l : nat -> fvec n -> R) (g : nat -> fvec n) (x1 u : fvec n) (cu : C u)
    (hu : dot (u - x1) (u - x1) ≤ D * D) (hg : forall t, dot (g t) (g t) ≤ L * L)
    (hsub : forall t, l t (ogd (D / (L * sqrt (INR T))) g x1 t)
                      + dot (g t) (u - ogd (D / (L * sqrt (INR T))) g x1 t) ≤ l t u)
    : sum_range (fun t => l t (ogd (D / (L * sqrt (INR T))) g x1 t) - l t u) T
      ≤ D * L * sqrt (INR T).
End OGD.
```

**Already in Quince.**

- `Topology/NearestPoint`: `IsNearest`, `nearest_unique`, and
  `inner_of_nearest`, step 1's inequality.
- `Topology/NearestExists.nearest_point` gives a nearest point of a
  closed, convex, merely inhabited set in a complete inner-product
  space; `Topology/Hilbert.ishilbert_dot` makes `fvec n` with `dot` one.
  Together they give `proj` and `hproj`.
- `Optimization/ConvexVec`: `IsConvexOnVec`, and `IsSupportedOnVec`, the
  supporting inequality for a gradient map on all of `C`; `hsub` asks
  for it at the iterates only.
- `Optimization/GradientDescent.gd_step` and `gd_iter`: the unprojected
  step at `1/L`, a model for `ogd`.
- `Hierarchy/RangeSum` (`sum_range`, `sum_range_succ`); `Analysis/Sqrt`.

**Obstacles.**

- `nearest_point` needs `ExcludedMiddle` and `HasTrChoice 0 nat`. The
  theorem itself does not, since it takes `proj` as a hypothesis; only
  the existence of `proj` uses them.
- `dot` needs `#[local] Existing Instance isinnerproduct_dot` for
  `IsNearest dot`, as in `Topology/Hilbert`.
- `(0 < T)%nat` found no `Lt nat` instance in the scratch file under
  `hierarchy_scope`; the statements use `T <> 0%nat`.

**Split.** One batch: `Learning/OnlineGradientDescent`. Theorem 2.13's
non-increasing steps, and Orabona's Corollary 4.8 for strongly convex
losses, would be later rows.

**Checked against.** Orabona v10, pp. 12–15 and 19 (text extracted
from the PDF); the tuned constant of step 4 computed here; the
statements typechecked at `1d100d5`, with proofs `Admitted`.

## Online convex optimisation (b)

Present since 2026-11-20 as `Learning/OnlineStronglyConvex`, in a real
inner product space `V` with `ip` as (a) is, not `fvec n` with `dot`.
`osd_strongly_convex_sharp` keeps the last term,
`Σ_{i<T} μ_i ‖x_T - u‖²/2`, and its induction carries it; Theorem 4.7
drops it. The corollary writes the step as `/ (INR s.+1 * mu)` and asks
`T <> 0`. `osd_const` relates `osd` to (a)'s `ogd`. The plan below is
the route record.

**Statements.** Orabona, *Online Learning: A Modern Introduction Using
Convex Optimization*, arXiv 1912.13213v10 (2026); pages are the printed
ones, twelve less than the PDF's:

- Theorem 4.7, p. 37: for losses `ℓ_t` that are `μ_t`-strongly convex
  with respect to `‖·‖₂` and subdifferentiable on a non-empty closed
  convex `V`, `μ_t > 0`, projected online subgradient descent with
  `η_t = 1/Σ_{i≤t} μ_i` has, for every `u ∈ V`,
  `Σ_t (ℓ_t(x_t) - ℓ_t(u)) ≤ ½ Σ_t ‖g_t‖²/Σ_{i≤t} μ_i`.
- Corollary 4.8, p. 38: if moreover `μ_t = μ` and each `ℓ_t` is
  `L`-Lipschitz, the regret is at most `(L²/2μ)(1 + ln T)`.
- Remark 4.9, p. 38: the corollary needs a bounded domain, since a
  strongly convex function on all of `Rᵈ` is not Lipschitz.

**Route.**

1. One step: Online convex optimisation (a)'s `ogd_one_step` holds for
   any step, so at `η_t` it gives
   `2 η_t ⟨g_t, x_t - u⟩ ≤ ‖x_t - u‖² - ‖x_{t+1} - u‖² + η_t² ‖g_t‖²`.
2. `hsub` bounds `ℓ_t(x_t) - ℓ_t(u)` by
   `⟨g_t, x_t - u⟩ - (μ_t/2) ‖x_t - u‖²`.
3. Divide step 1 by `2 η_t` and add step 2. With
   `1/η_t = Σ_{i≤t} μ_i`, the coefficient `1/(2η_t) - μ_t/2` of
   `‖x_t - u‖²` is `1/(2η_{t-1})`, and `0` at the first round, so the
   sum telescopes; drop the last square.
4. Corollary: the theorem at `μ_t = μ`, after rewriting the steps
   (`sum_range_const`, `Funext`). Then
   `Σ_{t<T} 1/(t+1) = 1 + Σ_{k<T-1} 1/(k+2) ≤ 1 + ln T` by
   `harmonic_ln_upper` at `T - 1`.

As in (a), `hsub` asks for the strong-convexity inequality at the
iterates only, so the losses are arbitrary and no derivative is needed;
`‖g_t‖ ≤ L` stands in for Lipschitz continuity. The iterates need not
start in `C`: the first round's coefficient is `0`.

**Lemmas in build order.**

```coq
Section OSD.
  Context `{Funext} {n : nat} (C : fvec (R := R) n -> HProp) (cC : IsConvex R C)
    (proj : fvec n -> fvec n) (hproj : forall x, IsNearest dot C x (proj x)).

  (** Projected online (sub)gradient descent with steps [eta t]; Online convex
      optimisation (a)'s [ogd] is the constant case. *)
  Fixpoint osd (eta : nat -> R) (g : nat -> fvec n) (x1 : fvec n) (t : nat) : fvec n
    := match t with
       | 0%nat => x1
       | S t => proj (osd eta g x1 t - scalar (eta t) (g t))
       end.

  (** Orabona, Theorem 4.7: [μ_t]-strongly convex losses, [η_t = 1/Σ_{i≤t} μ_i]. *)
  Theorem osd_strongly_convex (mu : nat -> R) (hmu : forall t, 0 < mu t)
    (l : nat -> fvec n -> R) (g : nat -> fvec n) (x1 u : fvec n) (cu : C u)
    (hsub : forall t, l t (osd (fun s => / sum_range mu (S s)) g x1 t)
                      + dot (g t) (u - osd (fun s => / sum_range mu (S s)) g x1 t)
                      + mu t / 2 * dot (u - osd (fun s => / sum_range mu (S s)) g x1 t)
                                       (u - osd (fun s => / sum_range mu (S s)) g x1 t)
                      ≤ l t u)
    (T : nat)
    : sum_range (fun t => l t (osd (fun s => / sum_range mu (S s)) g x1 t) - l t u) T
      ≤ / 2 * sum_range (fun t => dot (g t) (g t) / sum_range mu (S t)) T.
  Admitted.

  (** Orabona, Corollary 4.8: [μ_t = μ] and [‖g_t‖ ≤ L]. *)
  Corollary osd_strongly_convex_log (mu L : R) (hmu : 0 < mu) (T : nat) (hT : T <> 0%nat)
    (l : nat -> fvec n -> R) (g : nat -> fvec n) (x1 u : fvec n) (cu : C u)
    (hg : forall t, dot (g t) (g t) ≤ L * L)
    (hsub : forall t, l t (osd (fun s => / (INR (S s) * mu)) g x1 t)
                      + dot (g t) (u - osd (fun s => / (INR (S s) * mu)) g x1 t)
                      + mu / 2 * dot (u - osd (fun s => / (INR (S s) * mu)) g x1 t)
                                     (u - osd (fun s => / (INR (S s) * mu)) g x1 t)
                      ≤ l t u)
    : sum_range (fun t => l t (osd (fun s => / (INR (S s) * mu)) g x1 t) - l t u) T
      ≤ L * L / (2 * mu) * (1 + ln (INR T)).
  Admitted.
End OSD.
```

**Already in Quince.**

- Online convex optimisation (a), `Learning/OnlineGradientDescent`:
  `nearest_dist_le`, `ogd`, `ogd_one_step`, over any inner product
  space; `osd` can take the same section variables and `ip`.
- `Optimization/GradientDescentLinear.IsStronglyConvexVec`: the same
  inequality for a gradient map on all of `fvec n`; by Remark 4.9 it
  cannot hold together with bounded gradients there, so `hsub` takes it
  at the iterates.
- `Analysis/HarmonicSeries.harmonic_ln_upper`; `Analysis/Ln.ln`;
  `Hierarchy/RangeSum.sum_range_const`.

**Obstacles.**

- (a) has `ogd` for a constant step only, so `osd` generalises it; `osd` at a constant step is `ogd` by induction.
- Steps given as `fun s => / sum_range mu (S s)` and as
  `fun s => / (INR (S s) * mu)` are different terms, so the corollary
  rewrites one into the other under `osd`.

**Split.** One batch, in the file of (a) or beside it.

**Checked against.** Orabona v10, pp. 36–38 (text extracted from the
PDF); the constant of step 4 computed here; the statements typechecked
at `25c3dc2`, with proofs `Admitted`.

## Online-to-batch conversion (a)

Present since 2026-11-20 as `Learning/OnlineToBatch`, as planned below,
with three departures: the average is a definition, `vec_average`;
`convex_vec_average_mem` also puts it in `C`; and `online_to_batch`
drops `cu`, since `u ∈ C` is never used. The plan below is the route
record.

**Statements.** Orabona, *Online Learning: A Modern Introduction Using
Convex Optimization*, arXiv 1912.13213v10 (2026), Theorem 3.1,
pp. 24–25 (printed pages). Let `F(x) = E f(x, ξ)` with `f` convex and
subdifferentiable in `x` on `V`, the `ξ_t` i.i.d., and losses
`ℓ_t(x) = α_t f(x, ξ_t)` with deterministic `α_t > 0`, fed to any
online convex optimisation algorithm whose own randomness is
independent of the `ξ_t`. Then for every `u ∈ V`,
`E F(Σ_t α_t x_t / Σ_t α_t) ≤ F(u) + E Regret_T(u) / Σ_t α_t`. The
proof: `E ℓ_t(x_t) = α_t E F(x_t)`, since `x_t` depends only on the
earlier samples and `ξ_t` is independent of them; then Jensen.

The statements below ask less than the theorem: `F` convex on `C`
rather than `f` convex in `x` (the first follows from the second), and
the mean of each round's loss equal to `F` (`hF`) rather than identical
laws. The learner is deterministic: `x t` is a measurable function of
the first `t` samples. A learner with its own randomness fits by adding
that randomness to the sequence as further independent variables.

**Route.**

1. `convex_vec_average`, the finite Jensen inequality on `Rⁿ`, by
   induction on `T` from `IsConvexOnVec`, with weights `α_t / A`,
   `A = Σ_t α_t`.
2. `round_expectation`, by `freeze_expectation` with `W := x t`,
   `s := fun _ => true`, `n = j = t` (`LeavesOut` by `leaves_out_ge`)
   and `φ (w, z) := f w z`:
   `E f(x_t, ξ_t) = E_s E_w f(x_t(s), ξ_t(w)) = E_s F(x_t(s))` by `hF`.
3. `online_to_batch`. Step 1 pointwise and `expectation_mono` give
   `E F(x̄) ≤ Σ_t α_t E F(x_t) / A`. Step 2 turns each term into
   `α_t E f(x_t, ξ_t)`. With `E f(u, ξ_t) = F(u)` (`hF`) and
   `Σ_t α_t F(u) = A F(u)`, the right side is
   `F(u) + E Σ_t α_t (f(x_t, ξ_t) - f(u, ξ_t)) / A`.

**Lemmas in build order.**

```coq
(** The finite Jensen inequality for a convex function on [Rⁿ], weights [α t > 0]. *)
Lemma convex_vec_average `{Funext} {n : nat} (C : fvec (R := R) n -> HProp) (cC : IsConvex R C)
  (F : fvec n -> R) (hF : IsConvexOnVec C F) (alpha : nat -> R) (ha : forall t, 0 < alpha t)
  (x : nat -> fvec n) (hx : forall t, C (x t)) (T : nat) (hT : T <> 0%nat)
  : F (scalar (/ sum_range alpha T) (sum_range (fun t => scalar (alpha t) (x t)) T))
    ≤ sum_range (fun t => alpha t * F (x t)) T / sum_range alpha T.

Section OnlineToBatch.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    {Z : Type} `{IsSigmaAlgebra Z}
    (xi : nat -> X -> Z) (hm : forall k, IsMeasurableMap (xi k)) (hi : IndependentSeq P xi)
    {n : nat} (C : fvec (R := R) n -> HProp) (cC : IsConvex R C)
    (f : fvec n -> Z -> R) (mf : IsMeasurableMap (fun p : fvec n * Z => f (fst p) (snd p)))
    (F : fvec n -> R) (hF : forall t w, expectation P (fun s => f w (xi t s)) = F w)
    (cF : IsConvexOnVec C F)
    (** The learner's point at round [t] depends on the first [t] samples only. *)
    (x : nat -> X -> fvec n) (hC : forall t s, C (x t s))
    (mx : forall t, @IsMeasurableMap X (fvec n)
                      (measurable_generated (select_event xi (fun _ => true) t)) _ (x t)).

  (** The round's loss has the risk's mean, by the freezing lemma. *)
  Lemma round_expectation (t : nat)
    (it : IsIntegrable (pmeasure P) (fun s => f (x t s) (xi t s)))
    : expectation P (fun s => f (x t s) (xi t s)) = expectation P (fun s => F (x t s)).

  (** Orabona, Theorem 3.1, for a deterministic learner. *)
  Theorem online_to_batch (alpha : nat -> R) (ha : forall t, 0 < alpha t) (T : nat)
    (hT : T <> 0%nat) (u : fvec n) (cu : C u)
    (it : forall t, IsIntegrable (pmeasure P) (fun s => f (x t s) (xi t s)))
    (iF : forall t, IsIntegrable (pmeasure P) (fun s => F (x t s)))
    (iu : forall t, IsIntegrable (pmeasure P) (fun s => f u (xi t s)))
    (ia : IsIntegrable (pmeasure P)
            (fun s => F (scalar (/ sum_range alpha T)
                           (sum_range (fun t => scalar (alpha t) (x t s)) T))))
    : expectation P (fun s => F (scalar (/ sum_range alpha T)
                                   (sum_range (fun t => scalar (alpha t) (x t s)) T)))
      ≤ F u + expectation P (fun s => sum_range (fun t => alpha t * (f (x t s) (xi t s)
                                                                  - f u (xi t s))) T)
              / sum_range alpha T.
End OnlineToBatch.
```

**Already in Quince.**

- `Probability/Freezing.freeze_expectation`, step 2's identity;
  `Probability/IndependentSelection` (`select_event`, `LeavesOut`,
  `leaves_out_ge`).
- `Probability/LebesgueExpectation` (`expectation`, `expectation_plus`,
  `expectation_mono`, `expectation_const`);
  `Probability/VarianceSum.expectation_sum_range`.
- `Measure/VecSigma.measurable_vec`, the σ-algebra on `fvec n`;
  `Measure/ProductSigma` for the pair `(x t, ξ t)`.
- `Optimization/ConvexVec.IsConvexOnVec`. `Optimization/Jensen.jensen`
  and `Analysis/ConvexSet.convex_combination` are the finite Jensen
  inequality and convex combinations on `R` only; step 1 is new.

**Obstacles.**

- `Freezing` needs `Univalence`, `ExcludedMiddle` and
  `HasTrChoice 0 nat`, and so does the theorem.
- `measurable_R`, `issigmaalgebra_R`, `measurable_prod` and
  `issigmaalgebra_prod` are local instances; the scratch file declared
  them with `#[local] Existing Instance`, as `Freezing` does, and
  imported `Hierarchy/Projective` for `HasTrChoice`.
- Integrability is assumed term by term. `iF` may follow from `it` by
  Fubini; the hint does not claim it.
- With online convex optimisation (a) this gives the rate of stochastic
  gradient descent, but only once the iterates are measurable: the
  projection is 1-Lipschitz, a stronger fact than Proposition 2.11 and
  not in Quince, hence Borel, and the subgradient must be a
  measurable choice. That corollary is not part of this row.

**Split.** One batch: `Learning/OnlineToBatch`. Orabona's
high-probability conversion (section 3.1.2, p. 27) and agnostic PAC
learning (section 3.2, p. 29) are not part of this row.

**Checked against.** Orabona v10, pp. 24–25 (text extracted from the
PDF); the statements typechecked at `1d100d5`, with proofs `Admitted`.

## Adam does not converge (a)

**Statements.** Reddi, Kale and Kumar, *On the Convergence of Adam and
Beyond*, arXiv 1904.09237v1 (ICLR 2018):

- Algorithm 1 and (1), pp. 2–3: Adam's moving averages
  `m_t = β₁ m_{t-1} + (1 - β₁) g_t`, `v_t = β₂ v_{t-1} + (1 - β₂) g_t²`
  from `m_0 = v_0 = 0`, the step `x̂_{t+1} = x_t - α_t m_t/√v_t`, and the
  projection back onto `F`. Footnote 1, p. 3: the debiasing step is left
  out.
- Section 3, p. 4: on `F = [-1, 1]` the losses are `f_t(x) = C x` for
  `t mod 3 = 1` and `-x` otherwise, with `C > 2`; `x = -1` gives the
  least loss. Theorem 1, p. 4: there is an online convex optimisation
  problem on which Adam's average regret `R_T/T` does not tend to `0`.
- Appendix A, pp. 10–11: with `β₁ = 0`, `β₂ = 1/(1 + C²)`,
  `α_t = α/√t`, `α < √(1 - β₂)` and `x_1 = 1`, induction on `t` gives
  `x_{3t+1} = 1` and `x_{3t+2}, x_{3t+3} > 0`; each cycle of three
  rounds costs at least `2C - 4` against `-1`, so `R_T ≥ (2C - 4) T/3`.

Rounds are counted from `0` here, so round `3c` has the gradient `C`,
and the step at round `t` is `α/√(t+1)`. `adam0` is Algorithm 1 with
`β₁ = 0` in one dimension, where the projection of Algorithm 1 is
`clip1`. The statements fix `x = 1` at the start rather than translating
coordinates as the proof does.

**Route.**

1. Invariants: `0 ≤ v_t ≤ C²`, and `v_{t+1} ≥ (1 - β₂) g_t² > 0`, so
   every square root in a step is of a positive number.
2. `adam_cycle`, by induction on `c`. At round `3c` the step down is
   `αC/√((3c+1) v_{3c+1}) ≤ α/√((3c+1)(1 - β₂)) < 1`, since
   `v_{3c+1} ≥ (1 - β₂) C²`; so `x_{3c+1} ∈ (0, 1)`, unclipped. The
   two steps up, at rounds `3c+1` and `3c+2`, are at least
   `α/√((3c+2)(β₂ C² + 1 - β₂))` and `α/√((3c+3)(β₂ C² + 1 - β₂))`,
   since `v ≤ C²`; with
   `1/√(3c+2), 1/√(3c+3) ≥ 1/√(2(3c+1))` and
   `β₂ C² + 1 - β₂ = 2(1 - β₂)` at `β₂ = 1/(1 + C²)`, their sum is at
   least the step down, so `x̂_{3c+3} ≥ 1` and `x_{3c+3} = 1`. If
   `x̂_{3c+2} ≥ 1` already, `x_{3c+2} = 1` and the last step keeps it
   there.
3. `adam_regret`: the cycle's regret is
   `2C - 2 - x_{3c+1} - x_{3c+2} ≥ 2C - 4`, the iterates being at most
   `1` after `clip1`; sum over cycles (`sum_range_blocks` with blocks of
   `3`).
4. `adam_comparator`: over a cycle `Σ g_t u = (C - 2) u ≥ -(C - 2)`.
5. `adam_average_regret`: divide step 3 by `3c`.

**Lemmas in build order.**

```coq
(** The projection onto [[-1, 1]]. *)
Definition clip1 (x : R) : R := Rmax (-1) (Rmin x 1).

(** Adam with [β₁ = 0] in one dimension on [[-1, 1]], from [x = 1] and [v = 0]:
    round [t] (counted from 0) uses the gradient [g t] and the step [α/√(t+1)]. The
    state after [t] rounds is [(x_t, v_t)]. *)
Fixpoint adam0 (beta2 alpha : R) (g : nat -> R) (t : nat) : R * R
  := match t with
     | 0%nat => (1, 0)
     | S t => let s := adam0 beta2 alpha g t in
              let v := beta2 * snd s + (1 - beta2) * (g t * g t) in
              (clip1 (fst s - alpha / sqrt (INR (S t)) * g t / sqrt v), v)
     end.

Section AdamCounterexample.
  Context (C alpha : R) (hC : 2 < C) (ha : 0 < alpha)
    (ha' : alpha < sqrt (1 - / (1 + C * C))) (g : nat -> R)
    (hg : forall c, prod (g (3 * c)%nat = C)
                         (prod (g (3 * c + 1)%nat = -1) (g (3 * c + 2)%nat = -1))).

  Definition adam_x (t : nat) : R := fst (adam0 (/ (1 + C * C)) alpha g t).

  (** The induction of Reddi, Kale and Kumar's proof. *)
  Lemma adam_cycle (c : nat)
    : prod (adam_x (3 * c)%nat = 1)
        (prod (0 < adam_x (3 * c + 1)%nat) (0 < adam_x (3 * c + 2)%nat)).
  Admitted.

  (** [-1] is the best fixed point over whole cycles. *)
  Lemma adam_comparator (c : nat) (u : R) (hu : -1 ≤ u) (hu' : u ≤ 1)
    : sum_range (fun t => g t * (-1)) (3 * c)%nat ≤ sum_range (fun t => g t * u) (3 * c)%nat.
  Admitted.

  (** Each cycle costs at least [2C - 4] against [-1]. *)
  Theorem adam_regret (c : nat)
    : (2 * C - 4) * INR c ≤ sum_range (fun t => g t * adam_x t - g t * (-1)) (3 * c)%nat.
  Admitted.

  (** Theorem 1: the average regret stays at least [(2C - 4)/3]. *)
  Corollary adam_average_regret (c : nat) (hc : c <> 0%nat)
    : (2 * C - 4) / 3
      ≤ sum_range (fun t => g t * adam_x t - g t * (-1)) (3 * c)%nat / INR (3 * c)%nat.
  Admitted.
End AdamCounterexample.
```

**Already in Quince.**

- `Reals/MinMax` (`Rmax`, `Rmin`, `Rmax_l`, `Rmin_l` and the rest);
  `Analysis/Sqrt` (`sqrt_lt_pos`, `sqrt_le_mono`, `sqrt_mult_nonneg`).
- `MDP/ChainPoissonBounds.sum_range_blocks`, the sum over `L m` terms
  in `L` blocks of `m`.

**Obstacles.**

- The appendix states `C ≥ 2` (p. 10). At `C = 2` the bound `2C - 4` is
  `0` and Theorem 1 does not follow; the body's `C > 2` (p. 4) is the
  hypothesis here.
- The appendix's last display (p. 11) writes `f_{3t+2}(x_{3t+2})`
  twice; the second term is `f_{3t+3}(x_{3t+3})`.
- `adam_cycle`'s three claims need proving together, since the step
  down at round `3c` uses `x_{3c} = 1`.

**Split.** One batch: `Learning/AdamCounterexample`. Theorem 2 (any
`β₁ < √β₂`) and Theorem 3 (the stochastic setting) would be later rows.

**Landed (2026-11-20)** in three files: `Learning/AdamStep` (`adam0`,
the one-step bounds, `inv_sqrt_sum`), `AdamCycle` (the induction) and
`AdamCounterexample` (the regret). They depart from the plan above in
three places:

- The projection is `clamp (-1) 1` of `Reals/Clamp`, not a new `clip1`.
- `hg` reads `g (S (3 * c))` and `g (S (S (3 * c)))`. Those indices
  meet `sum_range_succ` without nat rewriting. The sum over cycles is
  by induction on `c` with `3 * S c = S (S (S (3 * c)))`, not by
  `sum_range_blocks`, so the file does not import `MDP/`.
- Route step 2 fails at `c = 0`: `1/√(3c+3) ≥ 1/√(2(3c+1))` is false
  there (the source's (6) has the same gap). The steps are instead
  compared by `inv_sqrt_sum`, `1/√A + 1/√B ≥ 1/√K` when `A + B ≤ 8K`.
  For `c ≥ 1` its hypothesis follows from `v ≤ C²`. For `c = 0` it
  follows from `v_0 = 0`, `v_2 = (1 - β₂)(2 - β₂)` and `β₂ < 1/4`.

**Checked against.** Reddi, Kale and Kumar, arXiv 1904.09237v1, pp. 2–4
and 10–11 (text extracted from the PDF); the arithmetic of step 2 and
the case `C = 2` checked here; the statements typechecked at
`25c3dc2`, with proofs `Admitted`.

## Forgetting in sequential linear regression

**Statements.** Evron, Moroshko, Ward, Srebro and Soudry, *How
catastrophic can catastrophic forgetting be in linear regression?*,
arXiv 2205.09588v2 (COLT 2022); printed pages equal the PDF's:

- Section 2, pp. 3–4: tasks `(X_m, y_m)`, `X_m ∈ R^{n_m × d}`, are seen
  in an order `τ`; from `w_0 = 0`, each `w_t` is the solution of task
  `τ(t)` nearest `w_{t-1}`, (1), p. 4. Assumption 1 is `‖X_m‖ ≤ 1`;
  Assumption 2 is a common `w⋆` with `‖w⋆‖ ≤ 1` and `y_m = X_m w⋆`,
  p. 3. Definition 3, p. 4: the forgetting after `k` tasks is
  `(1/k) Σ_{t≤k} ‖X_{τ(t)} w_k - y_{τ(t)}‖²`.
- Section 3, pp. 5–6: with `P_m` the orthogonal projection onto
  `null(X_m)`, `w_t - w⋆ = P_{τ(t)} (w_{t-1} - w⋆)`, (5);
  `w_t - w⋆ = P_{τ(t)} ⋯ P_{τ(1)} (w_0 - w⋆)`, (7); the forgetting is
  `(1/k) Σ_t ‖X_{τ(t)} P_{τ(k)} ⋯ P_{τ(1)} w⋆‖²`, at most
  `(1/k) Σ_t ‖(I - P_{τ(t)}) P_{τ(k)} ⋯ P_{τ(1)} w⋆‖²`, (8).
- Theorem 6, p. 7, (1) ⇔ (2): for two tasks seen once, the forgetting is
  `0` for every labelling exactly when `X_1 P_2 P_1 = 0`. Proof in
  Appendix B.1.2, pp. 26–27.
- Theorem 11, p. 10, the dimension-independent upper bound: for `T`
  tasks in cyclic order, after `k = nT ≥ T²` iterations the worst-case
  forgetting is at most `T²/√k`. Proof in Appendix C.2.1, pp. 33–38,
  from Lemma 16, p. 20 (`‖Σ_{i≤T} x_i‖² ≤ T Σ_i ‖x_i‖²`), Claim 24 and
  Corollary 25, p. 35, and Lemma 22 (a)–(e), pp. 33, 36–38.

The statements count tasks and rounds from `0`. They fix the labels as
`X_m w⋆` for an arbitrary `w⋆`, which is Assumption 2 without its norm
bound; (b) adds `‖w⋆‖² ≤ 1` and Assumption 1. `IsSequentialFit` is (1)
with the nearest solution given by `IsNearest`, not by the
pseudo-inverse formula (2); and the projections `P m` are any maps with
`IsNearest` onto `null_space (X m)`. Theorem 11's upper bound is stated
here for every `n ≥ 1`: its proof (p. 34) uses only `n ≥ 1`.

**Route.**

(a):

1. `null_space X` is a submodule: `Algebra/Submodule.issubmodule_kernel`
   for `matrix_apply X`, with `ismodulehom_matrix_apply`, wrapped as
   `Topology/LinearFunctional.kernel_hprop` wraps a functional's kernel.
2. Each `P m` is linear, idempotent and Pythagorean:
   `‖u‖² = ‖P u‖² + ‖u - P u‖²`. All three follow from
   `nearest_subspace_iff` and `orthogonal_decomposition_unique`, as
   `Topology/OrthoProjection` proves them for `ortho_proj`; the given
   `P m` needs no choice (the lemmas take `ExcludedMiddle` on the cuts).
3. `fit_step`, (5): `p := wstar + P (w - wstar)` solves `X p = X wstar`,
   and `w - p = (w - wstar) - P (w - wstar)` is orthogonal to the null
   space, which contains `z - p` for every solution `z`; so
   `nearest_of_inner`.
4. `fit_dynamics`, (7): induction on `t`, with `fit_step` and
   `nearest_unique` (the solution set is convex).
5. `forgetting_eq`: `X (w k - wstar) = - X (proj_chain tau k wstar)` by
   step 4 and linearity. `forgetting_le`: `X v = X (v - P v)`, since
   `P v` is in the null space, and then `hX`.
6. `no_forgetting_two_tasks`. The forgetting at `k = 2` is
   `½ ‖X_0 P_1 P_0 wstar‖²`, the term of task `1` vanishing because
   `P_1 (…)` is in `null X_1`. For (2) ⇒ (1) it is `0`. For (1) ⇒ (2),
   given `u`, take `wstar := u` and the fit
   `w t := u + proj_chain idmap t (- u)` (steps 3 and 4); the forgetting
   is `0`, so `X_0 (P_1 (P_0 u)) = 0`.

(b):

1. `dot_sum_le`, Lemma 16: coordinatewise `Analysis/SquareSums.sum_square_le`,
   then exchange the two sums.
2. `proj_residual_le`, Lemma 22a. The residuals
   `r_l := chain l v - chain (S l) v` sum to `v - chain (S m) v`
   (Claim 24), and `(I - P m) (chain (S m) v) = 0` by idempotence, so
   `(I - P m) v = Σ_{l≤m} (I - P m) r_l` (Corollary 25). Then
   `dot_sum_le`, `‖(I - P m) r‖ ≤ ‖r‖`, Pythagoras
   `‖r_l‖² = ‖chain l v‖² - ‖chain (S l) v‖²`, telescoping, and
   `‖chain T v‖ ≤ ‖chain (S m) v‖`.
3. `cyc_residual_le`, Lemma 22b: the same with `m = T`, without
   `I - P m`.
4. `cyc_step_le`, Lemma 22e: `cyc_residual_le` at `Mᵗ v`, summed over
   `t ≤ n`, telescopes to at most `T ‖v‖²`; the terms
   `‖Mᵗ v - Mᵗ⁺¹ v‖²` do not increase in `t`, since `M` is linear with
   `‖M x‖ ≤ ‖x‖`; so `n + 1` times the last is at most the sum.
5. `cyc_decrease_le`, Lemmas 22c–d: for `a = Mⁿ u`, `b = Mⁿ⁺¹ u`,
   `‖a‖² - ‖b‖² = ⟨a - b, a + b⟩ ≤ 2 ‖a - b‖` by Cauchy–Schwarz and
   `‖a‖, ‖b‖ ≤ 1`, then step 4 and `T/(n+1) ≤ T/n`. This replaces the
   paper's operator-norm argument (p. 37).
6. `cyclic_forgetting_le`. By `hc`, `proj_chain tau (n * T) = Mⁿ`. By
   `sum_range_blocks`, the forgetting is
   `(1/T) Σ_{m<T} ‖X_m Mⁿ wstar‖²`; bound each term as in (a) step 5.
   The term `m = T - 1` is `0`, since `Mⁿ` ends with `P_{T-1}`. Then
   step 2 at `v = Mⁿ wstar` and step 5 give
   `(1/T) Σ_{m<T-1} (m+1) · 2 √(T/n) = (T - 1) √(T/n) ≤ T²/√(nT)`.

**Lemmas in build order.**

```coq
(** * Products of orthogonal projections *)

Section Cyclic.
  Context `{Funext} {d : nat} (M : nat -> fvec (R := R) d -> HProp)
    `{forall m, IsSubmodule (R := R) (M m)}
    (P : nat -> fvec d -> fvec d) (hP : forall m u, IsNearest dot (M m) u (P m u)) (T : nat).

  (** [P_{m-1} ⋯ P_0 u]; the cyclic operator is [chain T]. *)
  Fixpoint chain (m : nat) (u : fvec d) : fvec d
    := match m with
       | 0%nat => u
       | S m => P m (chain m u)
       end.

  Definition cyc (u : fvec d) : fvec d := chain T u.

  (** Evron et al., Lemma 16: [‖Σ_{i<m} a i‖² ≤ m Σ_{i<m} ‖a i‖²]. *)
  Lemma dot_sum_le (a : nat -> fvec d) (m : nat)
    : dot (sum_range a m) (sum_range a m) ≤ INR m * sum_range (fun i => dot (a i) (a i)) m.
  Admitted.

  (** Lemma 22a, with [m] counted from 0. *)
  Lemma proj_residual_le (m : nat) (hm : (m < T)%nat) (v : fvec d)
    : dot (v - P m v) (v - P m v) ≤ INR (S m) * (dot v v - dot (cyc v) (cyc v)).
  Admitted.

  (** Lemma 22b. *)
  Lemma cyc_residual_le (v : fvec d)
    : dot (v - cyc v) (v - cyc v) ≤ INR T * (dot v v - dot (cyc v) (cyc v)).
  Admitted.

  (** Lemma 22e, for vectors: [‖Mⁿ v - Mⁿ⁺¹ v‖² ≤ T/(n+1) ‖v‖²]. *)
  Lemma cyc_step_le (n : nat) (v : fvec d)
    : dot (nat_iter n cyc v - nat_iter (S n) cyc v) (nat_iter n cyc v - nat_iter (S n) cyc v)
      ≤ INR T / INR (S n) * dot v v.
  Admitted.

  (** Lemmas 22c and 22d, for vectors of norm at most 1. *)
  Lemma cyc_decrease_le (n : nat) (hn : n <> 0%nat) (u : fvec d) (hu : dot u u ≤ 1)
    : dot (nat_iter n cyc u) (nat_iter n cyc u)
      - dot (nat_iter (S n) cyc u) (nat_iter (S n) cyc u)
      ≤ 2 * sqrt (INR T / INR n).
  Admitted.
End Cyclic.

(** * Sequential linear regression *)

Section Forgetting.
  Context `{Funext} {d : nat}.

  Definition null_space {r : nat} (X : matrix (R := R) r d) : fvec d -> HProp
    := fun w => Build_HProp (kernel (eB := 0) (matrix_apply X) w).

  Definition solutions {r : nat} (X : matrix (R := R) r d) (y : fvec r) : fvec d -> HProp
    := fun w => Build_HProp (matrix_apply X w = y).

  (** Evron et al. (5): the solution of [X w' = X wstar] nearest [w] is [wstar + P (w - wstar)]. *)
  Lemma fit_step {r : nat} (X : matrix (R := R) r d) (P : fvec d -> fvec d)
    (hP : forall u, IsNearest dot (null_space X) u (P u)) (wstar w : fvec d)
    : IsNearest dot (solutions X (matrix_apply X wstar)) w (wstar + P (w - wstar)).
  Admitted.

  Context {r : nat -> nat} (X : forall m, matrix (R := R) (r m) d)
    (P : nat -> fvec d -> fvec d) (hP : forall m u, IsNearest dot (null_space (X m)) u (P m u)).

  (** [P_{τ(t-1)} ⋯ P_{τ(0)} u]. *)
  Fixpoint proj_chain (tau : nat -> nat) (t : nat) (u : fvec d) : fvec d
    := match t with
       | 0%nat => u
       | S t => P (tau t) (proj_chain tau t u)
       end.

  (** Evron et al. (1): from [w 0 = 0], [w (t+1)] is the solution of task [τ t]
      nearest [w t], the labels being [X m wstar]. *)
  Definition IsSequentialFit (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d) : Type
    := prod (w 0%nat = 0)
         (forall t, IsNearest dot (solutions (X (tau t)) (matrix_apply (X (tau t)) wstar))
                      (w t) (w (S t))).

  (** Evron et al. (7). *)
  Theorem fit_dynamics (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d)
    (hw : IsSequentialFit tau wstar w) (t : nat)
    : w t - wstar = proj_chain tau t (- wstar).
  Admitted.

  (** Definition 3: the mean loss, after [k] tasks, on the tasks seen. *)
  Definition forgetting (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d) (k : nat) : R
    := / INR k * sum_range (fun t => dot (matrix_apply (X (tau t)) (w k - wstar))
                                         (matrix_apply (X (tau t)) (w k - wstar))) k.

  (** Evron et al. (8), the equality. *)
  Theorem forgetting_eq (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d)
    (hw : IsSequentialFit tau wstar w) (k : nat)
    : forgetting tau wstar w k
      = / INR k * sum_range (fun t => dot (matrix_apply (X (tau t)) (proj_chain tau k wstar))
                                          (matrix_apply (X (tau t)) (proj_chain tau k wstar))) k.
  Admitted.

  (** Evron et al. (8), the bound, under Assumption 1. *)
  Theorem forgetting_le
    (hX : forall m v, dot (matrix_apply (X m) v) (matrix_apply (X m) v) ≤ dot v v)
    (tau : nat -> nat) (wstar : fvec d) (w : nat -> fvec d) (hw : IsSequentialFit tau wstar w)
    (k : nat)
    : forgetting tau wstar w k
      ≤ / INR k * sum_range (fun t => dot (proj_chain tau k wstar - P (tau t) (proj_chain tau k wstar))
                                          (proj_chain tau k wstar - P (tau t) (proj_chain tau k wstar))) k.
  Admitted.

  (** Evron et al., Theorem 6, (1) ⇔ (2), for tasks 0 then 1. *)
  Theorem no_forgetting_two_tasks
    : (forall wstar w, IsSequentialFit idmap wstar w -> forgetting idmap wstar w 2 = 0)
      <-> (forall u, matrix_apply (X 0%nat) (P 1%nat (P 0%nat u)) = 0).
  Admitted.

  (** Evron et al., Theorem 11, the dimension-independent upper bound, after [n] cycles over
      [T] tasks. *)
  Theorem cyclic_forgetting_le (T n : nat) (hT : T <> 0%nat) (hn : n <> 0%nat)
    (tau : nat -> nat) (hc : forall c m, (m < T)%nat -> tau (m + c * T)%nat = m)
    (hX : forall m v, dot (matrix_apply (X m) v) (matrix_apply (X m) v) ≤ dot v v)
    (wstar : fvec d) (hs : dot wstar wstar ≤ 1) (w : nat -> fvec d)
    (hw : IsSequentialFit tau wstar w)
    : forgetting tau wstar w (n * T)%nat ≤ INR T * INR T / sqrt (INR (n * T)%nat).
  Admitted.
End Forgetting.
```

**Already in Quince.**

- `Topology/NearestPoint` (`IsNearest`, `nearest_unique`,
  `nearest_of_inner`); `Topology/OrthoProjection`
  (`orthogonal_complement`, `nearest_subspace_iff`,
  `orthogonal_decomposition_unique`, and the proofs of `ortho_proj_plus`,
  `ortho_proj_scalar`, `ortho_proj_idem` and `ortho_proj_pythagoras` to
  follow).
- `Algebra/KernelImage.kernel`, `Algebra/Submodule.issubmodule_kernel`,
  `Algebra/MatrixRing.ismodulehom_matrix_apply`.
- `Analysis/SquareSums.sum_square_le`;
  `LinearAlgebra/EuclideanNorm.cauchy_schwarz`;
  `MDP/ChainPoissonBounds.sum_range_blocks`.

**Obstacles.**

- The paper's proof of (1) ⇒ (2) in Theorem 6 (p. 27) says that
  `range(P_1) = range(X_1ᵀ)` and restricts `w⋆` to `range(X_1ᵀ)`. But
  `P_1` projects onto `null(X_1)` (p. 3), so `P_1 w⋆ = 0` there and the
  restricted condition holds trivially. The theorem stands by step 6 of
  (a), which lets `w⋆` range over all of `Rᵈ`.
- `null_space` needs an `IsSubmodule` instance; `Build_HProp` around
  the kernel hides `issubmodule_kernel` from instance search, as in
  `Topology/LinearFunctional`.
- Comments must not contain `w*)`, which closes a Rocq comment; the
  statements write `wstar`.

**Split.** (a) is one batch, `Learning/SequentialRegression`. (b) is
one or two: Lemmas 16 and 22 for any finite family of orthogonal
projections (`Topology/ProjectionProducts`; see "Landed", (b)), then
`cyclic_forgetting_le`. Theorem 6 (3) on principal angles, Theorem 11's
lower bound and its dimension-dependent bound (Lemma 23), and the random
orderings of section 6 would be later rows.

**Landed (2026-11-20), (a).** `Learning/SequentialRegression` follows
route (a) with these differences:

- `solutions` is named `solution_set`, because
  `LinearAlgebra/Solutions.solutions` (the Σ-type) has the name.
- The fit is unique by `nearest_unique` over `solution_set_convex`.
- `proj_neg` and `proj_chain_neg` (`P_m (-u) = -P_m u`) carry the sign
  of (7) into `forgetting_eq`.
- `forgetting_two` is the case `k = 2`.
- `fvec`'s `IsInnerProduct` needs `#[local] Existing Instance
  isinnerproduct_dot`, and `nearest_subspace_iff` needs `(V := fvec
  (R := R) d)`.
- Vector identities are proved pointwise: `path_forall`, then `change`
  to the coordinates, then `cring_paths`. `cring_paths` fails on `fvec`
  terms that are not unfolded.

**Landed (2026-11-20), (b).** One batch, two files, with these
differences from route (b):

- The lemmas are in `Topology/ProjectionProducts`, not
  `LinearAlgebra/`: they need `Topology/` (`NearestPoint`,
  `OrthoProjection`) and `Analysis/` (`Sqrt`, `SquareSums`), which the
  `LinearAlgebra/` layer may not import. `chain` and `cyc` are named
  `proj_prod` and `cyc_op`.
- `dot_sum_le` goes through `norm_sum_range_le` (the triangle
  inequality) and `sum_square_le`, not coordinates.
- `proj_prod_residual_le` (`‖u - P_{k-1} ⋯ P_0 u‖² ≤ k (‖u‖² - ‖P_{k-1} ⋯ P_0 u‖²)`)
  serves both 22a and 22b.
- `cyclic_forgetting_le` is in `Learning/CyclicForgetting`, through
  `proj_chain_cycles` and `sum_range_cycles` (each task `n` times in
  `n T`), proved there: `MDP/ChainPoissonBounds.sum_range_blocks` is in
  a layer `Learning/` may not import.
- A projection's idempotence, linearity and Pythagoras are
  `OrthoProjection`'s `nearest_map_idem`, `nearest_map_minus` and
  `nearest_subspace_pythagoras`, given the subspace, the map and its
  `IsNearest`: `nearest_map_idem dot (M m) (P m) (hP m)`.

**Checked against.** Evron et al., arXiv 2205.09588v2, pp. 3–7, 10,
20–21, 26–27 and 33–38 (text extracted from the PDF); the arithmetic of
(b) step 6 computed here; the statements typechecked at `25c3dc2`,
with proofs `Admitted`.

## PAC-Bayes bounds

**Statements.** McAllester, "PAC-Bayesian model averaging", COLT 1999,
pp. 164–170, was not read: no open copy was found (ACM, closed). The
statement is taken from open texts that follow it:

- Shalev-Shwartz and Ben-David (2014), authors' online copy, Theorem
  31.1, p. 416: for a loss in `[0, 1]`, a prior `P` on `H` and
  `δ ∈ (0, 1)`, with probability at least `1 - δ` over the sample, for
  all posteriors `Q` (even depending on `S`),
  `L_D(Q) ≤ L_S(Q) + √((D(Q‖P) + ln(m/δ)) / (2(m - 1)))`.
- Its proof, pp. 416–417: Markov on `e^{f(S)}` with
  `f(S) = sup_Q (2(m-1) E_Q Δ(h)² - D(Q‖P))`, `Δ = L_D - L_S`. Jensen
  for `ln` gives the change of measure (31.2). The order of expectations
  is swapped (31.4). Then `E_S e^{2(m-1)Δ(h)²} ≤ m` by Exercise 31.1
  (p. 417): `P[X ≥ ε] ≤ e^{-2mε²}` implies `E e^{2(m-1)X²} ≤ m`.
- McAllester, "A PAC-Bayesian tutorial with a dropout bound",
  arXiv 1307.2118v1, section 3, names McAllester (1999) as the first
  PAC-Bayesian theorem and proves a variant with a free `λ`.

**Route.**

1. A gap in UML's proof, found here. The bound needs
   `E_S e^{2(m-1)Δ²} ≤ m`, but Hoeffding gives the one-sided tail
   `P[Δ ≥ ε] ≤ e^{-2mε²}`, which does not control `Δ²`; Exercise 31.1
   as stated also fails for variables with large negative values.
   Repair: run the proof with `Δ₊ = max(Δ, 0)`, whose tail is the
   one-sided one, and finish with `E_Q Δ ≤ E_Q Δ₊ ≤ √(E_Q Δ₊²)`. The
   theorem's statement is unchanged.
2. Finite class `0, …, n`, prior `q > 0`, posteriors `p ≥ 0`, as
   `sum_f_R0` mass functions, so `D(Q‖P)` is `kl_fin p q n`.
3. Donsker–Varadhan on `{0, …, n}`: Gibbs' inequality for `p` against
   the tilted `q_i e^{g_i} / Z` rearranges to
   `Σ p_i g_i - KL ≤ ln Σ q_i e^{g_i}`. This needs Gibbs with zeros
   allowed in `p`.
4. Avoid the supremum over `Q`. For each `x`,
   `F(x) = ln Σ_i q_i e^{2(m-1)Δ₊(i, x)²}` bounds every `Q`'s
   expression at once (step 3). `F` is a finite sum, so measurable, and
   `E e^F = Σ q_i E e^{…} ≤ m` by linearity. Markov gives
   `P(F ≥ ln(m/δ)) ≤ δ`.
5. Exercise 31.1 for `Y ≥ 0` with values in `[0, 1]`: the layer-cake
   formula `E φ(Y) = φ(0) + ∫₀¹ φ'(t) P(Y > t) dt` on `P ⊗ Lebesgue`
   by Tonelli, then the Gaussian-type integral
   `1 + ∫ 2a t e^{a t²} e^{-2m t²} dt ≤ 1 + a/(2m - a)`, which equals
   `m` at `a = 2(m-1)`.
6. A cheaper theorem first, suggested here: for a fixed `λ > 0`, steps
   3–4 with `λ m Δ - λ² m/8` in place of `2(m-1)Δ₊²` need only
   Hoeffding's lemma (`subgaussian_centred_sum`). They give
   `L_D(Q) ≤ L_S(Q) + (KL + ln(1/δ)) / (λ m) + λ/8` for all `Q`.

**Lemmas in build order.**

```coq
(* Probability/FiniteKL, proposed: the divergence on {0..n} *)
Definition kl_fin (p q : nat -> R) (n : nat) : R := sum_f_R0 (fun i => p i * ln (p i / q i)) n.
Lemma kl_term_lower (p q : R) : 0 ≤ p -> 0 < q -> p - q ≤ p * ln (p / q).
Lemma kl_fin_nonneg (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 ≤ p i) -> (forall i, (i <= n)%nat -> 0 < q i)
    -> sum_f_R0 p n = 1 -> sum_f_R0 q n = 1 -> 0 ≤ kl_fin p q n.
Lemma donsker_varadhan (p q g : nat -> R) (n : nat)
  (hp : forall i, (i <= n)%nat -> 0 ≤ p i) (hq : forall i, (i <= n)%nat -> 0 < q i)
  (sp : sum_f_R0 p n = 1) (sq : sum_f_R0 q n = 1)
  : sum_f_R0 (fun i => p i * g i) n - kl_fin p q n
    ≤ ln (sum_f_R0 (fun i => q i * exp (g i)) n).

(* the sample of PAC learning (a), loss in [0, 1];
   n : nat, prior q > 0 on {0..n} summing to 1 *)
Definition risk (i : nat) : R := expectation P (fun x => loss i (z 0%nat x)).
Definition emp_risk (i m : nat) (x : X) : R := sum_range (fun k => loss i (z k x)) m / INR m.
Definition gap (i m : nat) (x : X) : R := risk i - emp_risk i m x.
Definition IsPmf (p : nat -> R) : Type
  := (forall i, (i <= n)%nat -> 0 ≤ p i) * (sum_f_R0 p n = 1).
Lemma gap_mgf (i m : nat) (hm : (0 < m)%nat) (lam : R)
  : expectation P (fun x => exp (lam * (INR m * gap i m x))) ≤ exp (lam * lam * INR m / (2 * 4)).
Theorem pac_bayes_linear (m : nat) (hm : (0 < m)%nat) (lam : R) (hlam : 0 < lam)
  (delta : R) (hd : 0 < delta)
  : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
      (forall x p, ~ B x -> IsPmf p
       -> sum_f_R0 (fun i => p i * risk i) n
          ≤ sum_f_R0 (fun i => p i * emp_risk i m x) n
            + (kl_fin p q n + ln (/ delta)) / (lam * INR m) + lam / (2 * 4)))}.
Lemma exp_square_tail (Y : X -> R) `{!IsMeasurableMap Y} (hY : forall x, 0 ≤ Y x)
  (m : nat) (hm : (1 < m)%nat)
  (ht : forall e, 0 ≤ e -> P (ge_event Y e) ≤ exp (- (2 * (INR m * (e * e)))))
  : expectation P (fun x => exp (2 * (INR m - 1) * (Y x * Y x))) ≤ INR m.
Definition gap_pos (i m : nat) (x : X) : R := Rmax 0 (gap i m x).
Lemma gap_pos_tail (i m : nat) (hm : (0 < m)%nat) (e : R) (he : 0 ≤ e)
  : P (ge_event (gap_pos i m) e) ≤ exp (- (2 * (INR m * (e * e)))).
Theorem pac_bayes_mcallester (m : nat) (hm : (1 < m)%nat) (delta : R) (hd : 0 < delta)
  : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
      (forall x p, ~ B x -> IsPmf p
       -> sum_f_R0 (fun i => p i * risk i) n
          ≤ sum_f_R0 (fun i => p i * emp_risk i m x) n
            + sqrt ((kl_fin p q n + ln (INR m / delta)) / (2 * (INR m - 1)))))}.
```

**Already in Quince.**

- `Analysis/Ln.ln_le_sub1` (`ln x ≤ x − 1`) gives `kl_term_lower`
  at `x = q/p` when `p > 0`; at `p = 0` both sides are `−q` and `0`.
  Summing it gives `kl_fin_nonneg`.
- `StatsBook/StatsLibEntropy.KL_disc` is the same sum, but
  `Learning/` may not import it (see the top of this file). Prove
  `kl_fin`'s lemmas from `ln_le_sub1` directly, not by adapting the
  `StatsBook/` proofs: those are CC BY-SA, and an adaptation would have
  to stay in a share-alike directory
  ([standards/licensing.md](../standards/licensing.md)).
- `Hoeffding.subgaussian_centred_sum` gives `gap_mgf`, and `hoeffding`
  gives `gap_pos_tail`, through PAC learning (b)'s `centred_sum_loss`.
- `MarkovIntegral.markov`, `SubGaussian.chernoff`.
- `Optimization/Jensen.jensen_square` is the last step
  `(Σ p_i Δ₊)² ≤ Σ p_i Δ₊²`; `Analysis/Ln.ln_le_sub1`.
- `Measure/Tonelli.tonelli_l`, `Measure/ProductMeasure.prod_measure`
  and section 13's Lebesgue measure on an interval for step 5.

**Obstacles.**

- UML's Theorem 31.1 proof uses a one-sided tail for a two-sided
  quantity (step 1). The repair is this hint's.
- Step 5 is the costly part. Quince has no layer-cake formula, and it
  needs the product of `P` with Lebesgue measure on `[0, 1]`. The
  linear bound (step 6) avoids it and could land alone.
- The node's scope ("a prior and posterior on hypotheses") does not say
  finite. A general `H` needs posteriors as measures and the divergence
  through a density (`dQ/dP`), which Quince does not have for general
  measures (`Probability/DensityKL` is for densities on the line).
  Split, or say "finite class" in the row.
- The divergence is `kl_fin` in `Probability/`, not `StatsBook/`'s
  `KL_disc` (see the top of this file). `Probability/` already holds
  `DensityKL`, the divergence of densities on the line; `FiniteKL` sits
  beside it.
- `exp` and `ln` were axioms until S5-8.

**Split.** (a) the change of measure and the linear bound
(`kl_fin`, `kl_fin_nonneg`, `donsker_varadhan`, `gap_mgf`, `pac_bayes_linear`);
(b) the layer-cake lemma and `exp_square_tail`; (c) McAllester's form
with `Δ₊`. Three batches.

**Landed (a), 2026-11-01.** The map row is split into (a)-(c).
`Probability/FiniteKL` has `kl_fin` over `sum_range` (indices `i < n`,
not the `sum_f_R0` above), `kl_term_lower`, `kl_fin_nonneg`,
`tilt_pos` (`Σ q_i e^{g_i} > 0`) and `donsker_varadhan`.
`Learning/PACBayesLinear` takes `FiniteAgnostic`'s context and its
`risk`, `emp_risk`; it has `IsPmf N p` (on `i < N`), `risk_gap`,
`scaled_gap` (`m Δ_i` is minus `centred_sum`), `gap_subgaussian`
(`m Δ_i` sub-Gaussian with proxy `m/4`, which is `gap_mgf` at every
`λ` with its integrability) and `pac_bayes_linear` with `N` hypotheses
and the exceptional set `ge_event W (e^{λ² m/8}/δ)`. For (c), the
same `W` with `2(m-1)Δ₊²` in the exponent replaces the linear one, and
(b)'s `exp_square_tail` replaces `gap_subgaussian`. `rewrite
expectation_scal` timed out when the measurability instance had to be
found through an integrability hypothesis of a different shape: assert
`IsMeasurableMap (fun x => exp (G i x))` first (`unfold G; exact _`).

**Landed (b), 2026-11-01.** `Probability/ExpSquareTail` avoids step
5's Tonelli and Lebesgue measure: a discrete layer cake on the grid
`u_k = k/K` in `Z = Y²`. `layer_grid` is the pointwise bound
`e^{aZ} ≤ 1 + layer_sum`, `layer_sum = Σ_{k<K} (e^{a u_{k+1}} - e^{a u_k}) 1{Z ≥ u_k}`;
the tail `e^{-(a+2)u}` makes each expected term `(e^{a/K} - 1) e^{-2k/K}`,
and `exp_geometric` sums them. `grid_ratio` bounds the result by `a/2`
when `(a + 2)/K ≤ 1/16`, from `1 + x ≤ e^x` and `exp_two_le`
(`e² ≤ 16`); the continuous bound's slack `e^{-2}` is what the grid
spends. `exp_tail_mgf` (`E e^{aZ} ≤ 1 + a/2`, `K` from
`archimedes_inv`) gives `exp_square_tail` with `Y ≥ 0`, `Y ≤ 1`
added, as (c) needs for `Δ₊`. The layer-cake formula itself is still
absent from Quince.

**Landed (c), 2026-11-01.** `Learning/PACBayesMcAllester` takes
`PACBayesLinear`'s context. `gap_pos i m = Rmax 0 (risk_gap …)`;
`gap_pos_bounds` (`0 ≤ Δ₊ ≤ 1`, for `m > 0`) and `gap_pos_tail`
(Chernoff at `λ = 4ε` on `gap_subgaussian`; `ε = 0` separately, where
the bound is `1`) feed `exp_square_tail`. `jensen_pmf` is Jensen for
a square on `sum_range`, proved from `0 ≤ Σ p (y - μ)²` because
`Optimization/Jensen.jensen_square` is over `sum_f_R0`.
`pac_bayes_mcallester` has the exceptional set `ge_event W (m/δ)` and
finishes with `Sqrt.abs_le_sqrt` and `Rle_abs`. With (a)-(c) present
the node is done for finite classes; a general `H` still needs
posteriors as measures and `dQ/dP`.

**Checked against.** Shalev-Shwartz and Ben-David, authors' online
copy, pp. 415–417 (text, and the rendered pp. 416, 417); McAllester,
arXiv 1307.2118v1, section 3 (LaTeX source); McAllester (1999) not
read; step 1's repair and step 6's bound are this hint's; the
statements typechecked at `05b6a89`.

## PAC-Bayes bounds (a2)

Continues "PAC-Bayes bounds". Ready: (a) is present.

**Statements.** McAllester, arXiv 1307.2118v1, section 3, p. 4
(definitions: `L(Q)`, `L̂(Q)` over a sample of size `N`, `D(Q, P)` the
KL divergence) and Theorem 2, p. 5. Losses lie in `[0, L_max]` (section 2,
p. 2).

- F1 (Theorem 2, (2), p. 5). For `λ > 1/2` fixed before the sample, with
  probability at least `1 − δ`, for all `Q`,
  `L(Q) ≤ (1/(1 − 1/(2λ))) (L̂(Q) + (λ L_max/N)(D(Q, P) + ln(1/δ)))`.
- F2 (Theorem 2, (3), p. 5). For `λ_1, …, λ_k` fixed before the sample,
  with probability at least `1 − δ`, for all `Q`,
  `L(Q) ≤ min_i (1/(1 − 1/(2λ_i))) (L̂(Q) + (λ_i L_max/N)(D(Q, P) + ln(k/δ)))`.

Departures: a finite class of `N` hypotheses with a prior `q` and
posteriors `p` on `{0, …, N − 1}`, as `pac_bayes_linear`; the source
allows any rule set. The sample size is `m`, not `N`. F2 is stated for
every `j < k` on one event, which gives the minimum.

**Route.** Following McAllester, appendix A, pp. 13-14 (adapted there
from Catoni).

1. Rescale to `L_max = 1` (p. 13); L9 undoes it.
2. L1: `e^{γx} ≤ 1 − x + x e^γ` on `[0, 1]`, `exp_chord` at `a = 0`,
   `b = 1`.
3. L5, (17) (p. 13): for one hypothesis,
   `E e^{m D_γ(L̂, L)} ≤ 1`, with `D_γ(q, p) = γq − ln(1 − p + p e^γ)`.
   `e^{m D_γ}` is `Π_k e^{γ loss(z_k)} / (1 − L + L e^γ)^m`; take the
   product of expectations (`expectation_prod_nonneg`) and bound each
   factor by L1 and `E loss(z_k) = L` (`risk_at`).
4. (18)-(19) (pp. 13-14): `W = Σ_i q_i e^{m D_γ(L̂_i, L_i)}` has
   `E W ≤ 1`; Markov's inequality gives the event `B = {1/δ ≤ W}` with
   `P B ≤ δ`. Build `B` as `pac_bayes_linear` builds its event.
5. (20) (p. 14) off `B`: `donsker_varadhan` with `g_i = m D_γ(L̂_i, L_i)`
   gives `Σ_i p_i D_γ(L̂_i, L_i) ≤ (KL(p‖q) + ln(1/δ))/m`.
6. (21) (p. 14): L3, joint convexity, gives
   `D_γ(Σ p_i L̂_i, Σ p_i L_i) ≤ Σ p_i D_γ(L̂_i, L_i)`.
7. Lemma 2 (p. 14), corrected (see Faults): L4, then L2, at
   `γ = −1/λ ∈ (−2, 0)`. Its proof: `1 − p + p e^γ ≥ e^{γq − c}` gives
   `p ≤ (1 − e^{γq − c})/(1 − e^γ)`; then `e^{γq − c} ≥ 1 + γq − c`
   (`exp_ineq1_le`) in the numerator and `e^γ ≤ 1 + γ + γ²/2` (L2) in the
   denominator.
8. L6 (F1) from steps 4-7. L7 (F2): apply step 4 with `δ/k` for each `λ_j`
   and take the union of the `k` events.

**Lemmas in build order.**

L0 (definition). `D_γ(q, p) = γq − ln(1 − p + p e^γ)`, with a test.

```coq
Definition bernoulli_dual (gam q p : R) : R := gam * q - ln (1 - p + p * exp gam).

Example bernoulli_dual_zero (q p : R) : bernoulli_dual 0 q p = 0.
Proof.
  unfold bernoulli_dual. rewrite exp_0.
  assert (e : 1 - p + p * 1 = 1) by cring_paths.
  rewrite e, ln_1. cring_paths.
Qed.
```

L1. `e^{γx} ≤ 1 − x + x e^γ` for `x ∈ [0, 1]`.

```coq
Lemma exp_chord01 (gam x : R) (h0 : 0 ≤ x) (h1 : x ≤ 1)
  : exp (gam * x) ≤ 1 - x + x * exp gam.
```

L2. `e^γ ≤ 1 + γ + γ²/2` for `γ ≤ 0`; by `MeanValue.deriv_compare` twice,
as the bandit hints do for `2 + y² ≤ e^y + e^{−y}`.
`ExpDerivative.exp_ineq_quadratic` is weaker (`γ²/(1 − γ)`) and does not
give Lemma 2's constant.

```coq
Lemma exp_nonpos_quadratic (gam : R) (hg : gam ≤ 0) : exp gam ≤ 1 + gam + gam * gam / 2.
```

L3. Joint convexity of `D_γ`: linear in `q`, `−ln` of an affine map in
`p` (concavity of `ln` from `ln_le_sub1`).

```coq
Lemma bernoulli_dual_jensen (N : nat) (w : nat -> R) (hw : IsPmf N w) (gam : R)
  (q p : nat -> R) (hp : forall i, (i < N)%nat -> (0 ≤ p i) * (p i ≤ 1))
  : bernoulli_dual gam (sum_range (fun i => w i * q i) N) (sum_range (fun i => w i * p i) N)
    ≤ sum_range (fun i => w i * bernoulli_dual gam (q i) (p i)) N.
```

L4. Lemma 2, corrected: for `λ > 1/2`, `D_{−1/λ}(q, p) ≤ c` gives
`p ≤ (q + λc)/(1 − 1/(2λ))`.

```coq
Lemma bernoulli_dual_invert (lam q p c : R) (hlam : / 2 < lam)
  (hq : 0 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (h : bernoulli_dual (- / lam) q p ≤ c)
  : p ≤ (q + lam * c) / (1 - / (2 * lam)).
```

L5-L7 in a section with `PACBayesLinear`'s context, with
`#[local] Existing Instance measurable_R`:

```coq
  Context {X Z : Type} `{IsSigmaAlgebra X}
    `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (loss : nat -> Z -> R) (mloss : forall i, IsMeasurableMap (loss i))
    (hloss : forall i w, (0 ≤ loss i w) * (loss i w ≤ 1)).
```

L5, (17). `E e^{m D_γ(L̂_S(h_i), L_D(h_i))} ≤ 1`.

```coq
  Lemma bernoulli_dual_mgf (i m : nat) (gam : R)
    : expectation P (fun x => exp (INR m * bernoulli_dual gam (emp_risk z loss i m x) (risk P z loss i)))
      ≤ 1.
```

L6 (F1, `L_max = 1`).

```coq
  Theorem pac_bayes_lambda (N m : nat) (hm : (0 < m)%nat)
    (q : nat -> R) (hq : forall i, (i < N)%nat -> 0 < q i) (sq : sum_range q N = 1)
    (lam : R) (hlam : / 2 < lam) (delta : R) (hd : 0 < delta)
    : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
        (forall (x : X) (p : nat -> R), ~ B x -> IsPmf N p
         -> sum_range (fun i => p i * risk P z loss i) N
            ≤ (sum_range (fun i => p i * emp_risk z loss i m x) N
               + lam / INR m * (kl_fin p q N + ln (/ delta))) / (1 - / (2 * lam))))}.
```

L7 (F2, `L_max = 1`).

```coq
  Theorem pac_bayes_lambda_union (N m k : nat) (hm : (0 < m)%nat) (hk : (0 < k)%nat)
    (q : nat -> R) (hq : forall i, (i < N)%nat -> 0 < q i) (sq : sum_range q N = 1)
    (lams : nat -> R) (hlam : forall j, (j < k)%nat -> / 2 < lams j) (delta : R) (hd : 0 < delta)
    : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
        (forall (x : X) (p : nat -> R) (j : nat), ~ B x -> IsPmf N p -> (j < k)%nat
         -> sum_range (fun i => p i * risk P z loss i) N
            ≤ (sum_range (fun i => p i * emp_risk z loss i m x) N
               + lams j / INR m * (kl_fin p q N + ln (INR k / delta))) / (1 - / (2 * lams j))))}.
```

L8 (F1 for losses in `[0, L_max]`), in the same context with `lmax`,
`hlmax : 0 < lmax` and `hloss` bounded by `lmax`: apply L6 to
`loss / L_max`. (L7's rescaled form is the same; not stated.)

```coq
  Corollary pac_bayes_lambda_lmax (N m : nat) (hm : (0 < m)%nat)
    (q : nat -> R) (hq : forall i, (i < N)%nat -> 0 < q i) (sq : sum_range q N = 1)
    (lam : R) (hlam : / 2 < lam) (delta : R) (hd : 0 < delta)
    : {B : X -> HProp & prod (is_measurable B) (prod (P B ≤ delta)
        (forall (x : X) (p : nat -> R), ~ B x -> IsPmf N p
         -> sum_range (fun i => p i * risk P z loss i) N
            ≤ (sum_range (fun i => p i * emp_risk z loss i m x) N
               + lam * lmax / INR m * (kl_fin p q N + ln (/ delta))) / (1 - / (2 * lam))))}.
```

**Already in Quince.** `Learning/PACBayesLinear` (`IsPmf`, `risk_gap`,
`scaled_gap`, `gap_subgaussian`, `pac_bayes_linear`: the event, Markov
and Donsker-Varadhan pattern to copy), `PACBayesMcAllester`
(`pac_bayes_mcallester` is Shalev-Shwartz and Ben-David's Theorem 31.1,
so the name is taken), `Probability/FiniteKL` (`kl_fin`,
`donsker_varadhan`, `tilt_pos`), `Analysis/HoeffdingBound` (`exp_chord`),
`Analysis/Exp` (`exp_0`, `exp_ineq1_le`, `exp_tangent`), `Analysis/Ln`
(`ln_1`, `ln_le_sub1`, `ln_mult`, `ln_le`), `Analysis/MeanValue`
(`deriv_compare`), `Probability/IndependentSeqNonneg`
(`expectation_prod_nonneg`), `IndependentBlock`
(`expectation_prod_from`), `MarkovIntegral` (`markov`), `Symmetrisation`
(`risk_at`). Missing: L0-L8.

**Obstacles.** Step 3 needs the independence of
`x ↦ e^{γ loss_i(z_k x)}` over `k`, which `PACBayesLinear` reaches through
Hoeffding's machinery; reuse its route to `IndependentRVSeq`. The divisor
`1 − 1/(2λ)` is positive only for `λ > 1/2`; keep `hlam` strict. Name the
file `Learning/PACBayesLambda` (no clash at `5b0ed38c`). `pitfalls.md`,
Instance search: missing or wrong instances (`measurable_R`, met here)
and Universes: measures and σ-algebras apply.

**Split.**

1. (x1) L0-L4: the real-number lemmas; locators (17) p. 13, (21) and
   Lemma 2 p. 14. One session, about two files.
2. (x2) L5-L8: the probabilistic part and F1, F2; locators Theorem 2,
   (2) and (3), p. 5, and (17)-(20), pp. 13-14. Needs (x1).

**Faults in the source.** Checked on the rendered p. 14 and in the text.

1. Lemma 2 (p. 14) assumes `D_{−1/λ}(p, q) ≤ c`, but its proof starts from
   `qγ − ln(1 − p + p e^γ) ≤ c`, which is `D_γ(q, p)`, and (21) supplies
   `D_γ(L̂(Q), L(Q))`. The arguments are swapped in the statement. Correct
   form: `D_{−1/λ}(q, p) ≤ c ⇒ p ≤ (q + λc)/(1 − 1/(2λ))`. Checked by hand
   at `q = 0.1`, `c = 0.05`, `λ = 1`: the exact bound on `p` is about
   `0.2204`, below the lemma's `0.3`.
2. (19) (p. 14) writes `L(h, P)` for `L(h)`.
3. The remark after (17) (p. 13) chains `≥` and then `≤`, so it shows
   nothing; nothing later uses it.
4. Below (3) (p. 5) the text says one can assume `1/2 ≤ λ ≤ 10`; at
   `λ = 1/2` the factor `1/(1 − 1/(2λ))` is undefined. Use `λ > 1/2`.

**Checked against.** McAllester, arXiv 1307.2118v1, pp. 2, 4 (page text),
pp. 5, 13–14 (rendered pages). The Quince declarations named were found by
`git grep` at `5b0ed38c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.
