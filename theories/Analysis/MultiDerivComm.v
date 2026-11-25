(** The termwise derivatives of a coefficient family commute. With [α] plus one at [l]
    ([minc]), the derivative along [x_i] reads [∂_i a (α) = (α_i + 1) a (α + e_i)]
    ([mps_deriv_minc]), so [∂_i ∂_j a = ∂_j ∂_i a] ([mps_deriv_comm]). The derivative along
    a multi-index, [MultiDerivIter.mps_dmulti], takes its units from the last nonzero index
    of [γ]; by commutation it is [∂_l ∂^(γ − e_l)] for any [l] with [γ_l > 0]
    ([mps_dmulti_step]), and [∂^(γ + e_l) = ∂_l ∂^γ] ([mps_dmulti_minc]).

    Original, written for docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by
    majorants, sub-node (h1c2c1), for Gantumur, MATH 580 Lecture Notes 2 (McGill, 2011),
    proof of Corollary 20, p. 11, which obtains the initial value of [u_(α,i)] from that of
    [∂_n^(α_n) u_i] in (54) by applying [∂_1^(α_1) ⋯ ∂_(n−1)^(α_(n−1))]. That these factors
    commute, so that [∂_ℓ ∂'^(α') ψ_(i,k) = ∂'^(α' + e_ℓ) ψ_(i,k)], is not stated there.

    Contents:
    1. One more at an index
    2. Commuting derivatives
    3. The derivative along a multi-index, from any index

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import FinSnoc.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiIndexStep.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiDerivIter.
Local Open Scope hierarchy_scope.

(** * 1. One more at an index *)

(** [α] plus one at [l], [α + e_l]. *)
Fixpoint minc {n : nat} : Fin n -> (Fin n -> nat) -> Fin n -> nat
  := match n return Fin n -> (Fin n -> nat) -> Fin n -> nat with
     | 0%nat => fun l _ => Empty_rec l
     | S n' => fun l α =>
         match l with
         | inl l' => fin_snoc (minc l' (fun j => α (inl j))) (α (inr tt))
         | inr _ => fin_snoc (fun j => α (inl j)) (S (α (inr tt)))
         end
     end.

Example minc_ex : minc (n := 2) (inl (inr tt))
                    (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 2%nat) 1%nat)
                    (inl (inr tt)) = 3%nat
  := idpath.

Lemma minc_eq {n : nat} (l : Fin n) (α : Fin n -> nat) : minc l α l = S (α l).
Proof.
  revert l α. induction n as [| n IH]; intros l α; [destruct l |].
  destruct l as [l' | []]; [exact (IH l' _) | reflexivity].
Qed.

Lemma minc_ne {n : nat} (l j : Fin n) (α : Fin n -> nat) (h : l <> j) : minc l α j = α j.
Proof.
  revert l j α h. induction n as [| n IH]; intros l j α h; [destruct l |].
  destruct l as [l' | []], j as [j' | []].
  - exact (IH l' j' _ (fun e => h (ap inl e))).
  - reflexivity.
  - reflexivity.
  - destruct (h idpath).
Qed.

Lemma mdec_eq {n : nat} (l : Fin n) (α : Fin n -> nat) : mdec l α l = nat_pred (α l).
Proof.
  revert l α. induction n as [| n IH]; intros l α; [destruct l |].
  destruct l as [l' | []]; [exact (IH l' _) | reflexivity].
Qed.

Lemma mdec_ne {n : nat} (l j : Fin n) (α : Fin n -> nat) (h : l <> j) : mdec l α j = α j.
Proof.
  revert l j α h. induction n as [| n IH]; intros l j α h; [destruct l |].
  destruct l as [l' | []], j as [j' | []].
  - exact (IH l' j' _ (fun e => h (ap inl e))).
  - reflexivity.
  - reflexivity.
  - destruct (h idpath).
Qed.

Section Laws.
  Context `{ua : Univalence}.

  Lemma minc_comm {n : nat} (i j : Fin n) (α : Fin n -> nat)
    : minc i (minc j α) = minc j (minc i α).
  Proof.
    apply path_forall; intros x.
    destruct (dec (i = x)) as [ei | ni], (dec (j = x)) as [ej | nj].
    - destruct ei, ej. reflexivity.
    - destruct ei. rewrite minc_eq, (minc_ne j i _ nj), (minc_ne j i _ nj), minc_eq.
      reflexivity.
    - destruct ej. rewrite (minc_ne i j _ ni), minc_eq, minc_eq, (minc_ne i j _ ni).
      reflexivity.
    - rewrite (minc_ne i x _ ni), (minc_ne j x _ nj), (minc_ne j x _ nj), (minc_ne i x _ ni).
      reflexivity.
  Qed.

  Lemma mdec_comm {n : nat} (i j : Fin n) (α : Fin n -> nat)
    : mdec i (mdec j α) = mdec j (mdec i α).
  Proof.
    apply path_forall; intros x.
    destruct (dec (i = x)) as [ei | ni], (dec (j = x)) as [ej | nj].
    - destruct ei, ej. reflexivity.
    - destruct ei. rewrite mdec_eq, (mdec_ne j i _ nj), (mdec_ne j i _ nj), mdec_eq.
      reflexivity.
    - destruct ej. rewrite (mdec_ne i j _ ni), mdec_eq, mdec_eq, (mdec_ne i j _ ni).
      reflexivity.
    - rewrite (mdec_ne i x _ ni), (mdec_ne j x _ nj), (mdec_ne j x _ nj), (mdec_ne i x _ ni).
      reflexivity.
  Qed.

  Lemma mdec_minc {n : nat} (l : Fin n) (α : Fin n -> nat) : mdec l (minc l α) = α.
  Proof.
    apply path_forall; intros x. destruct (dec (l = x)) as [e | ne].
    - destruct e. rewrite mdec_eq, minc_eq. reflexivity.
    - rewrite (mdec_ne l x _ ne), (minc_ne l x _ ne). reflexivity.
  Qed.

  Lemma minc_mdec {n : nat} (l : Fin n) (α : Fin n -> nat) (h : (0 < α l)%nat)
    : minc l (mdec l α) = α.
  Proof.
    apply path_forall; intros x. destruct (dec (l = x)) as [e | ne].
    - destruct e. rewrite minc_eq, mdec_eq.
      destruct (α l); [destruct (not_lt_zero_r _ h) | reflexivity].
    - rewrite (minc_ne l x _ ne), (mdec_ne l x _ ne). reflexivity.
  Qed.

  (** At two different indices, [mdec] and [minc] commute. *)
  Lemma mdec_minc_ne {n : nat} (l l' : Fin n) (α : Fin n -> nat) (h : l <> l')
    : mdec l' (minc l α) = minc l (mdec l' α).
  Proof.
    apply path_forall; intros x.
    destruct (dec (l = x)) as [e | ne], (dec (l' = x)) as [e' | ne'].
    - destruct e, e'. destruct (h idpath).
    - destruct e. rewrite (mdec_ne l' l _ ne'), !minc_eq, (mdec_ne l' l _ ne').
      reflexivity.
    - destruct e'. rewrite mdec_eq, (minc_ne l l' _ ne), (minc_ne l l' _ ne), mdec_eq.
      reflexivity.
    - rewrite (mdec_ne l' x _ ne'), (minc_ne l x _ ne), (minc_ne l x _ ne),
        (mdec_ne l' x _ ne').
      reflexivity.
  Qed.

  Lemma mdeg_minc {n : nat} (l : Fin n) (α : Fin n -> nat) : mdeg (minc l α) = S (mdeg α).
  Proof.
    pose proof (mdeg_mdec (minc l α) l) as h. rewrite minc_eq, mdec_minc in h.
    exact (h _)^.
  Qed.

End Laws.

(** * 2. Commuting derivatives *)

(** [∂_i a (α) = (α_i + 1) a (α + e_i)]. *)
Lemma mps_deriv_minc {n : nat} (i : Fin n) (a : (Fin n -> nat) -> R) (α : Fin n -> nat)
  : mps_deriv n i a α = INR (S (α i)) * a (minc i α).
Proof.
  revert i a α. induction n as [| n IH]; intros i a α; [destruct i |].
  destruct i as [i' | []]; [| reflexivity].
  exact (IH i' _ _).
Qed.

Theorem mps_deriv_comm `{ua : Univalence} {n : nat} (i j : Fin n) (a : (Fin n -> nat) -> R)
  : mps_deriv n i (mps_deriv n j a) = mps_deriv n j (mps_deriv n i a).
Proof.
  apply path_forall; intros α. rewrite !mps_deriv_minc.
  destruct (dec (i = j)) as [e | ne]; [destruct e; reflexivity |].
  rewrite (minc_ne i j _ ne), (minc_ne j i _ (fun e => ne e^)), minc_comm. cring_paths.
Qed.

(** * 3. The derivative along a multi-index, from any index *)

Section Step.
  Context `{ua : Univalence} {n : nat} (a : (Fin n -> nat) -> R).

  Lemma mps_dmulti_fuel_last (d : nat) (γ : Fin n -> nat) (l : Fin n)
    (h : mlast_nz γ = inl l)
    : mps_dmulti_fuel (S d) γ a = mps_deriv n l (mps_dmulti_fuel d (mdec l γ) a).
  Proof. cbn [mps_dmulti_fuel]. rewrite h. reflexivity. Qed.

  (** With [d + 1] units, the first may be taken at any [l] with [γ_l > 0]: when it is not
      the last nonzero index [l0], both orders reduce to [∂_l ∂_(l0)] of [γ − e_l − e_(l0)]
      by induction. *)
  Lemma mps_dmulti_fuel_step (d : nat)
    : forall (γ : Fin n -> nat) (l : Fin n), mdeg γ = S d -> (0 < γ l)%nat ->
      mps_dmulti_fuel (S d) γ a = mps_deriv n l (mps_dmulti_fuel d (mdec l γ) a).
  Proof.
    induction d as [| d IH]; intros γ l hd hl;
      (set (w := mlast_nz γ); assert (ew : mlast_nz γ = w) by reflexivity; clearbody w;
       destruct w as [l0 | []];
       [| pose proof (mlast_nz_zero γ ew) as c; rewrite hd in c;
          destruct (neq_nat_zero_succ _ c^)]);
      rewrite (mps_dmulti_fuel_last _ γ l0 ew);
      (destruct (dec (l0 = l)) as [e | ne]; [destruct e; reflexivity |]);
      pose proof (mlast_nz_pos γ l0 ew) as h0;
      pose proof (mdec_ne l0 l γ ne) as e1.
    - assert (e0 : mdeg (mdec l0 γ) = 0%nat).
      { pose proof (mdeg_mdec γ l0 h0) as e. rewrite hd in e. exact (ap nat_pred e). }
      pose proof (mdeg_mdec (mdec l0 γ) l) as e2. rewrite e1, e0 in e2.
      destruct (neq_nat_zero_succ _ (e2 hl)^).
    - assert (e0 : mdeg (mdec l0 γ) = S d).
      { pose proof (mdeg_mdec γ l0 h0) as e. rewrite hd in e. exact (ap nat_pred e). }
      assert (e3 : mdeg (mdec l γ) = S d).
      { pose proof (mdeg_mdec γ l hl) as e. rewrite hd in e. exact (ap nat_pred e). }
      pose proof (mdec_ne l l0 γ (fun e => ne e^)) as e4.
      rewrite (IH (mdec l0 γ) l e0 (transport _ e1^ hl)).
      rewrite (IH (mdec l γ) l0 e3 (transport _ e4^ h0)).
      rewrite mdec_comm. exact (mps_deriv_comm l0 l _).
  Qed.

  (** [∂^γ a = ∂_l ∂^(γ − e_l) a] for any [l] with [γ_l > 0]. *)
  Theorem mps_dmulti_step (γ : Fin n -> nat) (l : Fin n) (h : (0 < γ l)%nat)
    : mps_dmulti γ a = mps_deriv n l (mps_dmulti (mdec l γ) a).
  Proof.
    unfold mps_dmulti. rewrite <- (mdeg_mdec γ l h).
    exact (mps_dmulti_fuel_step _ γ l (mdeg_mdec γ l h)^ h).
  Qed.

  (** [∂^(γ + e_l) a = ∂_l ∂^γ a]. *)
  Lemma mps_dmulti_minc (γ : Fin n -> nat) (l : Fin n)
    : mps_dmulti (minc l γ) a = mps_deriv n l (mps_dmulti γ a).
  Proof.
    pose proof (mps_dmulti_step (minc l γ) l) as h. rewrite minc_eq, mdec_minc in h.
    exact (h _).
  Qed.

End Step.
