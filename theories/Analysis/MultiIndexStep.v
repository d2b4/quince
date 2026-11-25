(** One step down in a multi-index: the last index at which a multi-index [α] is nonzero
    ([mlast_nz], or [inr tt] when [α] is zero), and [α] less one at an index [l]
    ([mdec]), whose degree is one less when [α_l > 0] ([mdeg_mdec]). The reduction of a
    system of order [q] to first order (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem
    by majorants, sub-node (h1c2a)) moves one unit of a multi-index of degree [q] from a
    spatial index to the last one.

    Original, written in docs/hints/28-pde.md, for the step [α ↦ (…, α_ℓ − 1, …, α_n + 1)]
    with some [α_ℓ > 0] of Gantumur, MATH 580 Lecture Notes 2 (McGill, 2011), proof of
    Corollary 20, (57), p. 11; the notes take any such [ℓ], and [mlast_nz] takes the last.

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import FinSnoc.
From Quince.Analysis Require Import MultiIndex.

(** * 1. The last nonzero index *)

(** The last index at which [α] is nonzero, or [inr tt] when [α] is zero. *)
Fixpoint mlast_nz {n : nat} : (Fin n -> nat) -> Fin n + Unit
  := match n return (Fin n -> nat) -> Fin n + Unit with
     | 0%nat => fun _ => inr tt
     | S n' => fun α =>
         match α (inr tt) with
         | S _ => inl (inr tt)
         | 0%nat => match mlast_nz (fun j => α (inl j)) with
                    | inl l => inl (inl l)
                    | inr _ => inr tt
                    end
         end
     end.

Example mlast_nz_ex : mlast_nz (fin_snoc (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i)
                        2%nat) 1%nat) 0%nat) = inl (inl (inr tt))
  := idpath.

(** [α] less one at [l]. *)
Fixpoint mdec {n : nat} : Fin n -> (Fin n -> nat) -> Fin n -> nat
  := match n return Fin n -> (Fin n -> nat) -> Fin n -> nat with
     | 0%nat => fun l _ => Empty_rec l
     | S n' => fun l α =>
         match l with
         | inl l' => fin_snoc (mdec l' (fun j => α (inl j))) (α (inr tt))
         | inr _ => fin_snoc (fun j => α (inl j)) (nat_pred (α (inr tt)))
         end
     end.

Example mdec_ex : mdec (n := 2) (inl (inr tt))
                    (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 2%nat) 1%nat)
                    (inl (inr tt)) = 1%nat
  := idpath.

(** * 2. Degrees *)

Lemma mlast_nz_pos {n : nat} (α : Fin n -> nat) (l : Fin n)
  (h : mlast_nz α = inl l) : (0 < α l)%nat.
Proof.
  revert α l h. induction n as [| n IH]; intros α l h.
  - destruct l.
  - cbn in h. set (a := α (inr tt)) in h. assert (ea : α (inr tt) = a) by reflexivity.
    clearbody a. destruct a as [| a].
    + set (w := mlast_nz (fun j => α (inl j))) in h.
      assert (ew : mlast_nz (fun j => α (inl j)) = w) by reflexivity.
      clearbody w. destruct w as [l' | []].
      * destruct (path_sum_inl _ h). exact (IH _ l' ew).
      * destruct (inr_ne_inl _ _ h).
    + destruct (path_sum_inl _ h). rewrite ea. exact _.
Qed.

Lemma mlast_nz_zero {n : nat} (α : Fin n -> nat) (h : mlast_nz α = inr tt)
  : mdeg α = 0%nat.
Proof.
  revert α h. induction n as [| n IH]; intros α h.
  - reflexivity.
  - cbn in h. set (a := α (inr tt)) in h. assert (ea : α (inr tt) = a) by reflexivity.
    clearbody a. destruct a as [| a].
    + set (w := mlast_nz (fun j => α (inl j))) in h.
      assert (ew : mlast_nz (fun j => α (inl j)) = w) by reflexivity.
      clearbody w. destruct w as [l' | []].
      * destruct (inl_ne_inr _ _ h).
      * change (nat_add (mdeg (fun j => α (inl j))) (α (inr tt)) = 0%nat).
        rewrite (IH _ ew), ea. reflexivity.
    + destruct (inl_ne_inr _ _ h).
Qed.

Lemma mdeg_mdec {n : nat} (α : Fin n -> nat) (l : Fin n) (h : (0 < α l)%nat)
  : S (mdeg (mdec l α)) = mdeg α.
Proof.
  revert α l h. induction n as [| n IH]; intros α l h.
  - destruct l.
  - destruct l as [l' | []].
    + change (S (nat_add (mdeg (mdec l' (fun j => α (inl j)))) (α (inr tt)))
              = nat_add (mdeg (fun j => α (inl j))) (α (inr tt))).
      rewrite <- (IH (fun j => α (inl j)) l' h). reflexivity.
    + change (S (nat_add (mdeg (fun j => α (inl j))) (nat_pred (α (inr tt))))
              = nat_add (mdeg (fun j => α (inl j))) (α (inr tt))).
      set (a := α (inr tt)) in *. assert (ea : α (inr tt) = a) by reflexivity.
      clearbody a. rewrite ea in h. destruct a as [| a].
      * destruct (not_lt_zero_r _ h).
      * cbn. exact (nat_add_succ_r _ _)^.
Qed.
