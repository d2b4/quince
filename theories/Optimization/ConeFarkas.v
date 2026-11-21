(** Farkas's lemma in conic form, over an ordered field. For vectors
    [a₁, …, a_K] and [b] in [Fⁿ], either [b] is a non-negative
    combination [Σ αᵢ aᵢ], or some [v] has [⟨aᵢ, v⟩ ≥ 0] for every [i]
    and [⟨b, v⟩ < 0] ([cone_alternative]).

    The rows [Σᵢ αᵢ aᵢⱼ ≤ bⱼ], [-Σᵢ αᵢ aᵢⱼ ≤ -bⱼ] and [-αᵢ ≤ 0] in the
    unknowns [α] go to [Farkas.fm_alternative]. A row [(c, s)] of their
    cone has some [v] with [cᵢ ≤ ⟨aᵢ, v⟩] for every [i] and
    [s = ⟨b, v⟩] ([cone_witness], by induction on the cone: the rows
    take [v = eⱼ], [-eⱼ] and [0]); at the contradiction row [(0, c)],
    [c < 0], that [v] is the certificate.

    Original over Optimization/LinearCone and Farkas: the conic form
    of the lemma that Farkas states for [A x ≤ b].

    Contents:
    1. The rows
    2. The cone of the rows
    3. The alternative
    4. Examples

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.Hierarchy Require Import ListLength.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Orders.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import Field.
From Quince.Hierarchy Require Import DecField.
From Quince.Hierarchy Require Import OrderedRing.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import ListPairs.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Optimization Require Import LinearCone Farkas.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section ConeFarkas.

  Context {F : Type} `{IsOrderedField F} `{Funext}.

  Local Notation RowF n := (Row (F := F) n).

  Lemma fbasis_nonneg (n : nat) (i l : Fin n) : 0 ≤ fbasis (R := F) n i l.
  Proof.
    rewrite fbasis_at. unfold kronecker.
    destruct (dec_paths l i); linarith.
  Qed.

  Context {n K : nat} (a : Fin K -> fvec (R := F) n) (b : fvec (R := F) n).

  (** * 1. The rows *)

  (** [Σᵢ αᵢ aᵢⱼ ≤ bⱼ]. *)
  Definition cone_row_le (j : Fin n) : RowF K := (fun i => a i j, b j).

  (** [-Σᵢ αᵢ aᵢⱼ ≤ -bⱼ]. *)
  Definition cone_row_ge (j : Fin n) : RowF K := (fun i => - a i j, - b j).

  (** [-αᵢ ≤ 0]. *)
  Definition cone_row_pos (i : Fin K) : RowF K := (fun l => - fbasis K i l, 0).

  Definition cone_rows : list (RowF K)
    := fin_list n cone_row_le ++ (fin_list n cone_row_ge ++ fin_list K cone_row_pos).

  (** * 2. The cone of the rows *)

  Definition ConeWitness (r : RowF K) : Type
    := {v : fvec n & (forall i, fst r i ≤ dot (a i) v) * (snd r = dot b v)}%type.

  Lemma cone_witness (r : RowF K) (h : in_cone (fun r => InList r cone_rows) r)
    : ConeWitness r.
  Proof.
    induction h as [| r s t p w h IH].
    - refine (0; (fun i => _, _)); cbn.
      + rewrite dot_zero_r. linarith.
      + exact (dot_zero_r _)^.
    - destruct IH as [v [hv ev]].
      assert (g : ConeWitness r).
      { destruct ((equiv_inlist_app _ _ r)^-1 s) as [s1 | s23].
        - destruct (inlist_fin_list n _ r s1) as [j e]. destruct e.
          refine (fbasis n j; (fun i => _, _)); cbn.
          + rewrite dot_fbasis_r. linarith.
          + exact (dot_fbasis_r _ j)^.
        - destruct ((equiv_inlist_app _ _ r)^-1 s23) as [s2 | s3].
          + destruct (inlist_fin_list n _ r s2) as [j e]. destruct e.
            refine (- fbasis n j; (fun i => _, _)); cbn.
            * rewrite dot_neg_r, dot_fbasis_r. linarith.
            * rewrite dot_neg_r, dot_fbasis_r. reflexivity.
          + destruct (inlist_fin_list K _ r s3) as [i e]. destruct e.
            refine (0; (fun l => _, _)); cbn.
            * rewrite dot_zero_r. pose proof (fbasis_nonneg K i l). linarith.
            * exact (dot_zero_r _)^. }
      destruct g as [u [hu eu]].
      refine (scalar t u + v; (fun i => _, _)); cbn.
      + rewrite dot_plus_r, dot_scalar_r.
        pose proof (mult_le_l _ _ _ p (hu i)). pose proof (hv i). linarith.
      + rewrite dot_plus_r, dot_scalar_r, eu, ev. reflexivity.
  Qed.

  (** * 3. The alternative *)

  Theorem cone_alternative
    : {alpha : fvec K & prod (forall i, 0 ≤ alpha i)
                          (forall j, dot alpha (fun i => a i j) = b j)}
      + {v : fvec n & prod (forall i, 0 ≤ dot (a i) v) (dot b v < 0)}.
  Proof.
    destruct (fm_alternative K cone_rows) as [[x hx] | [c [kc hc]]].
    - left. destruct (for_all_app_split _ _ _ hx) as [h1 h23].
      destruct (for_all_app_split _ _ _ h23) as [h2 h3].
      refine (x; (fun i => _, fun j => _)).
      + pose proof (for_all_fin_list _ K _ h3 i) as k.
        unfold row_holds, cone_row_pos in k; cbn in k.
        rewrite dot_neg_l, (dot_comm (fbasis K i) x), dot_fbasis_r in k. linarith.
      + pose proof (for_all_fin_list _ n _ h1 j) as k1.
        pose proof (for_all_fin_list _ n _ h2 j) as k2.
        unfold row_holds, cone_row_le, cone_row_ge in k1, k2; cbn in k1, k2.
        assert (e : dot (fun i => - a i j) x = - dot (fun i => a i j) x)
          by exact (dot_neg_l (fun i => a i j) x).
        rewrite e in k2.
        rewrite (dot_comm x). linarith.
    - right. destruct (cone_witness _ hc) as [v [hv ev]].
      refine (v; (fun i => hv i, _)). cbn in ev. rewrite <- ev. exact kc.
  Qed.

End ConeFarkas.

(** * 4. Examples *)

Section Examples.

  Context {F : Type} `{IsOrderedField F} `{Funext}.

  Example cone_row_le_at {n K : nat} (a : Fin K -> fvec (R := F) n) (b : fvec n) (j : Fin n)
    : cone_row_le a b j = ((fun i => a i j), b j)
    := idpath.

  Example cone_row_pos_at {K : nat} (i : Fin K)
    : cone_row_pos i = ((fun l => - fbasis (R := F) K i l), 0)
    := idpath.

  Example cone_row_ge_at {n K : nat} (a : Fin K -> fvec (R := F) n) (b : fvec n) (j : Fin n)
    : cone_row_ge a b j = ((fun i => - a i j), - b j)
    := idpath.

  (** With no unknowns and one coordinate, the rows are [0 ≤ b₀] and
      [0 ≤ -b₀]. *)
  Example cone_rows_one (a : Fin 0 -> fvec (R := F) 1) (b : fvec 1)
    : cone_rows a b = cone_row_le a b (inr tt) :: cone_row_ge a b (inr tt) :: nil
    := idpath.

  Example cone_witness_at {n K : nat} (a : Fin K -> fvec (R := F) n) (b : fvec n) (r : Row K)
    : ConeWitness a b r = {v : fvec n & (forall i, fst r i ≤ dot (a i) v) * (snd r = dot b v)}%type
    := idpath.

End Examples.
