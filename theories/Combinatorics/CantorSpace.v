(** Cantor space [nat → Bool] is equivalent to two copies of itself:
    [cantor_fold] puts [true] or [false] in front of a sequence, and
    [cantor_unfold] splits a sequence by its first term.

    Re-proved from Coq-HoTT Spaces.Cantor onto the Quince tower, with
    upstream's definitions and proofs. Combinatorics/Uncountable proves
    the same space uncountable.

    Contents:
    1. Cantor space and its folding
    2. Cantor space as two copies of itself

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Cantor; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 37 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.

Local Open Scope nat_scope.
Local Open Scope path_scope.

(** * 1. Cantor space and its folding *)

Definition Cantor : Type := nat -> Bool.

Definition cantor_fold : Cantor + Cantor -> Cantor.
Proof.
  intros [c|c]; intros n.
  - destruct n as [|n].
    + exact true.
    + exact (c n).
  - destruct n as [|n].
    + exact false.
    + exact (c n).
Defined. (* data: the folding map *)

Definition cantor_unfold : Cantor -> Cantor + Cantor.
Proof.
  intros c.
  case (c 0).
  - exact (inl (fun n => c n.+1)).
  - exact (inr (fun n => c n.+1)).
Defined. (* data: the unfolding map *)

Example cantor_fold_inl_zero (c : Cantor) : cantor_fold (inl c) 0 = true
  := idpath.

Example cantor_fold_inr_succ (c : Cantor) : cantor_fold (inr c) 3 = c 2
  := idpath.

Example cantor_unfold_const_false
  : cantor_unfold (fun _ => false) = inr (fun _ => false)
  := idpath.

(** * 2. Cantor space as two copies of itself *)

Instance isequiv_cantor_fold `{Funext} : IsEquiv cantor_fold.
Proof.
  refine (isequiv_adjointify _ cantor_unfold _ _).
  - intros c; apply path_arrow; intros n.
    induction n as [|n IH].
    + unfold cantor_unfold.
      case (c 0); reflexivity.
    + unfold cantor_unfold.
      case (c 0); reflexivity.
  - intros [c|c]; apply path_sum; reflexivity.
Defined. (* data: the inverse, [cantor_unfold] *)

Definition equiv_cantor_fold `{Funext} : Cantor + Cantor <~> Cantor
  := Build_Equiv _ _ cantor_fold _.

Definition equiv_cantor_unfold `{Funext} : Cantor <~> Cantor + Cantor
  := Build_Equiv _ _ cantor_unfold (isequiv_inverse equiv_cantor_fold).
