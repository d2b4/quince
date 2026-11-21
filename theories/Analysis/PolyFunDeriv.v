(** The derivative of a polynomial function: [polyfun_der hf], computed
    from the derivation [hf : IsPolyFun f] by the sum and product rules,
    is a polynomial function ([polyfun_der_polyfun]) and the derivative
    of [f] at every point ([derivable_polyfun]). So a polynomial function
    is [C¹] on [R].

    Original.

    Contents:
    1. The derivative
    2. Examples

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import PolyFun.

Local Open Scope hierarchy_scope.

(** * 1. The derivative *)

(** The derivative of [f] read off the derivation of [IsPolyFun f]. *)
Fixpoint polyfun_der {f : R -> R} (hf : IsPolyFun f) : R -> R
  := match hf with
     | polyfun_const _ => fun _ => 0
     | polyfun_id => fun _ => 1
     | polyfun_plus _ _ hf1 hg1 => fun x => polyfun_der hf1 x + polyfun_der hg1 x
     | polyfun_mult f1 g1 hf1 hg1
       => fun x => polyfun_der hf1 x * g1 x + f1 x * polyfun_der hg1 x
     end.

Lemma polyfun_der_polyfun {f : R -> R} (hf : IsPolyFun f) : IsPolyFun (polyfun_der hf).
Proof.
  induction hf as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg]; cbn.
  - exact (polyfun_const 0).
  - exact (polyfun_const 1).
  - exact (polyfun_plus _ _ IHf IHg).
  - exact (polyfun_plus _ _ (polyfun_mult _ _ IHf hg) (polyfun_mult _ _ hf IHg)).
Qed.

Theorem derivable_polyfun `{lem : ExcludedMiddle} `{ua : Univalence}
    {f : R -> R} (hf : IsPolyFun f) (x : R)
  : derivable_pt_lim f x (polyfun_der hf x).
Proof.
  induction hf as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg]; cbn.
  - exact (derivable_pt_lim_const c x).
  - exact (derivable_pt_lim_id x).
  - exact (derivable_pt_lim_plus _ _ x _ _ IHf IHg).
  - exact (derivable_pt_lim_mult _ _ x _ _ IHf IHg).
Qed.

(** The derivative of a polynomial function is continuous. *)
Corollary continuity_pt_polyfun_der `{lem : ExcludedMiddle} `{ua : Univalence}
    {f : R -> R} (hf : IsPolyFun f) (x : R)
  : continuity_pt (polyfun_der hf) x.
Proof. exact (polyfun_continuous _ (polyfun_der_polyfun hf) x). Qed.

(** * 2. Examples *)

(** The derivative of [x · x], from its derivation, is [1 · x + x · 1]. *)
Example polyfun_der_square (x : R)
  : polyfun_der (polyfun_mult _ _ polyfun_id polyfun_id) x = 1 * x + x * 1.
Proof. reflexivity. Qed.
