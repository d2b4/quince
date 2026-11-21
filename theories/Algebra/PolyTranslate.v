(** The translate of a polynomial ([ptranslate]): the polynomial [f (z + w)] of [z],
    with the same degree and top coefficient, so monic when [f] is
    ([ismonicdeg_ptranslate]).

    Original. Kneser's proof of the fundamental theorem of algebra applies the Kneser
    Lemma to these translates.

    Contents:
    1. The translate and its value
    2. The coefficients of a translate

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Monoid Ring CRingTactic.
From Quince.Algebra Require Import Polynomial PolyList PolyRing PolyDegree
  PolyEval PolyRoots.

Local Open Scope hierarchy_scope.

Section Translate.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  (** * 1. The translate and its value *)

  Definition ptranslate (w : R) (F : P) : P := peval const (var + const w) F.

  Example ptranslate_var (w : R) : ptranslate w var = var + const w := peval_var const _.

  Example ptranslate_const (w a : R) : ptranslate w (const a) = const a
    := peval_const const _ a.

  Theorem eval_ptranslate (w : R) (F : P) (z : R)
    : eval (ptranslate w F) z = eval F (z + w).
  Proof.
    revert F. srapply Quotient_ind_hprop. intro p.
    change (eval (leval const (var + const w) p) z = leval idmap (z + w) p).
    induction p as [| a q IH].
    - reflexivity.
    - change (eval (const a + (var + const w) * leval const (var + const w) q) z
        = a + (z + w) * leval idmap (z + w) q).
      rewrite eval_plus, eval_mult, eval_plus, eval_const, eval_const, eval_var, IH.
      reflexivity.
  Qed.

  (** * 2. The coefficients of a translate *)

  Lemma pcoeff_step_0 (w a : R) (F : P)
    : pcoeff (const a + (var + const w) * F) 0 = a + w * pcoeff F 0.
  Proof.
    rewrite pcoeff_plus, ring_distr_r, var_mult, const_mult, pcoeff_plus, pcoeff_shift_zero,
      pcoeff_scalar.
    change (a + (0 + w * pcoeff F 0) = a + w * pcoeff F 0).
    cring_paths.
  Qed.

  Lemma pcoeff_step_S (w a : R) (F : P) (j : nat)
    : pcoeff (const a + (var + const w) * F) (S j) = pcoeff F j + w * pcoeff F (S j).
  Proof.
    rewrite pcoeff_plus, ring_distr_r, var_mult, const_mult, pcoeff_plus, pcoeff_shift,
      pcoeff_scalar.
    change (0 + (pcoeff F j + w * pcoeff F (S j)) = pcoeff F j + w * pcoeff F (S j)).
    cring_paths.
  Qed.

  Lemma leval_translate_deg (w : R) (p : list R)
    : forall m, (forall k, coeff p (m + k) = 0) -> deg_lt (leval const (var + const w) p) m.
  Proof.
    induction p as [| a q IH]; intros m hp k.
    - reflexivity.
    - change (pcoeff (const a + (var + const w) * leval const (var + const w) q) (m + k) = 0).
      destruct m as [| m].
      + assert (hq : deg_lt (leval const (var + const w) q) O).
        { exact (IH O (fun k' => hp (S k'))). }
        destruct k as [| k].
        * change (pcoeff (const a + (var + const w) * leval const (var + const w) q) 0 = 0).
          assert (ea : a = 0) by exact (hp O).
          rewrite pcoeff_step_0, (hq O), ea.
          cring_paths.
        * change (pcoeff (const a + (var + const w) * leval const (var + const w) q) (S k) = 0).
          rewrite pcoeff_step_S, (hq k), (hq (S k)).
          cring_paths.
      + assert (hq : deg_lt (leval const (var + const w) q) m).
        { exact (IH m (fun k' => hp k')). }
        change (pcoeff (const a + (var + const w) * leval const (var + const w) q) (S (m + k)) = 0).
        rewrite pcoeff_step_S, (hq k), (deg_lt_pcoeff _ m (S (m + k)) hq _).
        cring_paths.
  Qed.

  Lemma leval_translate_top (w : R) (p : list R)
    : forall m, (forall k, coeff p (S m + k) = 0)
      -> pcoeff (leval const (var + const w) p) m = coeff p m.
  Proof.
    induction p as [| a q IH]; intros m hp.
    - reflexivity.
    - change (pcoeff (const a + (var + const w) * leval const (var + const w) q) m
        = coeff (a :: q) m).
      destruct m as [| m].
      + rewrite pcoeff_step_0, (leval_translate_deg w q O (fun k => hp k) O).
        change (a + w * 0 = a). cring_paths.
      + rewrite pcoeff_step_S, (IH m (fun k => hp k)).
        change (coeff q m + w * pcoeff (leval const (var + const w) q) (S m) = coeff q m).
        rewrite (deg_lt_pcoeff _ (S m) (S m) (leval_translate_deg w q (S m) (fun k => hp k))
          (leq_refl _)).
        cring_paths.
  Qed.

  Theorem ismonicdeg_ptranslate (w : R) (F : P) (d : nat) (hF : IsMonicDeg F d)
    : IsMonicDeg (ptranslate w F) d.
  Proof.
    revert F hF. unfold IsMonicDeg. srapply Quotient_ind_hprop. intros p [h1 h2].
    exact (leval_translate_top w p d h2 @ h1, leval_translate_deg w p (S d) h2).
  Qed.

End Translate.
