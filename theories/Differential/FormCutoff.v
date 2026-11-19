(** A form on a ball cut off to a form on all of [Rⁿ]. For [F] a form on an open
    [W], with partials [P] of order [1], and [W] containing the ball [|x - c|² < r],
    and [a < b < r], the product [cut_form = χ F] with Differential/SmoothPlateau's
    [χ = ball_plateau c a b] is a form on all of [Rⁿ] ([cut_isformon]), has
    partials there ([cut_ispartials], the Leibniz rule on [W] and [0] where [χ] is
    locally [0]) and vanishes off a box ([cut_compact]). Where [|x - c|² < a] its
    value and partials are [F]'s and [P]'s ([cut_form_near], [cut_partials_near]).

    Original. This is the cut-off a chart's form needs before Stokes's theorem on the
    half-space (Differential/StokesHalf) applies to it.

    Contents:
    1. The cut-off and its partials
    2. Where the plateau is 0
    3. Where the plateau is 1
    4. A form on all of Rⁿ

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Update CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives PartialIncrement OpenVec FrechetDerivative
  ContinuityVec.
From Quince.Tensor Require Import Multilinear Alternating IteratedPartialsOpen.
From Quince.Differential Require Import SmoothPlateau FormSums CkOnCompose HalfSpace Forms
  FormPartials CompactSupportForm.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Cutoff.

  Context `{Funext} {n k : nat} (c : fvec (R := R) n) (a b r : R) (hab : a < b) (hbr : b < r)
    (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    (hW : forall x, dot (x - c) (x - c) < r -> W x) (F : form n k) (P : list (Fin n) -> form n k)
    (hF : IsFormOn W F) (Q : list (Fin n) -> fvec (R := R) n -> R)
    (cQ : PartialsContinuousOn (fun _ => Build_HProp Unit) 1 Q).

  Local Notation chi := (ball_plateau c a b).

  (** * 1. The cut-off and its partials *)

  (** [χ F], read as [0] where [χ] is. *)
  Definition cut_form `{lem : ExcludedMiddle} `{ua : Univalence}
      : form n k := fun x v => chi x * F x v.

  Definition cut_partials `{lem : ExcludedMiddle} `{ua : Univalence} (u : list (Fin n)) : form n k
    := match u with
       | nil => cut_form
       | i :: _ => fun x v => Q (i :: nil) x * F x v + chi x * P (i :: nil) x v
       end.

  Example cut_form_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : fvec (R := R) n) (v : Fin k -> fvec (R := R) n)
    : cut_form x v = chi x * F x v
    := idpath.

  Example cut_partials_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : Fin n) (w : list (Fin n)) (x : fvec (R := R) n)
    (v : Fin k -> fvec (R := R) n)
    : cut_partials (i :: w) x v = Q (i :: nil) x * F x v + chi x * P (i :: nil) x v
    := idpath.

  Local Notation full := (fun _ : fvec (R := R) n => Build_HProp Unit).
  Local Notation u x := (dot (x - c) (x - c)).

  (** * 2. Where the plateau is 0 *)

  Lemma chi_far `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : fvec (R := R) n) (hx : (far_set c b) x) : chi x = 0.
  Proof. exact (ball_plateau_zero c a b x (Rlt_le_incl _ _ hx)). Qed.

  Lemma Q_far `{lem : ExcludedMiddle} `{ua : Univalence}
      (hQ : IsIteratedPartialsOn (fun _ => Build_HProp Unit) 1 (ball_plateau c a b) Q)
      (x : fvec (R := R) n) (hx : (far_set c b) x) (i : Fin n) : Q (i :: nil) x = 0.
  Proof.
    assert (h0 : rpartial chi x i (Q (i :: nil) x)).
    { refine (rpartial_eq_on full isopenvec_full (Q nil) chi x tt i _ (fun z uz => fst hQ z uz) _).
      exact (snd hQ nil (leq_refl 1) x tt i). }
    exact (rpartial_unique_on (far_set c b) (far_open c b) chi (fun _ => 0) x hx i _ _ chi_far h0
             (derivable_pt_lim_const 0 _)).
  Qed.

  (** Every point is near [W] or far from the ball. *)
  Lemma in_domain_or_far `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : fvec (R := R) n) : sum (W x) ((far_set c b) x).
  Proof.
    destruct (Rle_lt_dec r (u x)) as [h | h].
    - right. exact (Rlt_le_trans _ _ _ hbr h).
    - left. exact (hW x h).
  Qed.

  Lemma cut_partials_far `{lem : ExcludedMiddle} `{ua : Univalence}
      (hQ : IsIteratedPartialsOn (fun _ => Build_HProp Unit) 1 (ball_plateau c a b) Q)
      (x : fvec (R := R) n) (hx : (far_set c b) x) (i : Fin n)
    (w : list (Fin n)) (v : Fin k -> fvec (R := R) n) : cut_partials (i :: w) x v = 0.
  Proof.
    cbn. rewrite (Q_far hQ x hx i), (chi_far x hx). cring_paths.
  Qed.

  Lemma cut_form_far `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : fvec (R := R) n) (hx : (far_set c b) x) (v : Fin k -> fvec (R := R) n)
    : cut_form x v = 0.
  Proof. unfold cut_form. rewrite (chi_far x hx). cring_paths. Qed.

  Lemma rpartial_form `{lem : ExcludedMiddle} `{ua : Univalence}
      (hP : IsFormPartialsOn W 1 F P) (y : fvec (R := R) n) (hy : W y) (i : Fin n)
    (v : Fin k -> fvec (R := R) n)
    : rpartial (fun z => F z v) y i (P (i :: nil) y v).
  Proof.
    refine (rpartial_eq_on W oW (fun z => P nil z v) _ y hy i _ (fst (fst (hP v))) _).
    exact (snd (fst (hP v)) nil (leq_refl 1) y hy i).
  Qed.

  (** * 3. Where the plateau is 1 *)

  Lemma chi_near `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : fvec (R := R) n) (hx : (near_set c a) x) : chi x = 1.
  Proof. exact (ball_plateau_one c a b hab x (Rlt_le_incl _ _ hx)). Qed.

  Lemma Q_near `{lem : ExcludedMiddle} `{ua : Univalence}
      (hQ : IsIteratedPartialsOn (fun _ => Build_HProp Unit) 1 (ball_plateau c a b) Q)
      (x : fvec (R := R) n) (hx : (near_set c a) x) (i : Fin n) : Q (i :: nil) x = 0.
  Proof.
    assert (h0 : rpartial chi x i (Q (i :: nil) x)).
    { refine (rpartial_eq_on full isopenvec_full (Q nil) chi x tt i _ (fun z uz => fst hQ z uz) _).
      exact (snd hQ nil (leq_refl 1) x tt i). }
    exact (rpartial_unique_on (near_set c a) (near_open c a) chi (fun _ => 1) x hx i _ _ chi_near h0
             (derivable_pt_lim_const 1 _)).
  Qed.

  Lemma cut_form_near `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : fvec (R := R) n) (hx : (near_set c a) x) (v : Fin k -> fvec (R := R) n)
    : cut_form x v = F x v.
  Proof. unfold cut_form. rewrite (chi_near x hx). cring_paths. Qed.

  Lemma cut_partials_near `{lem : ExcludedMiddle} `{ua : Univalence}
      (hQ : IsIteratedPartialsOn (fun _ => Build_HProp Unit) 1 (ball_plateau c a b) Q)
      (x : fvec (R := R) n) (hx : (near_set c a) x) (i : Fin n)
    (w : list (Fin n)) (v : Fin k -> fvec (R := R) n)
    : cut_partials (i :: w) x v = P (i :: nil) x v.
  Proof.
    cbn. rewrite (Q_near hQ x hx i), (chi_near x hx). cring_paths.
  Qed.

  (** * 4. A form on all of Rⁿ *)

  Theorem cut_isformon `{lem : ExcludedMiddle} `{ua : Univalence} : IsFormOn full cut_form.
  Proof.
    intros x _. destruct (in_domain_or_far x) as [h | h].
    - destruct (hF x h) as [hm ha]. split.
      + constructor.
        * intros v i y z.
          refine (ap (mult (chi x)) (multilinear_plus (f := F x) v i y z) @ _).
          unfold cut_form. cring_paths.
        * intros v i t y.
          refine (ap (mult (chi x)) (multilinear_scalar (f := F x) v i t y) @ _).
          change (chi x * (t * F x (update v i y)) = t * (chi x * F x (update v i y))).
          cring_paths.
      + intros v i j q e. unfold cut_form.
        rewrite (alternating_eq (F x) v i j q e). cring_paths.
    - assert (e0 : cut_form x = fun _ => 0).
      { apply path_forall; intro v. exact (cut_form_far x h v). }
      rewrite e0. split.
      + constructor; intros; cbn beta; [cring_paths | change (0 = r0 * 0 :> R); cring_paths].
      + intros v i j q e. reflexivity.
  Qed.

  Theorem cut_ispartials `{lem : ExcludedMiddle} `{ua : Univalence}
      (hP : IsFormPartialsOn W 1 F P)
      (hQ : IsIteratedPartialsOn (fun _ => Build_HProp Unit) 1 (ball_plateau c a b) Q)
      : IsFormPartialsOn full 1 cut_form cut_partials.
  Proof.
    intro v. split; [split|].
    - intros y _. reflexivity.
    - intros [|l w] hw y _ i; [|destruct (not_lt_zero_r _ (leq_pred' hw))].
      destruct (in_domain_or_far y) as [h | h].
      + exact (rpartial_mult chi (fun z => F z v) y i _ _
                 (rpartial_eq_on full isopenvec_full (Q nil) chi y tt i _ (fun z uz => fst hQ z uz)
                    (snd hQ nil (leq_refl 1) y tt i))
                 (rpartial_form hP y h i v)).
      + refine (transport (fun l => rpartial _ y i l) (cut_partials_far hQ y h i nil v)^ _).
        refine (rpartial_eq_on (far_set c b) (far_open c b) (fun _ => 0) _ y h i _
                  (fun z hz => (cut_form_far z hz v)^) (derivable_pt_lim_const 0 _)).
    - intros w hw y _. destruct (in_domain_or_far y) as [h | h].
      + pose proof (snd (hP v) nil (leq_refl 1) y h) as cPv.
        pose proof (cQ nil (leq_refl 1) y tt) as cQv.
        assert (cF : continuous_at_vec (fun z (_ : Fin 1) => F z v) y).
        { exact (isckon_continuous W oW 0 _ (tr ((fun u y => P u y v); hP v)) y h). }
        assert (cchi : continuous_at_vec (fun z (_ : Fin 1) => chi z) y).
        { exact (isckon_continuous full isopenvec_full 0 _ (tr (Q; (hQ, cQ))) y tt). }
        refine (continuous_at_vec_local _ _ y 1 Rlt_0_1
                  (fun k' _ => path_forall _ _ (fun i => _))
                  (continuous_at_vec_plus (fun z i => F z v * Q (i :: nil) z)
                     (fun z i => chi z * P (i :: nil) z v) y
                     (continuous_at_vec_scale _ _ y cF cQv)
                     (continuous_at_vec_scale _ _ y cchi cPv))).
        change (F (y + k') v * Q (i :: nil) (y + k') + chi (y + k') * P (i :: nil) (y + k') v
                = Q (i :: nil) (y + k') * F (y + k') v + chi (y + k') * P (i :: nil) (y + k') v).
        cring_paths.
      + refine (Trunc_rec _ ((far_open c b) y h)). intros [s [ps hs]].
        refine (continuous_at_vec_local (fun _ _ => 0) _ y s ps _ (continuous_at_vec_const _ y)).
        intros k' hk'. apply path_forall; intro i.
        exact (cut_partials_far hQ _ (hs k' hk') i w v)^.
  Qed.

  (** The support is bounded. *)
  Lemma le_one_plus_sq `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : t ≤ 1 + t * t.
  Proof.
    pose proof (Rle_0_sqr (t - 1)) as h. pose proof (Rle_0_sqr t) as h'.
    assert (e : (t - 1) * (t - 1) = t * t - 2 * t + 1) by cring_paths.
    rewrite e in h. linarith.
  Qed.

  Theorem cut_compact `{lem : ExcludedMiddle} `{ua : Univalence} : HasCompactSupport cut_form.
  Proof.
    apply tr. exists (2 + b + dot c c). intros x nb v.
    apply cut_form_far. destruct (Rle_lt_dec (u x) b) as [h | h]; [|exact h].
    apply Empty_rec, nb. intro j.
    pose proof (coord_sq_le_dot (x - c) j) as h1.
    pose proof (coord_sq_le_dot c j) as h2.
    change (x j - c j) with ((x - c) j) in *.
    pose proof (le_one_plus_sq (x j - c j)) as t1.
    pose proof (le_one_plus_sq (c j - x j)) as t2.
    pose proof (le_one_plus_sq (c j)) as t3.
    pose proof (le_one_plus_sq (- c j)) as t4.
    change ((x - c) j) with (x j - c j) in h1.
    assert (e1 : (c j - x j) * (c j - x j) = (x j - c j) * (x j - c j)) by cring_paths.
    assert (e2 : - c j * - c j = c j * c j) by cring_paths.
    rewrite e1 in t2. rewrite e2 in t4.
    split; cbn beta; linarith.
  Qed.

End Cutoff.
