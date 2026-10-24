(** Normal spaces. A space is normal ([IsNormal]) when two opens that
    cover it have disjoint opens around their complements: the closed
    complements, which are disjoint, are separated. The class is stated
    through opens, so it needs no [Funext], and it omits Badzioch's
    [T₁], which Urysohn's lemma does not use.

    An open [W] separates [P] from [Q] ([separates]) when it is
    disjoint from [P] and contains every point outside [Q]; then the
    closure of [P] lies in [Q], which is how Badzioch's [V̄ ⊆ U] is
    stated here without closures. In a normal space a separation of
    [P] from an open [Q] passes through an open [M] in between
    ([normal_interpolate], Badzioch's Lemma 10.3 applied to the closed
    complement of [W]), and disjoint closed sets give the first
    separation ([normal_start]). Metric spaces are normal
    ([isnormal_metric]), by the metric Urysohn function.

    Original, following Badzioch, MTH 427/527 Introduction to Topology I
    (lecture notes, University at Buffalo, dated 2018-08-07): 9.12 and
    9.14 (p. 62) and Lemma 10.3 (p. 67), whose proof the notes leave as
    an exercise.

    Contents:
    1. Normal spaces and separating opens
    2. Interpolation
    3. Metric spaces are normal

    Layer: Topology.
    Dependencies: Space, Compact, Metric, RealMetric, RealContinuous,
    MetricUrysohn; Numbers Linarith; Reals Axioms, Derived, Order, Dist;
    Hierarchy Operations, Notations, Subsets; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets.
From Quince.Reals Require Import Axioms Derived Order Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Compact Metric RealMetric RealContinuous
  MetricUrysohn.

Local Open Scope hierarchy_scope.

(** * 1. Normal spaces and separating opens *)

Class IsNormal (X : Type) `{Open X} :=
  normal_separate : forall P Q : X -> HProp, is_open P -> is_open Q
    -> (forall x, merely (P x + Q x))
    -> merely {U : X -> HProp & {V : X -> HProp & is_open U * is_open V
         * (forall x, ~ P x -> U x) * (forall x, ~ Q x -> V x)
         * (forall x, U x -> V x -> Empty)}}%type.

(** [W] separates [P] from [Q]: it is open, disjoint from [P], and contains every point
    outside [Q]. *)
Definition separates {X : Type} `{Open X} (W P Q : X -> HProp) : Type
  := is_open W * (forall x, P x -> W x -> Empty) * (forall x, ~ Q x -> W x).

Global Instance ishprop_separates `{Funext} {X : Type} `{IsTopology X} (W P Q : X -> HProp)
  : IsHProp (separates W P Q).
Proof. unfold separates. exact _. Qed.

Section Separates.

  Context {X : Type} `{IsTopology X}.

  (** What is separated from [Q] lies in [Q]. *)
  Lemma separates_subset `{ExcludedMiddle} (W P Q : X -> HProp) (s : separates W P Q)
    : subset P Q.
  Proof.
    intros x p. destruct (LEM (Q x) _) as [q | nq]; [exact q |].
    elim (snd (fst s) x p (snd s x nq)).
  Qed.

  (** The empty open separates anything from the whole space. *)
  Lemma separates_top `{Univalence} (P Q : X -> HProp) (hQ : forall x, Q x)
    : separates ⊥ P Q.
  Proof.
    refine ((open_bot, fun _ _ e => e), fun x n => n (hQ x)).
  Qed.

  (** A separation from a smaller set is one from a larger. *)
  Lemma separates_mono (W P Q Q' : X -> HProp) (s : separates W P Q) (q : subset Q Q')
    : separates W P Q'.
  Proof.
    exact (fst s, fun x n => snd s x (fun y => n (q x y))).
  Qed.

  (** * 2. Interpolation *)

  Context `{ExcludedMiddle} `{!IsNormal X}.

  (** Badzioch's Lemma 10.3, applied to the closed complement of [W], which lies between
      [P] and [Q]: an open [M] around it whose closure lies in [Q]. *)
  Lemma normal_interpolate (W P Q : X -> HProp) (oQ : is_open Q) (s : separates W P Q)
    : merely {M : X -> HProp & {W' : X -> HProp & is_open M * separates W P M
                                                  * separates W' M Q}}%type.
  Proof.
    destruct s as [[oW dW] cW].
    assert (cov : forall x, merely (W x + Q x)).
    { intros x. destruct (LEM (Q x) _) as [q | nq]; [exact (tr (inr q)) | exact (tr (inl (cW x nq)))]. }
    pose proof (normal_separate W Q oW oQ cov) as h. strip_truncations.
    destruct h as [U [V [[[[oU oV] hU] hV] dUV]]].
    refine (tr (U; (V; ((oU, ((oW, dW), fun x nu => _)), ((oV, dUV), hV))))).
    destruct (LEM (W x) _) as [w | nw]; [exact w | elim (nu (hU x nw))].
  Qed.

  (** Disjoint closed [A] and [B]: an open [U] around [A] separated from the complement of
      [B]. *)
  Lemma normal_start `{Funext} (A B : X -> HProp) (cA : closed A) (cB : closed B)
    (disj : forall x, A x -> B x -> Empty)
    : merely {U : X -> HProp & {V : X -> HProp & is_open U * subset A U
                                                 * separates V U (complement B)}}%type.
  Proof.
    assert (cov : forall x, merely (complement A x + complement B x)).
    { intros x. destruct (LEM (A x) _) as [a | na].
      - exact (tr (inr (disj x a))).
      - exact (tr (inl na)). }
    pose proof (normal_separate (complement A) (complement B) cA cB cov) as h. strip_truncations.
    destruct h as [U [V [[[[oU oV] hU] hV] dUV]]].
    refine (tr (U; (V; ((oU, fun x a => hU x (fun n => n a)), ((oV, dUV), fun x n => _))))).
    apply hV. intros nb. apply n. exact nb.
  Qed.

End Separates.

(** * 3. Metric spaces are normal *)

(** Badzioch's 9.14: the metric Urysohn function of the two complements is below [1/2] on
    one and above it on the other. *)
Global Instance isnormal_metric `{Funext} `{ExcludedMiddle} {X : Type} (d : X -> X -> R)
  `{!IsMetric d}
  : @IsNormal X (open_metric d).
Proof.
  pose (oX := open_metric d). intros P Q oP oQ cov.
  assert (disj : forall x, complement P x -> complement Q x -> Empty).
  { intros x np nq. pose proof (cov x) as c. strip_truncations.
    destruct c as [p | q]; [exact (np p) | exact (nq q)]. }
  assert (cl : forall S : X -> HProp, is_open S -> closed (complement S)).
  { intros S oS. apply (snd (open_metric_iff d _)). intros x nn.
    assert (s : S x) by (destruct (LEM (S x) _) as [s | ns]; [exact s | elim (nn ns)]).
    pose proof (fst (open_metric_iff d S) oS x s) as h. strip_truncations.
    destruct h as [e [pe be]]. exact (tr (e; (pe, fun y b ny => ny (be y b)))). }
  destruct (urysohn_metric d (complement P) (complement Q) (cl P oP) (cl Q oQ) disj)
    as [f [[[cf _] f0] f1]].
  pose proof (continuous_real_scal d 2 f cf) as c2.
  pose proof (continuous_real_const d 1) as c1.
  refine (tr (fun x => Build_HProp (2 * f x < 1); (fun x => Build_HProp (1 < 2 * f x);
    ((((open_lt d _ _ c2 c1, open_lt d _ _ c1 c2), fun x np => _), fun x nq => _),
     fun x u v => _)))); cbn in *.
  - rewrite (snd (f0 x) np). linarith.
  - rewrite (snd (f1 x) nq). linarith.
  - linarith.
Qed.

(** The real line is normal. *)
Example isnormal_R `{Funext} `{ExcludedMiddle} : @IsNormal R open_R := isnormal_metric Rdist.
