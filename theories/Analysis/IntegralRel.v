(** The Riemann integral as a relation. [is_integral f a b I] says
    that [I] lies between every lower and every upper Darboux sum of
    [f]; for an integrable [f] it holds of [RiemannInt] alone. Used as a
    relation it needs no integrability proof in a statement: it depends
    only on the values on [[a, b]] ([is_integral_ext_on]), it is
    additive and homogeneous ([is_integral_plus], [is_integral_scal],
    [is_integral_sum_fin]), and a family of integrals existing where
    [P] holds is one function ([integral_choice], by excluded middle).

    Original, over Analysis/Integral and IntegralLinear.

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import Integral IntegralLinear ImproperShift.

Local Open Scope hierarchy_scope.

Section IntegralRel.

  Lemma is_integral_ext `{Funext} (f g : R -> R) (a b I : R) (e : forall t, f t = g t)
    : is_integral f a b I -> is_integral g a b I.
  Proof. exact (transport (fun h => is_integral h a b I) (path_forall _ _ e)). Qed.

  (** Only the values on [[a, b]] matter, for integrable functions. *)
  Lemma is_integral_ext_on `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : R -> R) (a b I : R) (pf : Riemann_integrable f a b)
    (pg : Riemann_integrable g a b) (e : forall t, a ≤ t -> t ≤ b -> f t = g t)
    : is_integral f a b I -> is_integral g a b I.
  Proof.
    intro hf. refine (transport (is_integral g a b) _ (RiemannInt_is_integral g a b pg)).
    exact ((RiemannInt_ext_on f g a b pf pg e)^ @ RiemannInt_unique f a b I pf hf).
  Qed.

  Lemma is_integral_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : R -> R) (a b I J : R) (pf : Riemann_integrable f a b)
    (pg : Riemann_integrable g a b) (hf : is_integral f a b I) (hg : is_integral g a b J)
    : is_integral (fun t => f t + g t) a b (I + J).
  Proof.
    pose proof (Riemann_integrable_plus f g a b pf pg) as p.
    refine (transport (is_integral _ a b) _ (RiemannInt_is_integral _ a b p)).
    rewrite (RiemannInt_plus f g a b pf pg p), (RiemannInt_unique f a b I pf hf),
      (RiemannInt_unique g a b J pg hg).
    reflexivity.
  Qed.

  Lemma is_integral_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : R) (f : R -> R) (a b I : R) (pf : Riemann_integrable f a b)
    (hf : is_integral f a b I) : is_integral (fun t => k * f t) a b (k * I).
  Proof.
    pose proof (Riemann_integrable_scal k f a b pf) as p.
    refine (transport (is_integral _ a b) _ (RiemannInt_is_integral _ a b p)).
    rewrite (RiemannInt_scal k f a b pf p), (RiemannInt_unique f a b I pf hf).
    reflexivity.
  Qed.

  (** A finite sum of integrable functions is integrable, with the sum
      of their integrals. *)
  Lemma is_integral_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (f : Fin n -> R -> R) (a b : R) (I : Fin n -> R)
    (ab : a ≤ b) (pf : forall l, Riemann_integrable (f l) a b)
    (hf : forall l, is_integral (f l) a b (I l))
    : prod (Riemann_integrable (fun t => sum_fin n (fun l => f l t)) a b)
        (is_integral (fun t => sum_fin n (fun l => f l t)) a b (sum_fin n I)).
  Proof.
    induction n as [| n IH].
    - pose proof (Riemann_integrable_const 0 a b ab) as p. refine (p, _).
      refine (transport (is_integral _ a b) _ (RiemannInt_is_integral _ a b p)).
      refine (RiemannInt_const 0 a b p @ _). change (0 * (b - a) = 0). cring_paths.
    - destruct (IH (fun l => f (inl l)) (fun l => I (inl l)) (fun l => pf (inl l))
                  (fun l => hf (inl l))) as [p q].
      exact (Riemann_integrable_plus _ _ a b p (pf (inr tt)),
             is_integral_plus _ _ a b _ _ p (pf (inr tt)) q (hf (inr tt))).
  Qed.

  (** A family of integrals, each existing where [P] holds, is one
      function: excluded middle decides [P] at each point. *)
  Lemma integral_choice `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (P : X -> HProp) (f : X -> R -> R)
    (a b : R) (pf : forall y, P y -> Riemann_integrable (f y) a b)
    : {I : X -> R & forall y, P y -> is_integral (f y) a b (I y)}.
  Proof.
    exists (fun y => match LEM (P y) _ with
                     | inl p => RiemannInt (f y) a b (pf y p)
                     | inr _ => 0 end).
    intros y p. destruct (LEM (P y) _) as [p' | np].
    - exact (RiemannInt_is_integral _ a b _).
    - destruct (np p).
  Qed.

End IntegralRel.

(** The integral of [0] over [[0, 1]]. *)
Example is_integral_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : is_integral (fun _ => 0) 0 1 0.
Proof.
  assert (h01 : (0 : R) ≤ 1) by linarith.
  pose proof (Riemann_integrable_const 0 0 1 h01) as p.
  refine (transport (is_integral _ 0 1) _ (RiemannInt_is_integral _ 0 1 p)).
  refine (RiemannInt_const 0 0 1 p @ _). change (0 * (1 - 0) = 0 :> R). cring_paths.
Qed.
