(** Improper integrals of complex-valued functions of a real variable,
    taken by parts: [f : R -> C] has the improper integral [l] over
    [(a, b]] ([is_improper_left_C]) or over [[a, ∞)]
    ([is_improper_from_C]) when [Re ∘ f] and [Im ∘ f] have the improper
    integrals [Re l] and [Im l]. Both are linear: sums
    ([improper_left_C_plus], [improper_from_C_plus]) and complex multiples
    ([improper_left_C_scal], [improper_from_C_scal]). If [|f t| ≤ g t] and
    [g] has the improper integral [L], then [|l| ≤ L + L]
    ([improper_left_C_Cmod_le], [improper_from_C_Cmod_le]): each part is
    bounded by [L] (ImproperAbsolute) and the modulus by the sum of the
    parts' absolute values. The factor [2] is not sharp; the derivative
    under the integral (Complex/CImproperDerivative) needs only some
    constant.
    Original, no source: lemmas 9 and 10 of the route in
    docs/hints/05-analysis.md, "The Gamma function (b4b)" (route A).
    Each statement takes [ExcludedMiddle] and
    [Univalence] itself, as the Dedekind-cut reals' structure needs
    (owner, 2026-11-18: per theorem); under the axioms of Reals/Axioms,
    excluded middle is unused, and [Univalence] serves only function
    extensionality.
    Contents:
    1. The definitions
    2. Linearity
    3. The modulus bound
    Layer: Analysis.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import Improper ImproperLeft ImproperAbsolute Complex ComplexModulus.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The definitions *)

(** Over [(a, b]], by the real and the imaginary part. *)
Definition is_improper_left_C `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> C) (a b : R) (l : C) : Type
  := is_improper_left (fun t => Re (f t)) a b (Re l)
     * is_improper_left (fun t => Im (f t)) a b (Im l).

Example is_improper_left_C_real `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b l : R)
  : is_improper_left_C (fun t => C_of_R (f t)) a b (C_of_R l)
    = (is_improper_left f a b l * is_improper_left (fun _ => 0) a b 0)%type
  := idpath.

(** Over [[a, ∞)], by the real and the imaginary part. *)
Definition is_improper_from_C `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> C) (a : R) (l : C) : Type
  := is_improper_from (fun t => Re (f t)) a (Re l)
     * is_improper_from (fun t => Im (f t)) a (Im l).

Example is_improper_from_C_real `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a l : R)
  : is_improper_from_C (fun t => C_of_R (f t)) a (C_of_R l)
    = (is_improper_from f a l * is_improper_from (fun _ => 0) a 0)%type
  := idpath.

(** * 2. Linearity *)

(** Pointwise equal integrands have the same improper integrals. *)
Lemma improper_left_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (a b l : R) (e : forall t, f t = g t)
  : is_improper_left f a b l -> is_improper_left g a b l.
Proof. exact (transport (fun k => is_improper_left k a b l) (path_forall _ _ e)). Qed.

Lemma improper_from_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (a l : R) (e : forall t, f t = g t)
  : is_improper_from f a l -> is_improper_from g a l.
Proof. exact (transport (fun k => is_improper_from k a l) (path_forall _ _ e)). Qed.

Lemma improper_left_C_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> C) (a b : R) (l m : C)
  : is_improper_left_C f a b l -> is_improper_left_C g a b m
    -> is_improper_left_C (fun t => f t + g t) a b (l + m).
Proof.
  intros [fr fi] [gr gi].
  exact (improper_left_plus _ _ a b _ _ fr gr, improper_left_plus _ _ a b _ _ fi gi).
Qed.

Lemma improper_from_C_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> C) (a : R) (l m : C)
  : is_improper_from_C f a l -> is_improper_from_C g a m
    -> is_improper_from_C (fun t => f t + g t) a (l + m).
Proof.
  intros [fr fi] [gr gi].
  exact (improper_from_plus _ _ a _ _ fr gr, improper_from_plus _ _ a _ _ fi gi).
Qed.

Lemma improper_left_C_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (f : R -> C) (a b : R) (l : C)
  : is_improper_left_C f a b l -> is_improper_left_C (fun t => c * f t) a b (c * l).
Proof.
  intros [fr fi]. split.
  - pose proof (improper_left_plus _ _ a b _ _ (improper_left_scal (Re c) _ a b _ fr)
                  (improper_left_scal (- Im c) _ a b _ fi)) as p.
    assert (e : Re c * Re l + - Im c * Im l = Re (c * l)) by (cbn; cring_paths).
    rewrite e in p. refine (improper_left_ext _ _ a b _ _ p).
    intros t. cbn. cring_paths.
  - pose proof (improper_left_plus _ _ a b _ _ (improper_left_scal (Re c) _ a b _ fi)
                  (improper_left_scal (Im c) _ a b _ fr)) as p.
    assert (e : Re c * Im l + Im c * Re l = Im (c * l)) by (cbn; cring_paths).
    rewrite e in p. refine (improper_left_ext _ _ a b _ _ p).
    intros t. cbn. cring_paths.
Qed.

Lemma improper_from_C_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (f : R -> C) (a : R) (l : C)
  : is_improper_from_C f a l -> is_improper_from_C (fun t => c * f t) a (c * l).
Proof.
  intros [fr fi]. split.
  - pose proof (improper_from_plus _ _ a _ _ (improper_from_scal (Re c) _ a _ fr)
                  (improper_from_scal (- Im c) _ a _ fi)) as p.
    assert (e : Re c * Re l + - Im c * Im l = Re (c * l)) by (cbn; cring_paths).
    rewrite e in p. refine (improper_from_ext _ _ a _ _ p).
    intros t. cbn. cring_paths.
  - pose proof (improper_from_plus _ _ a _ _ (improper_from_scal (Re c) _ a _ fi)
                  (improper_from_scal (Im c) _ a _ fr)) as p.
    assert (e : Re c * Im l + Im c * Re l = Im (c * l)) by (cbn; cring_paths).
    rewrite e in p. refine (improper_from_ext _ _ a _ _ p).
    intros t. cbn. cring_paths.
Qed.

(** * 3. The modulus bound *)

Lemma improper_left_C_Cmod_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> C) (g : R -> R) (a b L : R) (l : C) (ab : a < b)
  (hfg : forall t, a < t -> t ≤ b -> Cmod (f t) ≤ g t)
  (hg : is_improper_left g a b L) (hl : is_improper_left_C f a b l)
  : Cmod l ≤ L + L.
Proof.
  destruct hl as [hr hi].
  pose proof (improper_left_abs_le _ g a b L _ ab
                (fun t h1 h2 => Rle_trans _ _ _ (Rabs_Re_le (f t)) (hfg t h1 h2)) hg hr).
  pose proof (improper_left_abs_le _ g a b L _ ab
                (fun t h1 h2 => Rle_trans _ _ _ (Rabs_Im_le (f t)) (hfg t h1 h2)) hg hi).
  pose proof (Cmod_le_parts l). linarith.
Qed.

Lemma improper_from_C_Cmod_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> C) (g : R -> R) (a L : R) (l : C)
  (hfg : forall t, a ≤ t -> Cmod (f t) ≤ g t)
  (hg : is_improper_from g a L) (hl : is_improper_from_C f a l)
  : Cmod l ≤ L + L.
Proof.
  destruct hl as [hr hi].
  pose proof (improper_from_abs_le _ g a L _
                (fun t h => Rle_trans _ _ _ (Rabs_Re_le (f t)) (hfg t h)) hg hr).
  pose proof (improper_from_abs_le _ g a L _
                (fun t h => Rle_trans _ _ _ (Rabs_Im_le (f t)) (hfg t h)) hg hi).
  pose proof (Cmod_le_parts l). linarith.
Qed.
