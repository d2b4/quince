(** The integral of finite combinations of indicators. A representation
    is a list of pairs [(c, A)] of a non-negative real and a subset; its
    value at [x] is the sum of the [c] with [x] in [A], and its integral
    against a measure [mu] the sum of the [c * mu A]. The integral is
    monotone in the value: if the value of one measurable representation
    is pointwise below that of another, so is its integral. The proof is
    by induction on the two lists, splitting the ambient set along the
    first subset of either, with a constant added to both sides that
    collects the coefficients of the subsets already split off.

    Original; Folland, *Real Analysis*, section 2.2 (Proposition 2.13,
    the integral of a simple function well defined and monotone), for
    the statements. The proof splits on one subset at a time instead of
    passing to the atoms of all of them.

    Contents:
    1. Indicators
    2. Representations, their values and integrals
    3. Splitting along a subset
    4. Monotonicity in the value

    Layer: Measure.
    Dependencies: Measure, SigmaAlgebra, ExtendedReal, ExtendedSeries;
    Reals Axioms, Order; Hierarchy Operations, Notations, Orders,
    HPropLattice, CompleteLattice, Subsets; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice
  CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Order.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedSeries Measure.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Indicators *)

Section Indicators.

  Context `{ExcludedMiddle} {X : Type}.

  Definition indicator (A : X -> HProp) (x : X) : ennreal
    := match LEM (A x) _ with inl _ => 1 | inr _ => 0 end.

  Example indicator_at (A : X -> HProp) (x : X)
    : indicator A x = match LEM (A x) _ with inl _ => 1 | inr _ => 0 end := idpath.

  Lemma indicator_in (A : X -> HProp) (x : X) (a : A x) : indicator A x = 1.
  Proof. unfold indicator. destruct (LEM (A x) _) as [_ | n]; [reflexivity | elim (n a)]. Qed.

  Lemma indicator_out (A : X -> HProp) (x : X) (n : ~ A x) : indicator A x = 0.
  Proof. unfold indicator. destruct (LEM (A x) _) as [a | _]; [elim (n a) | reflexivity]. Qed.

End Indicators.

(** * 2. Representations, their values and integrals *)

Definition srep (X : Type) : Type := list (nonneg_real * (X -> HProp)).

Fixpoint srep_measurable {X : Type} `{Measurable X} (l : srep X) : Type
  := match l with
     | nil => Unit
     | (c, A) :: l => is_measurable A * srep_measurable l
     end.

Example srep_measurable_nil {X : Type} `{Measurable X}
  : srep_measurable (nil : srep X) = Unit := idpath.

Fixpoint srep_value `{ExcludedMiddle} {X : Type} (l : srep X) (x : X) : ennreal
  := match l with
     | nil => 0
     | (c, A) :: l => inl c * indicator A x + srep_value l x
     end.

Fixpoint srep_integral_on {X : Type} (mu : (X -> HProp) -> ennreal) (S : X -> HProp)
  (l : srep X) : ennreal
  := match l with
     | nil => 0
     | (c, A) :: l => inl c * mu (A ⊓ S) + srep_integral_on mu S l
     end.

Definition srep_integral {X : Type} (mu : (X -> HProp) -> ennreal) (l : srep X) : ennreal
  := srep_integral_on mu ⊤ l.

Example srep_integral_nil {X : Type} (mu : (X -> HProp) -> ennreal)
  : srep_integral mu (nil : srep X) = 0 := idpath.

Example srep_integral_cons {X : Type} (mu : (X -> HProp) -> ennreal) (c : nonneg_real)
  (A : X -> HProp) (l : srep X)
  : srep_integral mu ((c, A) :: l) = inl c * mu (A ⊓ ⊤) + srep_integral mu l := idpath.

Example srep_value_nil `{ExcludedMiddle} {X : Type} (x : X) : srep_value (nil : srep X) x = 0
  := idpath.

(** Rearrangements in [[0, ∞]]. *)

Lemma ennreal_plus_zero_r (a : ennreal) : a + 0 = a.
Proof. exact (ennreal_plus_comm _ _ @ ennreal_plus_zero_l a). Qed.

Lemma ennreal_mult_zero_r (a : ennreal) : a * 0 = 0.
Proof. exact (ennreal_mult_comm _ _ @ ennreal_mult_zero_l a). Qed.

Lemma ennreal_mult_one_r (a : ennreal) : a * 1 = a.
Proof. exact (ennreal_mult_comm _ _ @ ennreal_mult_one_l a). Qed.

Lemma ennreal_mult_plus_distr_r (a b c : ennreal) : (a + b) * c = a * c + b * c.
Proof.
  rewrite ennreal_mult_comm, ennreal_mult_plus_distr_l, (ennreal_mult_comm c a),
    (ennreal_mult_comm c b).
  reflexivity.
Qed.

Lemma ennreal_plus_swap (a b c d : ennreal) : (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  rewrite <- !ennreal_plus_assoc. apply ap.
  rewrite !ennreal_plus_assoc. apply (ap (fun t => t + d)). exact (ennreal_plus_comm _ _).
Qed.

Lemma ennreal_split_mult (b m1 m2 s1 s2 : ennreal)
  : b * (m1 + m2) + (s1 + s2) = (b * m1 + s1) + (b * m2 + s2).
Proof. rewrite ennreal_mult_plus_distr_l. exact (ennreal_plus_swap _ _ _ _). Qed.

Lemma ennreal_split_mult_plus (a c m1 m2 s1 s2 : ennreal)
  : a * (m1 + m2) + (c * m1 + (s1 + s2)) = ((a + c) * m1 + s1) + (a * m2 + s2).
Proof.
  rewrite ennreal_mult_plus_distr_r, ennreal_mult_plus_distr_l.
  rewrite <- (ennreal_plus_assoc (a * m1) (c * m1) s1).
  rewrite (ennreal_plus_assoc (c * m1) s1 s2), (ennreal_plus_comm (c * m1 + s1) s2).
  rewrite <- (ennreal_plus_assoc (a * m1) (a * m2) _).
  rewrite <- (ennreal_plus_assoc (a * m1) (c * m1 + s1) _).
  apply ap. rewrite ennreal_plus_assoc. exact (ennreal_plus_comm _ _).
Qed.

Section Integral.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  (** * 3. Splitting along a subset *)

  Lemma emeasure_split (T B : X -> HProp) (mT : is_measurable T) (mB : is_measurable B)
    : mu T = mu (T ⊓ B) + mu (T ⊓ complement B).
  Proof.
    refine (_ @ emeasure_join mu _ _ (measurable_meet _ _ mT mB)
                  (measurable_meet _ _ mT (measurable_compl _ mB)) (fun x u v => snd v (snd u))).
    refine (emeasure_ext mu _ _ _ _).
    - intros x t. destruct (LEM (B x) _) as [b | nb]; [exact (tr (inl (t, b))) | exact (tr (inr (t, nb)))].
    - intros x w. strip_truncations. destruct w as [w | w]; exact (fst w).
  Qed.

  Lemma emeasure_meet_comm (A S : X -> HProp) : mu (A ⊓ S) = mu (S ⊓ A).
  Proof. exact (emeasure_ext mu _ _ (fun x w => (snd w, fst w)) (fun x w => (snd w, fst w))). Qed.

  Lemma srep_integral_split (l : srep X) (ml : srep_measurable l) (S B : X -> HProp)
    (mS : is_measurable S) (mB : is_measurable B)
    : srep_integral_on mu S l
      = srep_integral_on mu (S ⊓ B) l + srep_integral_on mu (S ⊓ complement B) l.
  Proof.
    induction l as [| [c A] l IH]; [exact (ennreal_plus_zero_l 0)^ |].
    destruct ml as [mA ml]. cbn [srep_integral_on srep_value app]. rewrite (IH ml).
    rewrite (emeasure_split (A ⊓ S) B (measurable_meet _ _ mA mS) mB).
    assert (e1 : mu ((A ⊓ S) ⊓ B) = mu (A ⊓ (S ⊓ B))).
    { refine (emeasure_ext mu _ _ _ _).
      - intros x w. exact (fst (fst w), (snd (fst w), snd w)).
      - intros x w. exact ((fst w, fst (snd w)), snd (snd w)). }
    assert (e2 : mu ((A ⊓ S) ⊓ complement B) = mu (A ⊓ (S ⊓ complement B))).
    { refine (emeasure_ext mu _ _ _ _).
      - intros x w. exact (fst (fst w), (snd (fst w), snd w)).
      - intros x w. exact ((fst w, fst (snd w)), snd (snd w)). }
    rewrite e1, e2.
    exact (ennreal_split_mult _ _ _ _ _).
  Qed.

  (** * 4. Monotonicity in the value *)

  Lemma emeasure_empty (S : X -> HProp) (e : ~ merely {x : X & S x}) : mu S = 0.
  Proof.
    refine (emeasure_ext mu S ⊥ (fun x s => e (tr (x; s))) (fun x b => Empty_rec b) @ _).
    exact emeasure_bot.
  Qed.

  Lemma srep_le_on_nil (l' : srep X) (ml' : srep_measurable l')
    : forall (S : X -> HProp) (mS : is_measurable S) (a b : ennreal),
      (forall x, S x -> a + 0 ≤ b + srep_value l' x)
      -> a * mu S + 0 ≤ b * mu S + srep_integral_on mu S l'.
  Proof.
    induction l' as [| [d B] l' IH]; intros S mS a b h.
    - cbn [srep_integral_on srep_value app]. rewrite !ennreal_plus_zero_r.
      destruct (LEM (merely {x : X & S x}) _) as [ne | e].
      + strip_truncations. destruct ne as [x s]. pose proof (h x s) as hx.
        cbn [srep_value] in hx. rewrite !ennreal_plus_zero_r in hx.
        exact (ennreal_mult_le_compat_r _ _ _ hx).
      + rewrite (emeasure_empty S e), !ennreal_mult_zero_r. reflexivity.
    - destruct ml' as [mB ml']. cbn [srep_integral_on srep_value app].
      rewrite (emeasure_split S B mS mB), (srep_integral_split l' ml' S B mS mB),
        (emeasure_meet_comm B S).
      rewrite <- (ennreal_plus_zero_l 0), (ennreal_split_mult a _ _ 0 0),
        (ennreal_split_mult_plus b (inl d)).
      apply ennreal_plus_le_compat.
      + refine (IH ml' _ (measurable_meet _ _ mS mB) a (b + inl d) _).
        intros x [s bx]. pose proof (h x s) as hx. cbn [srep_value] in hx.
        rewrite (indicator_in B x bx), ennreal_mult_one_r, ennreal_plus_assoc in hx.
        exact hx.
      + refine (IH ml' _ (measurable_meet _ _ mS (measurable_compl _ mB)) a b _).
        intros x [s nb]. pose proof (h x s) as hx. cbn [srep_value] in hx.
        rewrite (indicator_out B x nb), ennreal_mult_zero_r, ennreal_plus_zero_l in hx.
        exact hx.
  Qed.

  Theorem srep_le_on (l l' : srep X) (ml : srep_measurable l) (ml' : srep_measurable l')
    : forall (S : X -> HProp) (mS : is_measurable S) (a b : ennreal),
      (forall x, S x -> a + srep_value l x ≤ b + srep_value l' x)
      -> a * mu S + srep_integral_on mu S l ≤ b * mu S + srep_integral_on mu S l'.
  Proof.
    induction l as [| [c A] l IH]; [exact (srep_le_on_nil l' ml') |].
    intros S mS a b h. destruct ml as [mA ml]. cbn [srep_integral_on srep_value app].
    rewrite (emeasure_split S A mS mA), (srep_integral_split l ml S A mS mA),
      (srep_integral_split l' ml' S A mS mA), (emeasure_meet_comm A S).
    rewrite (ennreal_split_mult_plus a (inl c)), (ennreal_split_mult b).
    apply ennreal_plus_le_compat.
    - refine (IH ml _ (measurable_meet _ _ mS mA) (a + inl c) b _).
      intros x [s ax]. pose proof (h x s) as hx. cbn [srep_value] in hx.
      rewrite (indicator_in A x ax), ennreal_mult_one_r, ennreal_plus_assoc in hx.
      exact hx.
    - refine (IH ml _ (measurable_meet _ _ mS (measurable_compl _ mA)) a b _).
      intros x [s na]. pose proof (h x s) as hx. cbn [srep_value] in hx.
      rewrite (indicator_out A x na), ennreal_mult_zero_r, ennreal_plus_zero_l in hx.
      exact hx.
  Qed.

  Corollary srep_integral_mono (l l' : srep X) (ml : srep_measurable l)
    (ml' : srep_measurable l') (h : forall x, srep_value l x ≤ srep_value l' x)
    : srep_integral mu l ≤ srep_integral mu l'.
  Proof.
    pose proof (srep_le_on l l' ml ml' ⊤ measurable_top 0 0
                  (fun x _ => transport (fun t => t ≤ 0 + srep_value l' x)
                                (ennreal_plus_zero_l _)^
                                (transport (fun t => srep_value l x ≤ t)
                                   (ennreal_plus_zero_l _)^ (h x)))) as p.
    rewrite ennreal_mult_zero_l, !ennreal_plus_zero_l in p. exact p.
  Qed.

End Integral.
