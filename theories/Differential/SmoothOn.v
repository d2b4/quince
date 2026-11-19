(** Smooth maps on an open subset [U] of [Rⁿ]. Differential/CkOn's
    [IsSmoothOn] asks for one family of iterated partials good for
    every order, while Sjamaar's "smooth" is [C^∞], [Cᴷ] for every
    [K]. The two agree: a smooth map is [Cᴷ] for every [K]
    ([issmoothon_isckon]), and conversely the families of the orders,
    each given only under [merely], glue into one. On [U] the value of a
    family at a word [w] is the same for every family of order
    [length w] (Tensor/IteratedPartialsOpen's
    [iterated_partials_on_unique]), so the type of such values with a
    family merely behind them is a proposition and gives the value
    without choice ([SmoothValue], [smooth_value]); off [U], decided by
    [ExcludedMiddle], the glued family is [0] ([smooth_family]).
    Countable choice would glue them otherwise; it is not assumed.

    Smooth maps are then closed under constants, coordinates, sums,
    products and composition (Sjamaar's Theorem B.2 at every [K]),
    from Differential/CkOn's lemmas at every order. Examples: a value
    from a family given outright is that family's value; [SmoothValue]
    and [smooth_family] unfold to their definitions.

    Original, following Sjamaar, *Manifolds and Differential Forms*,
    revised edition (2017), Theorem B.2 (p. 148), whose "smooth" is
    [C^∞], [Cʳ] for every [r ≥ 1] (p. 147); as in
    Differential/CkOnCompose, the maps are total on [Rⁿ], where
    Sjamaar's are defined on [U] only.

    Contents:
    1. Lowering the order of a family
    2. One family from every order
    3. Closure of smooth maps

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Orders.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Analysis Require Import OpenVec PartialIncrement ContinuityVec
  OpenSubsets.
From Quince.Tensor Require Import IteratedPartialsOpen.
From Quince.Differential Require Import CkOn CkOnCompose.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Lowering the order of a family *)

Lemma isiteratedpartialson_le `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (K L : nat)
  (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
  (hL : (L <= K)%nat) (hP : IsIteratedPartialsOn U K f P) : IsIteratedPartialsOn U L f P.
Proof. split; [exact (fst hP)|]. intros w hw. exact (snd hP w (lt_lt_leq_trans hw hL)). Qed.

(** * 2. One family from every order *)

(** The values at [w] and [y] of the families of [f] of order
    [length w]. *)
Definition SmoothValue `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
  (w : list (Fin n)) (y : fvec (R := R) n) : Type
  := {v : R & merely {P : list (Fin n) -> fvec (R := R) n -> R
                      & prod (IsIteratedPartialsOn U (length w) f P) (P w y = v)}}.

Example smoothvalue_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
  (w : list (Fin n)) (y : fvec (R := R) n)
  : SmoothValue U f w y
    = {v : R & merely {P : list (Fin n) -> fvec (R := R) n -> R
                       & prod (IsIteratedPartialsOn U (length w) f P) (P w y = v)}}
  := idpath.

(** On [U] there is at most one such value. *)
Lemma ishprop_smoothvalue `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (f : fvec (R := R) n -> R) (w : list (Fin n)) (y : fvec n) (u : U y)
  : IsHProp (SmoothValue U f w y).
Proof.
  apply hprop_allpath. intros [v p] [v' p']. apply path_sigma_hprop; cbn.
  strip_truncations. destruct p as [P [hP e]], p' as [P' [hP' e']].
  rewrite <- e, <- e'.
  exact (iterated_partials_on_unique U oU (length w) f f P P' (fun _ _ => idpath) hP hP' w
           (leq_refl _) y u).
Qed.

(** And at least one, when [f] is [Cᴷ] for every [K]. *)
Definition smooth_value `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (f : fvec (R := R) n -> R) (hall : forall K, IsCkOn U K f) (w : list (Fin n))
  (y : fvec (R := R) n) (u : U y) : SmoothValue U f w y
  := @Trunc_rec _ _ _ (ishprop_smoothvalue U oU f w y u)
       (fun hP => (hP.1 w y; tr (hP.1; (fst hP.2, idpath)))) (hall (length w)).

(** A family given outright gives its own value. *)
Example smooth_value_tr `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
  (hP : forall K, prod (IsIteratedPartialsOn U K f P) (PartialsContinuousOn U K P))
  (w : list (Fin n)) (y : fvec (R := R) n) (u : U y)
  : (smooth_value U oU f (fun K => tr (P; hP K)) w y u).1 = P w y
  := idpath.

Section SmoothOn.

  (** The glued family: [smooth_value] on [U], [0] off it. *)
  Definition smooth_family `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f : fvec (R := R) n -> R) (hall : forall K, IsCkOn U K f)
    : list (Fin n) -> fvec (R := R) n -> R
    := fun w y => match LEM (U y) _ with
                  | inl u => (smooth_value U oU f hall w y u).1
                  | inr _ => 0
                  end.

  Example smooth_family_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f : fvec (R := R) n -> R) (hall : forall K, IsCkOn U K f) (w : list (Fin n))
    (y : fvec (R := R) n)
    : smooth_family U oU f hall w y
      = match LEM (U y) _ with
        | inl u => (smooth_value U oU f hall w y u).1
        | inr _ => 0
        end
    := idpath.

  (** On [U] the glued family agrees with every family up to its order. *)
  Lemma smooth_family_agree `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f : fvec (R := R) n -> R) (hall : forall K, IsCkOn U K f) (K : nat)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartialsOn U K f P)
    (w : list (Fin n)) (hw : (length w <= K)%nat) (y : fvec n) (u : U y)
    : smooth_family U oU f hall w y = P w y.
  Proof.
    unfold smooth_family. destruct (LEM (U y) _) as [u' | nu]; [| destruct (nu u)].
    destruct (smooth_value U oU f hall w y u') as [v p]; cbn.
    strip_truncations. destruct p as [P' [hP' e]]. rewrite <- e.
    exact (iterated_partials_on_unique U oU (length w) f f P' P (fun _ _ => idpath) hP'
             (isiteratedpartialson_le U K (length w) f P hw hP) w (leq_refl _) y u').
  Qed.

  (** A map that is [Cᴷ] on [U] for every [K] is smooth there: the
      glued family serves for every order, since near each point of
      [U] it agrees with a family of that order. *)
  Theorem smooth_family_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f : fvec (R := R) n -> R) (hall : forall K, IsCkOn U K f) (K : nat)
    : prod (IsIteratedPartialsOn U K f (smooth_family U oU f hall))
           (PartialsContinuousOn U K (smooth_family U oU f hall)).
  Proof.
    set (G := smooth_family U oU f hall).
    split; [split|].
    - intros y u. pose proof (hall 0%nat) as h0. strip_truncations.
      destruct h0 as [P [hP _]].
      exact (smooth_family_agree U oU f hall 0 P hP nil (leq_refl _) y u @ fst hP y u).
    - intros w hw y u i. pose proof (hall K) as hK. strip_truncations.
      destruct hK as [P [hP _]].
      pose proof (oU y u) as hr. strip_truncations. destruct hr as [r [pr hr]].
      refine (transport (rpartial (G w) y i)
                (smooth_family_agree U oU f hall K P hP (i :: w) hw y u)^ _).
      refine (rpartial_local (P w) (G w) y i _ r pr _ (snd hP w hw y u i)).
      intros k hk.
      exact (smooth_family_agree U oU f hall K P hP w (leq_succ_l hw) (y + k) (hr k hk))^.
    - intros w hw y u. pose proof (hall K) as hK. strip_truncations.
      destruct hK as [P [hP hc]].
      pose proof (oU y u) as hr. strip_truncations. destruct hr as [r [pr hr]].
      refine (continuous_at_vec_local _ _ y r pr _ (hc w hw y u)).
      intros k hk. apply path_forall; intro i.
      exact (smooth_family_agree U oU f hall K P hP (i :: w) hw (y + k) (hr k hk))^.
  Qed.

  Theorem issmoothon_of_isckon `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f : fvec (R := R) n -> R) (hall : forall K, IsCkOn U K f) : IsSmoothOn U f.
  Proof. exact (tr (smooth_family U oU f hall; smooth_family_spec U oU f hall)). Qed.

  Theorem issmoothon_iff_isckon `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f : fvec (R := R) n -> R) : IsSmoothOn U f <-> forall K, IsCkOn U K f.
  Proof. split; [exact (issmoothon_isckon U f) | exact (issmoothon_of_isckon U oU f)]. Qed.

  (** * 3. Closure of smooth maps *)

  Lemma issmoothon_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (c : R)
    : IsSmoothOn U (fun _ : fvec (R := R) n => c).
  Proof. exact (issmoothon_of_isckon U oU _ (fun K => isckon_const U oU K c)). Qed.

  Lemma issmoothon_coord `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (i : Fin n) : IsSmoothOn U (fun y => y i).
  Proof. exact (issmoothon_of_isckon U oU _ (fun K => isckon_coord U oU K i)). Qed.

  Lemma issmoothon_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f g : fvec (R := R) n -> R) (hf : IsSmoothOn U f) (hg : IsSmoothOn U g)
    : IsSmoothOn U (fun y => f y + g y).
  Proof.
    exact (issmoothon_of_isckon U oU _ (fun K => isckon_plus U oU K f g
             (issmoothon_isckon U f hf K) (issmoothon_isckon U g hg K))).
  Qed.

  Lemma issmoothon_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f g : fvec (R := R) n -> R) (hf : IsSmoothOn U f) (hg : IsSmoothOn U g)
    : IsSmoothOn U (fun y => f y * g y).
  Proof.
    exact (issmoothon_of_isckon U oU _ (fun K => isckon_mult U oU K f g
             (issmoothon_isckon U f hf K) (issmoothon_isckon U g hg K))).
  Qed.

  (** Sjamaar's Theorem B.2 for [C^∞]: [g ∘ f] is smooth on [U] for [f]
      smooth on [U] mapping it into [V] and [g] smooth on [V]. *)
  Theorem issmoothon_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
    (f : fvec (R := R) n -> fvec (R := R) m) (g : fvec (R := R) m -> R)
    (hfU : MapsInto U V f) (hf : IsSmoothMapOn U f) (hg : IsSmoothOn V g)
    : IsSmoothOn U (fun z => g (f z)).
  Proof.
    exact (issmoothon_of_isckon U oU _ (fun K => isckon_compose U oU V oV K f g hfU
             (fun i => issmoothon_isckon U _ (hf i) K) (issmoothon_isckon V g hg K))).
  Qed.

  Theorem issmoothmapon_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m k : nat} (U : fvec (R := R) n -> HProp)
    (oU : IsOpenVec U) (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
    (f : fvec (R := R) n -> fvec (R := R) m) (g : fvec (R := R) m -> fvec (R := R) k)
    (hfU : MapsInto U V f) (hf : IsSmoothMapOn U f) (hg : IsSmoothMapOn V g)
    : IsSmoothMapOn U (fun z => g (f z)).
  Proof. intro i. exact (issmoothon_compose U oU V oV f (fun w => g w i) hfU hf (hg i)). Qed.

End SmoothOn.
