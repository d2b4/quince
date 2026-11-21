(** The ring in its field of fractions, and fields of fractions lifted
    along injective ring maps. The map [a ↦ a / 1] is an injective ring
    map; a fraction is zero exactly when its numerator is; a fraction is
    its numerator divided by its denominator, and its inverse is its
    denominator divided by its numerator. A ring map out of a decidable
    field into a nontrivial ring is injective, so an injective ring map
    [f] of integral domains, which sends nonzero elements to nonzero
    ones, lifts through the localisation's universal property to an
    injective ring map of the fields of fractions, sending [a / s] to
    [f a / f s].

    Re-proved from Coq-HoTT Classes.implementations.field_of_fractions
    ([nonzero_num], [mult_num_den], [recip_den_num], [inject_sr_morphism],
    [inject_injective], and the modules [Frac.lift], [lift_respects],
    [FracField.Lift]: [lift], [lift_sr_morphism], [lift_injective]; the
    module names no author) onto the Quince tower over
    [Algebra/FracField]. Differences: the injection is
    [Algebra/LocalizationRing]'s [loc_in], whose ring map instance is
    [isringhom_loc_in]; upstream defines the lift on fractions and checks
    that it respects their identification, while here it is [loc_rec]
    of [Algebra/LocalizationRec], and [fracfield_lift_class] shows it
    takes upstream's values; upstream proves the lift injective by
    cross-multiplication, here [isinjective_ringhom_decfield] does it.

    Contents:
    1. Numerators and denominators
    2. Ring maps out of a decidable field are injective
    3. The lift along an injective ring map
    4. Examples

    Layer: Algebra.

    Provenance: Coq-HoTT; module
    HoTT.Classes.implementations.field_of_fractions (`nonzero_num`,
    `mult_num_den`, `recip_den_num`, `inject_injective`, `Frac.lift`,
    `FracField.Lift`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 97
    upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field
  CRingTactic.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import RingHom Localization LocalizationRing
  LocalizationRec FracField.

Local Open Scope hierarchy_scope.

(** * 1. Numerators and denominators *)

Section NumDen.

  Context {R : Type} `{IsIntegralDomain R} `{DecidablePaths R}.

  Local Notation S := (fun x : R => x <> 0).

  (** The ring embeds in its field of fractions. *)
  Global Instance isinjective_loc_in_nonzero : IsInjective (loc_in S).
  Proof.
    intros a b p. pose proof (cross_of_paths p) as c. cbn in c.
    refine (_ @ c @ _); cring_paths.
  Qed.

  (** A fraction is nonzero exactly when its numerator is. *)
  Theorem fracfield_nonzero_num (f : Fraction S) : loc_class S f <> 0 <-> frac_num f <> 0.
  Proof.
    split.
    - intros nz zf. apply nz. refine (loc_path S _ _ _). cbn.
      refine (ap (fun w => w * 1) zf @ _); cring_paths.
    - intros nf p. apply nf. pose proof (cross_of_paths p) as c. cbn in c.
      refine (_ @ c @ _); cring_paths.
  Qed.

  Theorem fracfield_mult_num_den (f : Fraction S)
    : loc_class S f = loc_in S (frac_num f) / loc_in S (frac_den f).
  Proof.
    refine (_ @ ap (fun w => loc_in S (frac_num f) * w)
                  (fracfield_inv_class (frac_in S (frac_den f)) (frac_den_in f))^).
    refine (loc_path S _ _ _). cbn. cring_paths.
  Qed.

  Theorem fracfield_recip_den_num (f : Fraction S)
    : / loc_class S f = loc_in S (frac_den f) / loc_in S (frac_num f).
  Proof.
    destruct (dec (frac_num f = 0)) as [zf | nf].
    - assert (z : loc_class S f = 0).
      { refine (loc_path S _ _ _). cbn. refine (ap (fun w => w * 1) zf @ _); cring_paths. }
      refine (ap inv z @ fracfield_inv_zero @ _).
      refine (_ @ ap (fun w => loc_in S (frac_den f) * / w) (ap (loc_in S) zf)^).
      refine (_ @ ap (fun w => loc_in S (frac_den f) * w) fracfield_inv_zero^).
      exact (ring_mult_0_r _)^.
    - refine (fracfield_inv_class f nf @ _).
      refine (_ @ ap (fun w => loc_in S (frac_den f) * w)
                    (fracfield_inv_class (frac_in S (frac_num f)) nf)^).
      refine (loc_path S _ _ _). cbn. cring_paths.
  Qed.

End NumDen.

(** * 2. Ring maps out of a decidable field are injective *)

(** If [h x = h y] with [x <> y], then [h] sends [(x - y) / (x - y) = 1]
    to [0], so the target is trivial. *)
Theorem isinjective_ringhom_decfield {A B : Type} `{IsDecField A} `{DecidablePaths A}
  `{IsRing B} (h : A -> B) `{!IsRingHom h} (nB : (1 : B) <> 0) : IsInjective h.
Proof.
  intros x y p. destruct (dec (x = y)) as [e | ne]; [exact e |].
  assert (nd : x - y <> 0).
  { intro d. apply ne. refine (_ @ ap (fun w => w + y) d @ _); cring_paths. }
  elim nB.
  refine ((ringhom_one h)^ @ ap h (decfield_mult_inv (x - y) nd)^ @ _).
  refine (ringhom_mult h _ _ @ _).
  refine (ap (fun w => w * h (/ (x - y))) (ringhom_plus h _ _ @ ap011 plus p (ringhom_neg h y)) @ _).
  refine (ap (fun w => w * h (/ (x - y))) (group_inv_r (op := plus) (h y)) @ _).
  exact (ring_mult_0_l _).
Qed.

(** * 3. The lift along an injective ring map *)

Section Lift.

  Context {R1 : Type} `{IsIntegralDomain R1} `{DecidablePaths R1}
    {R2 : Type} `{IsIntegralDomain R2} `{DecidablePaths R2}
    (f : R1 -> R2) `{!IsRingHom f} `{!IsInjective f}.

  Local Notation S1 := (fun x : R1 => x <> 0).
  Local Notation S2 := (fun x : R2 => x <> 0).

  Lemma ringhom_injective_ne_zero (s : R1) (ns : s <> 0) : f s <> 0.
  Proof. intro p. apply ns. apply (injective f). exact (p @ (ringhom_zero f)^). Qed.

  Lemma fracfield_lift_ne_zero (s : R1) (ns : s <> 0) : loc_in S2 (f s) <> 0.
  Proof.
    intro p. apply (ringhom_injective_ne_zero s ns).
    exact (injective (loc_in S2) _ _ p).
  Qed.

  Definition fracfield_lift : FracField R1 -> FracField R2
    := loc_rec S1 (loc_in S2 o f) (fun s _ => / loc_in S2 (f s))
         (fun s ns => decfield_mult_inv _ (fracfield_lift_ne_zero s ns)).

  Global Instance isringhom_fracfield_lift : IsRingHom fracfield_lift
    := isringhom_loc_rec S1 _ _ _.

  Theorem fracfield_lift_in (a : R1) : fracfield_lift (loc_in S1 a) = loc_in S2 (f a).
  Proof. exact (loc_rec_in S1 _ _ _ a). Qed.

  (** Upstream's lift: [a / s ↦ f a / f s]. *)
  Theorem fracfield_lift_class (g : Fraction S1)
    : fracfield_lift (loc_class S1 g)
      = loc_class S2 (Build_Fraction S2 (f (frac_num g)) (f (frac_den g))
                        (ringhom_injective_ne_zero _ (frac_den_in g))).
  Proof. exact (fracfield_mult_num_den (Build_Fraction S2 _ _ _))^. Qed.

  Global Instance isinjective_fracfield_lift : IsInjective fracfield_lift
    := isinjective_ringhom_decfield fracfield_lift fracfield_one_ne_zero.

End Lift.

(** * 4. Examples *)

Local Notation Z := (fun x : Int => x <> 0).

Local Instance isinjective_idmap_int : IsInjective (idmap : Int -> Int) := fun _ _ p => p.

Example fracfield_lift_three
  : fracfield_eqb (fracfield_lift idmap (loc_in Z 3)) (loc_in Z 3) = true := idpath.

Example fracfield_inv_half
  : fracfield_eqb (/ loc_class Z (Build_Fraction Z 1 2 (int_pos_ne_zero 2 tt))) (loc_in Z 2) = true
  := idpath.
