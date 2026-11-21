(** A constructive ordered field, and a constructive reals, stay so when
    their structure is replaced by an equivalent one on the same carrier:
    the same sum, product, zero, one, negation, meet and join, along
    paths; apartness, order and strict order replaced by logically
    equivalent relations that are propositions; and a reciprocal that
    agrees with the old one on every element apart from zero, whatever
    the proofs of apartness. The embedding of the rationals then agrees,
    and so does closeness, so Cauchy approximations and their limits
    carry over.

    The two structures may live in different universes: that is the
    use. The cuts of Numbers/CutsConstructiveReals are a constructive
    reals with the order in the universe of the cuts' predicates; at
    Reals/Dedekind's [R], whose predicates are in [Set], the order [<]
    of [R] lives above [Set], and the cuts' proof does not instantiate
    there. Reals/ConstructiveStructure applies the transfer.

    Original over Hierarchy/ConstructiveOrderedField and
    Numbers/ConstructiveReals; nothing is ported.

    Contents:
    1. Apartness and order
    2. The rationals and closeness
    3. The ordered field and the constructive reals

    Layer: Numbers.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders Ring Apartness
  ApartRing PseudoOrder PseudoOrderedRing LatticeOfOrder Field
  ConstructiveOrderedField.
From Quince.Numbers Require Import Rationals OfQConstructive Premetric
  ConstructiveReals.

(** * 1. Apartness and order *)

Section Relations.

  Context {F : Type}.

  (** The sum of two relations' witnesses, read through two
      implications. *)
  Local Definition sum_map {A A' B B' : Type} (f : A -> A') (g : B -> B')
    : A + B -> A' + B'
    := fun s => match s with inl a => inl (f a) | inr b => inr (g b) end.

  Lemma isapart_transfer (apt apt' : Apart F)
    (e : forall x y, apt x y <-> apt' x y) (m : is_mere_relation F apt')
    : @IsApart F apt -> @IsApart F apt'.
  Proof.
    intros [_ irr sym cot]. snapply Build_IsApart.
    - exact m.
    - intros x a. exact (irr x (snd (e x x) a)).
    - intros x y a. exact (fst (e y x) (sym x y (snd (e x y) a))).
    - intros x y a z.
      exact (Trunc_functor _ (sum_map (fst (e x z)) (fst (e z y)))
               (cot x y (snd (e x y) a) z)).
  Qed.

  Lemma istightapart_transfer (apt apt' : Apart F)
    (e : forall x y, apt x y <-> apt' x y) (m : is_mere_relation F apt')
    : @IsTightApart F apt -> @IsTightApart F apt'.
  Proof.
    intros [A t]. snapply Build_IsTightApart.
    - exact (isapart_transfer apt apt' e m A).
    - intros x y n. exact (t x y (fun a => n (fst (e x y) a))).
  Qed.

  Lemma ispseudoorder_transfer (apt apt' : Apart F) (lt lt' : Lt F)
    (ea : forall x y, apt x y <-> apt' x y) (ma : is_mere_relation F apt')
    (el : forall x y, lt x y <-> lt' x y) (ml : is_mere_relation F lt')
    : @IsPseudoOrder F apt lt -> @IsPseudoOrder F apt' lt'.
  Proof.
    intros [T _ asym cot iff]. snapply Build_IsPseudoOrder.
    - exact (istightapart_transfer apt apt' ea ma T).
    - exact ml.
    - intros x y [a b]. exact (asym x y (snd (el x y) a, snd (el y x) b)).
    - intros x y a z.
      exact (Trunc_functor _ (sum_map (fst (el x z)) (fst (el z y)))
               (cot x y (snd (el x y) a) z)).
    - intros x y. split.
      + intros a.
        exact (sum_map (fst (el x y)) (fst (el y x)) (fst (iff x y) (snd (ea x y) a))).
      + intros s.
        exact (fst (ea x y) (snd (iff x y) (sum_map (snd (el x y)) (snd (el y x)) s))).
  Qed.

  Lemma isfullpseudoorder_transfer (apt apt' : Apart F) (le le' : Le F) (lt lt' : Lt F)
    (ea : forall x y, apt x y <-> apt' x y) (ma : is_mere_relation F apt')
    (ee : forall x y, le x y <-> le' x y) (me : is_mere_relation F le')
    (el : forall x y, lt x y <-> lt' x y) (ml : is_mere_relation F lt')
    : @IsFullPseudoOrder F apt le lt -> @IsFullPseudoOrder F apt' le' lt'.
  Proof.
    intros [P _ iff]. snapply Build_IsFullPseudoOrder.
    - exact (ispseudoorder_transfer apt apt' lt lt' ea ma el ml P).
    - exact me.
    - intros x y. split.
      + intros a b. exact (fst (iff x y) (snd (ee x y) a) (snd (el y x) b)).
      + intros n. exact (fst (ee x y) (snd (iff x y) (fun b => n (fst (el y x) b)))).
  Qed.

  Lemma islatticeorder_transfer (le le' : Le F) (mt mt' : Meet F) (jn jn' : Join F)
    (ee : forall x y, le x y <-> le' x y) (me : is_mere_relation F le')
    (emt : forall x y, mt x y = mt' x y) (ejn : forall x y, jn x y = jn' x y)
    : @IsLatticeOrder F le mt jn -> @IsLatticeOrder F le' mt' jn'.
  Proof.
    intros [[[_ refl trans] anti] mlb_l mlb_r mglb jub_l jub_r jlub].
    snapply Build_IsLatticeOrder.
    - snapply Build_IsPartialOrder; [snapply Build_IsPreOrder | ].
      + exact me.
      + intros x. exact (fst (ee x x) (refl x)).
      + intros x y z a b.
        exact (fst (ee x z) (trans x y z (snd (ee x y) a) (snd (ee y z) b))).
      + intros x y a b. exact (anti x y (snd (ee x y) a) (snd (ee y x) b)).
    - intros x y.
      exact (transport (fun w => le' w x) (emt x y) (fst (ee _ _) (mlb_l x y))).
    - intros x y.
      exact (transport (fun w => le' w y) (emt x y) (fst (ee _ _) (mlb_r x y))).
    - intros x y z a b.
      exact (transport (le' z) (emt x y)
               (fst (ee _ _) (mglb x y z (snd (ee z x) a) (snd (ee z y) b)))).
    - intros x y.
      exact (transport (le' x) (ejn x y) (fst (ee _ _) (jub_l x y))).
    - intros x y.
      exact (transport (le' y) (ejn x y) (fst (ee _ _) (jub_r x y))).
    - intros x y z a b.
      exact (transport (fun w => le' w z) (ejn x y)
               (fst (ee _ _) (jlub x y z (snd (ee x z) a) (snd (ee y z) b)))).
  Qed.

End Relations.

(** * 2. The rationals and closeness *)

(** Two ordered-field structures on [F] with the same ring operations,
    reciprocals that agree, and logically equivalent strict orders: the
    rationals land on the same elements, and closeness agrees. *)
Section Closeness.

  Context `{Funext} {F : Type} {pl : Plus F} {ml : Mult F} {z : Zero F}
    {on : One F} {n : Neg F} {apt apt' : Apart F} {rc : @Recip F z apt}
    {rc' : @Recip F z apt'} {le le' : Le F} {lt lt' : Lt F} {mt mt' : Meet F}
    {jn jn' : Join F}
    (C : @IsConstructiveOrderedField F pl ml z on n apt rc le lt mt jn)
    (C' : @IsConstructiveOrderedField F pl ml z on n apt' rc' le' lt' mt' jn')
    (erc : forall x (a : apt x z) (a' : apt' x z), rc x a = rc' x a')
    (el : forall x y, lt x y <-> lt' x y).

  (** A constructive ordered field is a set, by its tight apartness. *)
  Local Lemma ishset_cof_transfer : IsHSet F.
  Proof.
    destruct C' as [_ [_ [[T _ _ _ _] _ _] _ _] _].
    exact (@ishset_istightapart _ F _ T).
  Qed.

  Lemma cof_of_Q_transfer (q : Q)
    : @cof_of_Q F _ _ _ _ _ _ _ _ _ _ _ C q = @cof_of_Q F _ _ _ _ _ _ _ _ _ _ _ C' q.
  Proof.
    pose proof ishset_cof_transfer.
    revert q. srapply Quotient_ind_hprop. intros f.
    exact (ap (ml _) (erc _ _ _)).
  Qed.

  Lemma close_transfer (e : Q) (a b : F)
    : @close F _ _ _ _ _ _ _ _ _ _ _ C e a b <-> @close F _ _ _ _ _ _ _ _ _ _ _ C' e a b.
  Proof.
    unfold close. destruct (cof_of_Q_transfer e). split.
    - intros [u v]. exact (fst (el _ _) u, fst (el _ _) v).
    - intros [u v]. exact (snd (el _ _) u, snd (el _ _) v).
  Qed.

  Lemma iscofarchimedean_transfer
    : @IsCofArchimedean F _ _ _ _ _ _ _ _ _ _ _ C
      -> @IsCofArchimedean F _ _ _ _ _ _ _ _ _ _ _ C'.
  Proof.
    intros A a b l.
    refine (Trunc_functor _ _ (A a b (snd (el a b) l))).
    intros [q [u v]]. exists q. destruct (cof_of_Q_transfer q).
    exact (fst (el _ _) u, fst (el _ _) v).
  Qed.

  Lemma cr_limit_transfer
    : (forall x : @Approximation F (@closeness_cof F _ _ _ _ _ _ _ _ _ _ _ C),
         {l : F & IsApproxLimit x l})
      -> forall x : @Approximation F (@closeness_cof F _ _ _ _ _ _ _ _ _ _ _ C'),
         {l : F & IsApproxLimit x l}.
  Proof.
    intros lim x.
    destruct (lim (Build_Approximation F (@closeness_cof F _ _ _ _ _ _ _ _ _ _ _ C) (approximate x)
                     (fun d e => snd (close_transfer _ _ _) (approx_within x d e))))
      as [l L].
    exists l. intros e d. exact (fst (close_transfer _ _ _) (L e d)).
  Qed.

End Closeness.

(** * 3. The ordered field and the constructive reals *)

Section Transfer.

  Context {F : Type}.

  (** The two structures: the same ring operations up to paths, the
      relations logically equivalent, the lattice operations equal, and
      the reciprocals equal on every proof of apartness. *)
  Context {pl pl' : Plus F} {ml ml' : Mult F} {z z' : Zero F} {on on' : One F}
    {n n' : Neg F} {apt apt' : Apart F} {rc : @Recip F z apt} {rc' : @Recip F z' apt'}
    {le le' : Le F} {lt lt' : Lt F} {mt mt' : Meet F} {jn jn' : Join F}.

  Context (epl : pl = pl') (eml : ml = ml') (ez : z = z') (eo : on = on') (en : n = n')
    (ea : forall x y, apt x y <-> apt' x y) (ma : is_mere_relation F apt')
    (erc : forall x (a : apt x z) (a' : apt' x z'), rc x a = rc' x a')
    (ee : forall x y, le x y <-> le' x y) (me : is_mere_relation F le')
    (el : forall x y, lt x y <-> lt' x y) (ml0 : is_mere_relation F lt')
    (emt : forall x y, mt x y = mt' x y) (ejn : forall x y, jn x y = jn' x y).

  Theorem isconstructiveorderedfield_transfer
    : @IsConstructiveOrderedField F pl ml z on n apt rc le lt mt jn
      -> @IsConstructiveOrderedField F pl' ml' z' on' n' apt' rc' le' lt' mt' jn'.
  Proof.
    destruct epl, eml, ez, eo, en.
    intros [[R [_ A pext mext] nt mr] [_ P plt mpos] L].
    pose (A' := isapart_transfer apt apt' ea ma A).
    pose (AR := Build_IsApartRing F pl ml z on n apt' (@cring_ring F pl ml z on n R) A'
      (fun x1 y1 x2 y2 a => Trunc_functor _
         (sum_map (fst (ea x1 x2)) (fst (ea y1 y2)))
         (pext x1 y1 x2 y2 (snd (ea _ _) a)))
      (fun x1 y1 x2 y2 a => Trunc_functor _
         (sum_map (fst (ea x1 x2)) (fst (ea y1 y2)))
         (mext x1 y1 x2 y2 (snd (ea _ _) a)))).
    snapply Build_IsConstructiveOrderedField.
    - snapply Build_IsField.
      + exact R.
      + exact AR.
      + exact (fst (ea on z) nt).
      + intros x a'.
        exact (transport (fun w => ml x w = on) (erc x (snd (ea x z) a') a') (mr x _)).
    - snapply Build_IsPseudoOrderedRing.
      + exact AR.
      + exact (isfullpseudoorder_transfer apt apt' le le' lt lt' ea ma ee me el ml0 P).
      + intros x y w a. exact (fst (el _ _) (plt x y w (snd (el y w) a))).
      + intros x y a b.
        exact (fst (el _ _) (mpos x y (snd (el z x) a) (snd (el z y) b))).
    - exact (islatticeorder_transfer le le' mt mt' jn jn' ee me emt ejn L).
  Qed.

  Theorem isconstructivereals_transfer `{Funext}
    : @IsConstructiveReals F pl ml z on n apt rc le lt mt jn
      -> @IsConstructiveReals F pl' ml' z' on' n' apt' rc' le' lt' mt' jn'.
  Proof.
    intros [C A L].
    pose proof (isconstructiveorderedfield_transfer C) as C'.
    destruct epl, eml, ez, eo, en.
    exact (Build_IsConstructiveReals F _ _ _ _ _ _ _ _ _ _ _ C'
             (iscofarchimedean_transfer C C' erc el A)
             (cr_limit_transfer C C' erc el L)).
  Qed.

End Transfer.
