(** Finite powers of an object in a category with a terminal object
    and chosen pullbacks, and Beck-Chevalley along the square that
    extends a morphism by one coordinate. A binary product [a × b] is the
    chosen pullback of the two morphisms to the terminal object
    ([pbprod]); the power [X^n] is bracketed to the left, [X^0] the
    terminal object and [X^(n+1) = X^n × X] ([fpow]), so that the
    projection [fpow_proj] of [Fin (S n) = Fin n + Unit] sends the last
    index to the second projection, as a de Bruijn index 0 is the
    innermost variable. A family [Fin n -> hom c X] has a tuple
    ([ftuple]), determined by its projections ([ftuple_proj],
    [ftuple_unique]) and natural in [c] ([ftuple_comp]). The diagonal
    of [a] is a subobject of [a × a] ([sub_diag]), and a pair
    factors through it exactly when its two components agree
    ([factors_diag]).

    A morphism [h : c -> d] extends to [h × 1 : c × X -> d × X]
    ([fext]), and the square of [h × 1] over [h] through the first
    projections is a pullback; it is not the chosen one, but the chosen
    pullback of [h] and the first projection maps into it, which is all
    that moving Beck-Chevalley onto it needs ([beck_chevalley_map],
    [fext_beck_chevalley]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Remark 3.1 (p. 12),
    products bracketed from the left, and Lemma 2.9 (p. 10),
    Beck-Chevalley for a pullback square, used in the proof of
    Lemma 3.3 (pp. 14-15) for the square of [h × 1].
    Butz chooses binary products; here they are chosen pullbacks over the
    terminal object, so a regular category of [Logic/RegularCategory]
    has them.

    Contents:
    1. Binary products
    2. Finite powers and tuples
    3. The diagonal
    4. Beck-Chevalley along a square the chosen pullback maps into
    5. Extension by one coordinate

    Layer: Logic.
    Dependencies: Subobject, SubobjectPullback, SubobjectImage,
    SubobjectExists, SubobjectStable; Categories Category, MonicEpi,
    Terminal; Hierarchy FinSets, Notations, Orders; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Notations Orders.
From Quince.Categories Require Import Category MonicEpi Terminal.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists
  SubobjectStable.

Local Open Scope hierarchy_scope.

(** * 1. Binary products *)

Section Products.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C).

  (** The morphism to the terminal object. *)
  Definition term_mor (a : C) : hom a z := @center _ (tz a).

  Definition term_unique {a : C} (f g : hom a z) : f = g := @path_contr _ (tz a) f g.

  Definition pbprod (a b : C) : PullbackOf (term_mor a) (term_mor b)
    := PB _ _ _ (term_mor a) (term_mor b).

  Definition pbprod_ob (a b : C) : C := pb_ob (pbprod a b).

  Definition pbpr1 {a b : C} : hom (pbprod_ob a b) a := pb_pr1 (pbprod a b).

  Definition pbpr2 {a b : C} : hom (pbprod_ob a b) b := pb_pr2 (pbprod a b).

  Definition pbpair {a b c : C} (f : hom c a) (g : hom c b) : hom c (pbprod_ob a b)
    := pb_lift (pbprod a b) f g (term_unique _ _).

  Definition pbpair_pr1 {a b c : C} (f : hom c a) (g : hom c b) : cat_comp (pbpair f g) pbpr1 = f
    := pb_lift_pr1 _ _ _ _.

  Definition pbpair_pr2 {a b c : C} (f : hom c a) (g : hom c b) : cat_comp (pbpair f g) pbpr2 = g
    := pb_lift_pr2 _ _ _ _.

  Lemma pbprod_hom_unique {a b c : C} (u v : hom c (pbprod_ob a b))
    : cat_comp u pbpr1 = cat_comp v pbpr1 -> cat_comp u pbpr2 = cat_comp v pbpr2 -> u = v.
  Proof. exact (pb_hom_unique _ u v). Qed.

  Lemma pbpair_eta {a b c : C} (u : hom c (pbprod_ob a b))
    : pbpair (cat_comp u pbpr1) (cat_comp u pbpr2) = u.
  Proof. apply pbprod_hom_unique; [apply pbpair_pr1 | apply pbpair_pr2]. Qed.

  Lemma pbpair_comp {a b c d : C} (h : hom d c) (f : hom c a) (g : hom c b)
    : cat_comp h (pbpair f g) = pbpair (cat_comp h f) (cat_comp h g).
  Proof.
    apply pbprod_hom_unique.
    - exact (assoc' _ _ _ @ ap (cat_comp h) (pbpair_pr1 f g) @ (pbpair_pr1 _ _)^).
    - exact (assoc' _ _ _ @ ap (cat_comp h) (pbpair_pr2 f g) @ (pbpair_pr2 _ _)^).
  Qed.

End Products.

Example term_mor_terminal {C : PreCategory} {z : C} (tz : IsTerminal z)
  : term_mor tz z = cat_id z := term_unique tz _ _.

Example pbpair_hset `{Funext} {A B D : HSet} (f : D -> A) (g : D -> B) (x : D)
  : fst (pbpair (C := hset_precategory) isterminal_unit hset_pullbacks f g x).1 = f x
  := ap10 (pbpair_pr1 (C := hset_precategory) isterminal_unit hset_pullbacks f g) x.

(** * 2. Finite powers and tuples *)

Section Powers.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X : C).

  Local Notation pbprod_ob := (pbprod_ob tz PB).
  Local Notation pbpr1 := (pbpr1 tz PB).
  Local Notation pbpr2 := (pbpr2 tz PB).
  Local Notation pbpair := (pbpair tz PB).

  (** [X^n], bracketed to the left. *)
  Fixpoint fpow (n : nat) : C
    := match n with
       | 0%nat => z
       | S n => pbprod_ob (fpow n) X
       end.

  (** The projections; the last index is the last coordinate. *)
  Fixpoint fpow_proj {n : nat} : Fin n -> hom (fpow n) X
    := match n return Fin n -> hom (fpow n) X with
       | 0%nat => Empty_rec
       | S n => fun x => match x with
                         | inl y => cat_comp pbpr1 (fpow_proj y)
                         | inr _ => pbpr2
                         end
       end.

  Fixpoint ftuple {c : C} {n : nat} : (Fin n -> hom c X) -> hom c (fpow n)
    := match n return (Fin n -> hom c X) -> hom c (fpow n) with
       | 0%nat => fun _ => term_mor tz c
       | S n => fun f => pbpair (ftuple (fun i => f (inl i))) (f (inr tt))
       end.

  Lemma ftuple_proj {c : C} {n : nat} (f : Fin n -> hom c X) (x : Fin n)
    : cat_comp (ftuple f) (fpow_proj x) = f x.
  Proof.
    induction n as [|n IH].
    - destruct x.
    - destruct x as [y|[]]; cbn.
      + exact (assoc _ _ _ @ ap (fun w => cat_comp w _) (pbpair_pr1 tz PB _ _) @ IH _ y).
      + exact (pbpair_pr2 tz PB _ _).
  Qed.

  (** Two morphisms into [X^n] with the same projections are equal. *)
  Lemma ftuple_unique {c : C} {n : nat} (u v : hom c (fpow n))
    : (forall x, cat_comp u (fpow_proj x) = cat_comp v (fpow_proj x)) -> u = v.
  Proof.
    induction n as [|n IH]; intro p.
    - exact (term_unique tz u v).
    - apply pbprod_hom_unique.
      + apply IH. intro y.
        exact (assoc' _ _ _ @ p (inl y) @ assoc _ _ _).
      + exact (p (inr tt)).
  Qed.

  Lemma ftuple_ext {c : C} {n : nat} (f g : Fin n -> hom c X) (p : forall x, f x = g x)
    : ftuple f = ftuple g.
  Proof.
    apply ftuple_unique. intro x.
    exact (ftuple_proj f x @ p x @ (ftuple_proj g x)^).
  Qed.

  Lemma ftuple_comp {c d : C} {n : nat} (h : hom d c) (f : Fin n -> hom c X)
    : cat_comp h (ftuple f) = ftuple (fun x => cat_comp h (f x)).
  Proof.
    apply ftuple_unique. intro x.
    exact (assoc' _ _ _ @ ap (cat_comp h) (ftuple_proj f x) @ (ftuple_proj _ x)^).
  Qed.

  Lemma ftuple_eta {c : C} {n : nat} (u : hom c (fpow n))
    : ftuple (fun x => cat_comp u (fpow_proj x)) = u.
  Proof. apply ftuple_unique. intro x. exact (ftuple_proj _ x). Qed.

  Lemma ftuple_fproj {n : nat} : ftuple (fpow_proj (n := n)) = cat_id (fpow n).
  Proof.
    refine (_ @ ftuple_eta (cat_id _)).
    apply ftuple_ext. intro x. exact (id_left _)^.
  Qed.

  (** The projections of the first [n] coordinates of [X^(n+1)]. *)
  Lemma ftuple_fproj_incl {n : nat}
    : ftuple (fun x : Fin n => fpow_proj (inl x : Fin (S n))) = pbpr1.
  Proof.
    refine ((ftuple_comp pbpr1 fpow_proj)^ @ _).
    exact (ap (cat_comp pbpr1) ftuple_fproj @ id_right _).
  Qed.

End Powers.

Example fpow_zero {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X : C)
  : fpow tz PB X 0 = z := idpath.

Example fproj_last {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X : C)
  (n : nat) : fpow_proj tz PB X (inr tt : Fin (S n)) = pbpr2 tz PB := idpath.

(** In sets, the projection of a point of [X^2]. *)
Example fproj_hset `{Funext} (A : HSet) (a b : A) (p q : _)
  : fpow_proj (C := hset_precategory) isterminal_unit hset_pullbacks A (inl (inr tt) : Fin 2)
      ((((((tt, a); p) : fpow isterminal_unit hset_pullbacks A 1), b); q)
       : fpow isterminal_unit hset_pullbacks A 2) = a
  := idpath.

Example ftuple_hset `{Funext} (A D : HSet) (f : Fin 2 -> (D -> A)) (x : D)
  : fpow_proj (C := hset_precategory) isterminal_unit hset_pullbacks A (inl (inr tt) : Fin 2)
      (ftuple (C := hset_precategory) isterminal_unit hset_pullbacks A f x) = f (inl (inr tt)) x
  := ap10 (ftuple_proj (C := hset_precategory) isterminal_unit hset_pullbacks A f
              (inl (inr tt) : Fin 2)) x.

(** * 3. The diagonal *)

Section Diagonal.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C).

  Definition fdiag (a : C) : hom a (pbprod_ob tz PB a a) := pbpair tz PB (cat_id a) (cat_id a).

  Lemma ismonic_fdiag (a : C) : IsMonic (fdiag a).
  Proof.
    apply (ismonic_cancel (fdiag a) (pbpr1 tz PB)).
    exact (transport IsMonic (pbpair_pr1 tz PB _ _)^ (ismonic_id a)).
  Qed.

  Definition sub_diag (a : C) : Subobject (pbprod_ob tz PB a a)
    := Build_Subobject a (fdiag a) (ismonic_fdiag a).

  (** A pair factors through the diagonal exactly when its components
      agree. *)
  Lemma factors_diag {a c : C} (f g : hom c a)
    : FactorsThrough (pbpair tz PB f g) (sub_diag a) <-> f = g.
  Proof.
    split.
    - intros [k p].
      refine ((pbpair_pr1 tz PB f g)^ @ ap (fun w => cat_comp w _) p^ @ _).
      refine (assoc' _ _ _ @ _ @ assoc _ _ _ @ ap (fun w => cat_comp w _) p
              @ pbpair_pr2 tz PB f g).
      exact (ap (cat_comp k) (pbpair_pr1 tz PB _ _ @ (pbpair_pr2 tz PB _ _)^)).
    - intros []. exists f.
      exact (pbpair_comp tz PB f _ _ @ ap011 (pbpair tz PB) (id_right f) (id_right f)).
  Qed.

End Diagonal.

Example sub_diag_mor {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (a : C)
  : sub_mor (sub_diag tz PB a) = pbpair tz PB (cat_id a) (cat_id a) := idpath.

(** * 4. Beck-Chevalley along a square the chosen pullback maps into *)

Section Square.

  Context {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
    {l i j q : C} (w : hom l j) (u : hom i j) (q1 : hom q l) (q2 : hom q i).

  (** Pullback along equal morphisms. *)
  Lemma sub_pull_path {c' c : C} {h h' : hom c' c} (p : h = h') (S : Subobject c)
    : sub_pull PB h S ≤ sub_pull PB h' S.
  Proof. destruct p. exact (sub_le_refl _). Qed.

  (** One direction holds for any commuting square. *)
  Lemma beck_chevalley_square_le (sq : cat_comp q1 w = cat_comp q2 u) (S : Subobject i)
    : sub_exists IM q1 (sub_pull PB q2 S) ≤ sub_pull PB w (sub_exists IM u S).
  Proof.
    apply (im_least _), factors_pull.
    pose (Y := PB _ _ _ q2 (sub_mor S)).
    refine (factors_path (factors_precomp (pb_pr2 Y) (sub_exists_factor IM u S)) _).
    exact (assoc _ _ _ @ ap (fun x => cat_comp x u) (pb_square Y)^ @ assoc' _ _ _
             @ ap (cat_comp (pb_pr1 Y)) sq^ @ assoc _ _ _).
  Qed.

  (** The other, under stability, when the chosen pullback of [u] along
      [w] maps into the square over both legs. *)
  Lemma beck_chevalley_map (st : StableImages PB IM)
    (k : hom (pb_ob (PB _ _ _ w u)) q) (e1 : cat_comp k q1 = pb_pr1 (PB _ _ _ w u))
    (e2 : cat_comp k q2 = pb_pr2 (PB _ _ _ w u)) (S : Subobject i)
    : sub_pull PB w (sub_exists IM u S) ≤ sub_exists IM q1 (sub_pull PB q2 S).
  Proof.
    refine (sub_le_trans (beck_chevalley PB IM w u st S) _).
    apply (im_least _).
    pose (Y := PB _ _ _ (pb_pr2 (PB _ _ _ w u)) (sub_mor S)).
    pose (g := factors_pull PB q2 (f := cat_comp (pb_pr1 Y) k) (S := S)
                 (pb_pr2 Y; (pb_square Y)^ @ ap (cat_comp (pb_pr1 Y)) e2^ @ assoc _ _ _)).
    refine (factors_path (factors_precomp g.1 (sub_exists_factor IM q1 (sub_pull PB q2 S))) _).
    exact (assoc _ _ _ @ ap (fun x => cat_comp x q1) g.2 @ assoc' _ _ _
             @ ap (cat_comp (pb_pr1 Y)) e1).
  Qed.

End Square.

(** * 5. Extension by one coordinate *)

Section Extension.

  Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (IM : Images C)
    (X : C).

  Local Notation pbprod_ob := (pbprod_ob tz PB).
  Local Notation pbpr1 := (pbpr1 tz PB).
  Local Notation pbpr2 := (pbpr2 tz PB).
  Local Notation pbpair := (pbpair tz PB).

  (** [h × 1]. *)
  Definition fext {c d : C} (h : hom c d) : hom (pbprod_ob c X) (pbprod_ob d X)
    := pbpair (cat_comp pbpr1 h) pbpr2.

  Definition fext_pr1 {c d : C} (h : hom c d) : cat_comp (fext h) pbpr1 = cat_comp pbpr1 h
    := pbpair_pr1 tz PB _ _.

  Definition fext_pr2 {c d : C} (h : hom c d) : cat_comp (fext h) pbpr2 = pbpr2
    := pbpair_pr2 tz PB _ _.

  Lemma fext_beck_chevalley (st : StableImages PB IM) {c d : C} (h : hom c d)
    (S : Subobject (pbprod_ob d X))
    : (sub_pull PB h (sub_exists IM pbpr1 S) ≤ sub_exists IM pbpr1 (sub_pull PB (fext h) S))
      * (sub_exists IM pbpr1 (sub_pull PB (fext h) S) ≤ sub_pull PB h (sub_exists IM pbpr1 S)).
  Proof.
    split.
    - pose (P := PB _ _ _ h (pbpr1 : hom (pbprod_ob d X) d)).
      refine (beck_chevalley_map PB IM h pbpr1 pbpr1 (fext h) st
                (pbpair (pb_pr1 P) (cat_comp (pb_pr2 P) pbpr2)) (pbpair_pr1 tz PB _ _) _ S).
      apply pbprod_hom_unique.
      + refine (assoc' _ _ _ @ ap (cat_comp _) (fext_pr1 h) @ assoc _ _ _ @ _).
        exact (ap (fun x => cat_comp x h) (pbpair_pr1 tz PB _ _) @ pb_square P).
      + exact (assoc' _ _ _ @ ap (cat_comp _) (fext_pr2 h) @ pbpair_pr2 tz PB _ _).
    - exact (beck_chevalley_square_le PB IM h pbpr1 pbpr1 (fext h) (fext_pr1 h)^ S).
  Qed.

End Extension.

Example fext_mor {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C) (X : C)
  {c d : C} (h : hom c d)
  : fext tz PB X h = pbpair tz PB (cat_comp (pbpr1 tz PB) h) (pbpr2 tz PB) := idpath.
