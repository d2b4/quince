(** The Cartesian cube category is the free category with finite
    products on a bipointed object. In a category with a terminal
    object [1] and binary products, an object [I] has powers [I^n],
    with [I^0 = 1] and [I^(n+1) = I^n × I], and a morphism into [I^n] is
    an [n]-tuple of morphisms into [I]. Given endpoints [0, 1 : 1 -> I],
    a dimension term in [m] names is read as a morphism [I^m -> I]: a
    name as its projection, an endpoint as the constant. Reading a
    morphism of cubes, an [n]-tuple of terms, as the tuple of their
    readings is a functor; it sends [[0]] to [1], the products of cubes
    to products, and the generic endpoints to [0] and [1]. Conversely,
    a functor [G] from the cubes that sends [[0]] to a terminal object
    compares with the reading of its own bipointed [G [1]], naturally,
    and the comparison is an isomorphism when [G] sends the projections
    of each cube to a power of [G [1]].

    Original. Angiuli, Brunerie, Coquand, Harper, Hou and Licata,
    "Syntax and models of Cartesian cubical type theory", MSCS 31(4)
    (2021), section 1.2, page 427 (the Cartesian cube category "the free
    finite product category on an interval object" with endpoints [0]
    and [1]) and page 462, state the universal property without proof.

    Contents:
    1. The reading of the cube category
    2. Comparison with a functor from the cubes
    3. Sets

    Layer: TypeTheory.
    Dependencies: CartesianCube; Categories Category, Functor,
    NaturalTransformation, Iso, Terminal, BinProduct, Exponential,
    CartesianMonoidal, ObjectPower, RelativeKleisli; Combinatorics
    FinArith; Hierarchy FinSets; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso Terminal
  BinProduct Exponential CartesianMonoidal ObjectPower RelativeKleisli.
From Quince.Combinatorics Require Import FinArith.
From Quince.TypeTheory Require Import SyntaxMonad CartesianCube.

(** * 1. The reading of the cube category *)

Section Reading.

  Context `{Funext}.

  (** The [j]-th projection of [[n]], the term [x_j]. *)
  Definition cube_proj (n : nat) (j : Fin n) : hom (cube n) (cube 1) := fun _ => inl j.

  (** The endpoint [e] of the interval, a point of [[1]]. *)
  Definition cube_end (e : Bool) : hom (cube 0) (cube 1) := fun _ => inr e.

  Context {C : PreCategory} (P : BinProducts C) (t : C) (ht : IsTerminal t) (I : C)
    (i0 i1 : hom t I).

  (** The given endpoint [e] of [I]. *)
  Definition iend (e : Bool) : hom t I := if e then i1 else i0.

  (** A dimension term in [m] names as a morphism [I^m -> I]. *)
  Definition iterm (m : nat) (r : Fin m + Bool) : hom (ipow P t I m) I
    := match r with
       | inl i => ipr P t I m i
       | inr e => cat_comp (to_terminal t ht (ipow P t I m)) (iend e)
       end.

  (** A morphism [[m] -> [n]], an [n]-tuple of terms, reads as the
      tuple of their readings, [I^m -> I^n]. *)
  Definition cube_interp : Functor cart_cube C.
  Proof.
    snapply (Build_Functor cart_cube C (fun a => ipow P t I (rkl_ob a))
               (fun a b f => ituple P t ht I (rkl_ob b) (fun j => iterm (rkl_ob a) (f j)))).
    - intros [n]. exact (ituple_ipr P t ht I n).
    - intros [l] [m] [n] f g. cbn in f, g. cbn.
      apply (ituple_unique P t ht I). intro j.
      rewrite <- assoc, !ituple_pr.
      destruct (g j) as [i|e]; cbn.
      + symmetry. exact (ituple_pr P t ht I m (fun j0 => iterm l (f j0)) i).
      + rewrite assoc. apply (ap (fun h => cat_comp h (iend e))).
        exact (@path_contr _ (ht _) _ _).
  Defined. (* data: the reading of morphisms, which [cube_interp_hset_diag] runs *)

  Example cube_interp_ob (n : nat) : cube_interp (cube n) = ipow P t I n := idpath.

  (** The reading sends the projections of [[n]] to those of [I^n],
      and the generic endpoints to the given ones, up to [I^1 = 1 × I]. *)
  Lemma cube_interp_proj (n : nat) (j : Fin n)
    : cat_comp (fmor cube_interp (cube_proj n j)) (ipr P t I 1 (inr tt)) = ipr P t I n j.
  Proof. exact (ituple_pr P t ht I 1 _ (inr tt)). Qed.

  Lemma cube_interp_end (e : Bool)
    : cat_comp (fmor cube_interp (cube_end e)) (ipr P t I 1 (inr tt)) = iend e.
  Proof.
    refine (ituple_pr P t ht I 1 _ (inr tt) @ _). cbn.
    refine (ap (fun h => cat_comp h (iend e)) (@path_contr _ (ht t) _ (cat_id t)) @ _).
    apply id_left.
  Qed.

  (** The reading preserves the terminal object and binary products. *)
  Lemma isterminal_cube_interp_zero : IsTerminal (cube_interp (cube 0)).
  Proof. exact ht. Qed.

  Lemma isbinproduct_cube_interp (m n : nat)
    : IsBinProduct (fmor cube_interp (cube_pr1 m n)) (fmor cube_interp (cube_pr2 m n)).
  Proof.
    intros c f g.
    pose (e := equiv_fin_add m n).
    (* The reading of a projection of [[m + n]] is the tuple of the
       projections of [I^(m + n)] it keeps. *)
    pose (r1 := ituple P t ht I m (fun i => ipr P t I (m + n) (e (inl i)))).
    pose (r2 := ituple P t ht I n (fun j => ipr P t I (m + n) (e (inr j)))).
    pose (h := ituple P t ht I (m + n) (fun x => match e^-1 x with
      | inl i => cat_comp f (ipr P t I m i) | inr j => cat_comp g (ipr P t I n j) end)).
    snrefine (Build_Contr _ (h; _) _).
    - split.
      + change (cat_comp h r1 = f). unfold r1. rewrite ituple_comp.
        apply (ituple_unique P t ht I). intro i.
        rewrite ituple_pr. unfold h. rewrite ituple_pr. unfold e. rewrite eissect. reflexivity.
      + change (cat_comp h r2 = g). unfold r2. rewrite ituple_comp.
        apply (ituple_unique P t ht I). intro j.
        rewrite ituple_pr. unfold h. rewrite ituple_pr. unfold e. rewrite eissect. reflexivity.
    - intros [h' [p q]]. change (cat_comp h' r1 = f) in p. change (cat_comp h' r2 = g) in q.
      apply path_sigma_hprop. cbn.
      apply (ituple_unique P t ht I). intro x. unfold h. rewrite ituple_pr.
      rewrite <- (eisretr e x). rewrite eissect.
      destruct (e^-1 x) as [i|j].
      + rewrite <- p, <- assoc. unfold r1. rewrite ituple_pr. reflexivity.
      + rewrite <- q, <- assoc. unfold r2. rewrite ituple_pr. reflexivity.
  Qed.

End Reading.

(** * 2. Comparison with a functor from the cubes *)

Section Comparison.

  Context `{Funext} {C : PreCategory} (P : BinProducts C) (t : C) (ht : IsTerminal t)
    (G : Functor cart_cube C) (hG : IsTerminal (G (cube 0))).

  (** The endpoints of [G [1]], from [t] through [G [0]]. *)
  Definition gend (e : Bool) : hom t (G (cube 1))
    := cat_comp (@center _ (hG t)) (fmor G (cube_end e)).

  (** The comparison of [G] with the reading of [G [1]] has at [[n]]
      the tuple of [G]'s projections [G [n] -> G [1]]. *)
  Definition cube_compare
    : NatTrans G (cube_interp P t ht (G (cube 1)) (gend false) (gend true)).
  Proof.
    pose (F := cube_interp P t ht (G (cube 1)) (gend false) (gend true)).
    snrefine (Build_NatTrans cart_cube C G F
      (fun a : cart_cube => match a return hom (G a) (F a) with
         | rkl n => ituple P t ht (G (cube 1)) n (fun j => fmor G (cube_proj n j)) end) _).
    intros [m] [n] f. cbn in f.
    apply (ituple_unique P t ht). intro j.
    rewrite <- !assoc, !ituple_pr, <- fmor_comp.
    (* [f] then the projection [x_j] is the term [f j]. *)
    change (fmor G (a := cube m) (b := cube 1) (fun _ : Fin 1 => f j)
            = cat_comp (ituple P t ht (G (cube 1)) m (fun j => fmor G (cube_proj m j)))
                (iterm P t ht (G (cube 1)) (gend false) (gend true) m (f j))).
    destruct (f j) as [i|e]; cbn.
    - symmetry. exact (ituple_pr P t ht (G (cube 1)) m _ i).
    - (* The constant term [e] factors through [[0]]. *)
      transitivity (fmor G (cat_comp (@center _ (isterminal_cube_zero (cube m))) (cube_end e)));
        [reflexivity|].
      rewrite fmor_comp.
      assert (q : iend t (G (cube 1)) (gend false) (gend true) e = gend e)
        by (destruct e; reflexivity).
      rewrite q. unfold gend. rewrite !assoc.
      apply (ap (fun h => cat_comp h _)).
      exact (@path_contr _ (hG _) _ _).
  Defined. (* data: the components, which [cube_compare_cube] computes *)

  Example cube_compare_cube (n : nat)
    : cube_compare (cube n) = ituple P t ht (G (cube 1)) n (fun j => fmor G (cube_proj n j))
    := idpath.

  (** When [G] sends the projections of each [[n]] to a power of
      [G [1]], the comparison is an isomorphism at each cube: [G] is
      the reading of its own bipointed [G [1]], up to isomorphism. *)
  Lemma isiso_cube_compare
    (hp : forall n : nat, IsPower (G (cube 1)) n (fun j => fmor G (cube_proj n j))) (n : nat)
    : IsIso (cube_compare (cube n)).
  Proof. exact (isiso_ituple_power P t ht (G (cube 1)) n _ (hp n)). Qed.

End Comparison.

(** * 3. Sets *)

Section Sets.

  Context `{Funext}.

  (** The reading in sets of the bipointed [Bool]. *)
  Definition cube_interp_hset : Functor cart_cube hset_precategory
    := cube_interp binproducts_hset unit_hset isterminal_unit (Build_HSet Bool)
         (fun _ => false) (fun _ => true).

  Example cube_interp_hset_ob
    : cube_interp_hset (cube 1) = prod_hset unit_hset (Build_HSet Bool) := idpath.

  Example iterm_hset_end (b : Bool)
    : iterm binproducts_hset unit_hset isterminal_unit (Build_HSet Bool) (fun _ => false)
        (fun _ => true) 1 (inr true) (tt, b) = true
    := idpath.

  Example iend_hset : iend (C := hset_precategory) unit_hset (Build_HSet Bool) (fun _ => false) (fun _ => true) true tt = true
    := idpath.

  (** The diagonal [[1] -> [2]] reads as [b ↦ (b, b)]. *)
  Example cube_interp_hset_diag (b : Bool)
    : snd (fmor cube_interp_hset (cube_diag 0) (tt, b)) = b
      /\ snd (fst (fmor cube_interp_hset (cube_diag 0) (tt, b))) = b.
  Proof.
    pose (pr := ituple_pr (C := hset_precategory) binproducts_hset unit_hset isterminal_unit
                  (Build_HSet Bool) 2
                  (fun j => iterm binproducts_hset unit_hset isterminal_unit (Build_HSet Bool)
                              (fun _ => false) (fun _ => true) 1 (cube_diag 0 j))).
    exact (ap10 (pr (inr tt)) (tt, b), ap10 (pr (inl (inr tt))) (tt, b)).
  Qed.

  (** The generic endpoint [1] reads as the point [true]. *)
  Example cube_interp_hset_end : snd (fmor cube_interp_hset (cube_end true) tt) = true.
  Proof.
    exact (ap10 (cube_interp_end (C := hset_precategory) binproducts_hset unit_hset
                   isterminal_unit (Build_HSet Bool) (fun _ => false) (fun _ => true) true) tt).
  Qed.

  Example cube_proj_end (e : Bool) (x : Fin 1)
    : (cube_proj 1 (inr tt) : Fin 1 -> Fin 1 + Bool) x = inl (inr tt)
      /\ (cube_end e : Fin 1 -> Fin 0 + Bool) (inr tt) = inr e
    := (idpath, idpath).

  (** The reading compares with itself through its endpoints. *)
  Example gend_hset (e : Bool)
    : gend (C := hset_precategory) unit_hset cube_interp_hset isterminal_unit e
      = cat_comp (@center _ (isterminal_unit unit_hset)) (fmor cube_interp_hset (cube_end e))
    := idpath.

End Sets.
