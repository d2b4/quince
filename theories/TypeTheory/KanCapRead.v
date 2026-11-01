(** A cap of the degenerate line [x ∘ wk] of a generalised element [x]
    of [[n]], on the face [z = s], read back as a family over [x]: its
    value at [f] is the cap's at [⟨f, s/z⟩]. A family over [x] whose
    constant line agrees with the cap agrees with the reading, and the
    reading is uniform: caps whose values are those of another at the
    lifted maps are read to values of the other at the composed maps.
    Also: joins of partial families whose parts have the same values
    have the same values.

    A composite [com^{r→s}] of a problem over [x ∘ wk] is such a cap,
    so this is how a composition in a type over [Γ] gives an element at
    [x], as the weak glueing of Angiuli et al. does with
    [com^{1→0}_B (b)].

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 448 (weak glue introduction, an
    element [com^{1→0}_B [α ↦ x.snd(h)x, β ↦ _.unglue(g)] (b)] of [B]).

    Contents:
    1. Reading a cap of the degenerate line
    2. Agreement and uniformity
    3. Joins with the same values

    Layer: TypeTheory.
    Dependencies: KanJoin, KanPathRead, KanPiApp, KanFill, KanCoe,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafTypes; Categories Category, Functor, Presheaf, Elements;
    Hierarchy Lattice; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Lattice.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanFill KanCoe KanPiApp KanPathRead KanJoin.

Section KanCapRead.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)).

  (** [x ∘ wk], the line constant in its last name. *)
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 1. Reading a cap of the degenerate line *)

  Lemma cap_read_map {n : nat} (s : dim_term n) {m : cart_cube} (f : hom m (cube n))
    : cat_comp (cat_comp f (dim_inst n s)) (cube_wk n) = f.
  Proof. exact ((assoc f _ _)^ @ ap (cat_comp f) (dim_inst_wk n s) @ id_right f). Qed.

  (** [⟨f, s/z⟩] lies in the face [z = s]. *)
  Lemma cap_read_holds {n : nat} (s : dim_term n) {m : cart_cube} (f : hom m (cube n))
    : ds_holds (cap_sieve n s) (cat_comp f (dim_inst n s)).
  Proof. exact (ds_closed (cap_sieve n s) f (dim_inst n s) (cap_inst_holds s)). Qed.

  Definition cap_read {n : nat} (x : GenEl (cube n)) (s : dim_term n)
    (c : PFam A (wk x) (cap_sieve n s))
    : PFam A x (ds_top (cube n))
    := pfam_repoint (A := A) (fun m f => ap (x m) (cap_read_map s f))
         (pfam_mono (A := A) (S := ds_top (cube n))
            (fun m f _ => cap_read_holds s f
               : ds_holds (ds_pull (cap_sieve n s) (dim_inst n s)) f)
            (pfam_restrict (A := A) (dim_inst n s) c)).

  Example cap_read_value {n : nat} (x : GenEl (cube n)) (s : dim_term n)
    (c : PFam A (wk x) (cap_sieve n s))
    (m : cart_cube) (f : hom m (cube n)) (u : ds_holds (ds_top (cube n)) f)
    : (cap_read x s c).1 m f u
      = transport (fun w => El (cpsh_ob A (m; w))) (ap (x m) (cap_read_map s f))
          (c.1 m (cat_comp f (dim_inst n s)) (cap_read_holds s f))
    := idpath.

  (** * 2. Agreement and uniformity *)

  (** A family whose constant line agrees with the cap agrees with its reading. *)
  Lemma cap_read_agree {n : nat} (x : GenEl (cube n)) (s : dim_term n)
    (c : PFam A (wk x) (cap_sieve n s))
    {S : DSieve (cube n)} (u : PFam A x S)
    (a : PAgree (A := A) (pfam_restrict (A := A) (cube_wk n) u) c)
    : PAgree (A := A) u (cap_read x s c).
  Proof.
    intros m f h u'.
    pose (hd := transport (fun g => ds_holds S g) (cap_read_map s f)^ h
                : ds_holds (ds_pull S (cube_wk n)) (cat_comp f (dim_inst n s))).
    refine (pfam_value_path u (cap_read_map s f) hd h @ _).
    exact (ap (transport (fun w => El (cpsh_ob A (m; w))) (ap (x m) (cap_read_map s f)))
             (a m _ hd (cap_read_holds s f))).
  Qed.

  (** Caps whose values are those of another at the lifted maps are read
      to the values of the other's reading at the composed maps. *)
  Lemma cap_read_uniform {j n : nat} (h : hom (cube j) (cube n)) (x : GenEl (cube n))
    (s : dim_term n) (c : PFam A (wk x) (cap_sieve n s))
    (c' : PFam A (wk (genel_restrict h x)) (cap_sieve j (dim_subst s h)))
    (hc : forall m f p p', elv (c'.1 m f p') = elv (c.1 m (cat_comp f (cube_lift h)) p))
    (m : cart_cube) (f : hom m (cube j)) (u : ds_holds (ds_top (cube n)) (cat_comp f h))
    (u' : ds_holds (ds_top (cube j)) f)
    : elv ((cap_read (genel_restrict h x) (dim_subst s h) c').1 m f u')
      = elv ((cap_read x s c).1 m (cat_comp f h) u).
  Proof.
    cbn [cap_read pfam_repoint pfam_mono pfam_restrict pr1].
    refine (elv_transport (fun w => cpsh_ob A (m; w)) _ _ @ _ @
              (elv_transport (fun w => cpsh_ob A (m; w)) _ _)^).
    pose (e := (assoc f _ _)^ @ ap (cat_comp f) (dim_inst_lift_subst h s) @ assoc f _ _
               : cat_comp (cat_comp f (dim_inst j (dim_subst s h))) (cube_lift h)
                 = cat_comp (cat_comp f h) (dim_inst n s)).
    refine (hc m _ (transport (fun g => ds_holds (cap_sieve n s) g) e^
                      (cap_read_holds s (cat_comp f h))) _ @ _).
    exact (elv_pfam (C := A) (c : PFam A (wk x) (cap_sieve n s)) e _ _).
  Qed.

  (** * 3. Joins with the same values *)

  (** Two joins, over two code presheaves, have the same values at [f1]
      and [f2] when their parts do and each part of the first holds at
      [f1] only where the matching part of the second holds at [f2]. *)
  Lemma pfam_join_elv_ty {Γ1 Γ2 : Psh} {A1 : CodePsh U El (elements Γ1)}
    {A2 : CodePsh U El (elements Γ2)} {c1 c2 : cart_cube} {x1 : GenEl (Γ := Γ1) c1}
    {x2 : GenEl (Γ := Γ2) c2} {S1 S1' : DSieve c1} {S2 S2' : DSieve c2} (t1 : PFam A1 x1 S1)
    (t1' : PFam A1 x1 S1') (a1 : PAgree (A := A1) t1 t1') (t2 : PFam A2 x2 S2)
    (t2' : PFam A2 x2 S2') (a2 : PAgree (A := A2) t2 t2') {m : cart_cube} (f1 : hom m c1)
    (f2 : hom m c2)
    (i : ds_holds S1 f1 -> ds_holds S2 f2) (i' : ds_holds S1' f1 -> ds_holds S2' f2)
    (e : forall p q, elv (t1.1 m f1 p) = elv (t2.1 m f2 q))
    (e' : forall p q, elv (t1'.1 m f1 p) = elv (t2'.1 m f2 q))
    (h1 : ds_holds (ds_or S1 S1') f1) (h2 : ds_holds (ds_or S2 S2') f2)
    : elv ((pfam_join (A := A1) t1 t1' a1).1 m f1 h1)
      = elv ((pfam_join (A := A2) t2 t2' a2).1 m f2 h2).
  Proof.
    change (elv (pfam_join_value U El A1 t1 t1' m f1 h1)
            = elv (pfam_join_value U El A2 t2 t2' m f2 h2)).
    unfold pfam_join_value.
    destruct (orb_case _ _ h1) as [p|p], (orb_case _ _ h2) as [q|q].
    - exact (e p q).
    - exact (e p (i p) @ ap elv (a2 m f2 (i p) q)).
    - exact (e' p (i' p) @ ap elv (a2 m f2 q (i' p))^).
    - exact (e' p q).
  Qed.

  (** The case of one code presheaf. *)
  Lemma pfam_join_elv {c1 c2 : cart_cube} {x1 : GenEl c1} {x2 : GenEl c2}
    {S1 S1' : DSieve c1} {S2 S2' : DSieve c2} (t1 : PFam A x1 S1) (t1' : PFam A x1 S1')
    (a1 : PAgree (A := A) t1 t1') (t2 : PFam A x2 S2) (t2' : PFam A x2 S2')
    (a2 : PAgree (A := A) t2 t2') {m : cart_cube} (f1 : hom m c1) (f2 : hom m c2)
    (i : ds_holds S1 f1 -> ds_holds S2 f2) (i' : ds_holds S1' f1 -> ds_holds S2' f2)
    (e : forall p q, elv (t1.1 m f1 p) = elv (t2.1 m f2 q))
    (e' : forall p q, elv (t1'.1 m f1 p) = elv (t2'.1 m f2 q))
    (h1 : ds_holds (ds_or S1 S1') f1) (h2 : ds_holds (ds_or S2 S2') f2)
    : elv ((pfam_join (A := A) t1 t1' a1).1 m f1 h1)
      = elv ((pfam_join (A := A) t2 t2' a2).1 m f2 h2).
  Proof. exact (pfam_join_elv_ty t1 t1' a1 t2 t2' a2 f1 f2 i i' e e' h1 h2). Qed.

End KanCapRead.

Arguments cap_read_map {_ n} s {m} f.
Arguments cap_read_holds {_ n} s {m} f.
Arguments cap_read {_ U El Γ A n} x s c.
Arguments cap_read_agree {_ U El Γ A n} x s c {S} u a _ _ _ _.
Arguments cap_read_uniform {_ U El Γ A j n} h x s c c' hc m f u u'.
Arguments pfam_join_elv_ty {_ U El Γ1 Γ2 A1 A2 c1 c2 x1 x2 S1 S1' S2 S2'} t1 t1' a1 t2 t2' a2
  {m} f1 f2 i i' e e' h1 h2.
Arguments pfam_join_elv {_ U El Γ A c1 c2 x1 x2 S1 S1' S2 S2'} t1 t1' a1 t2 t2' a2 {m} f1 f2
  i i' e e' h1 h2.
