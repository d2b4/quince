(** The torus is the product of two circles: [t2c : Torus -> Circle *
    Circle] sends the two loops to the loops of the two factors and the
    surface to the product square, [c2t] is double circle recursion, and
    both composites are the identity by a composite of path cubes.

    Re-proved from Coq-HoTT Spaces.Torus.TorusEquivCircles onto the
    Quince tower, with upstream's definitions and proofs, over the
    kernel's seeds Spaces.Circle and Spaces.Torus.Torus and its Cubical
    library.

    Contents:
    1. The maps between the torus and two circles
    2. The computation rule of [c2t'] as a cube
    3. The equivalence

    Layer: SyntheticHomotopy.
    Dependencies: HoTT Basics, Types, Cubical (DPath, PathSquare,
    DPathSquare, PathCube, DPathCube), Spaces.Circle,
    Spaces.Torus.Torus.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Cubical.DPath Cubical.PathSquare Cubical.DPathSquare
  Cubical.PathCube Cubical.DPathCube.
From HoTT Require Import Spaces.Circle Spaces.Torus.Torus.

(** * 1. The maps between the torus and two circles *)


(** Here is a cube filler for help with circle recursion into the torus *)
Definition c2t_square_and_cube
  : {s : PathSquare loop_a loop_a
      (ap (Circle_rec _ tbase loop_b) loop)
      (ap (Circle_rec _ tbase loop_b) loop)
    &  PathCube s surf hr hr
       (sq_G1 (Circle_rec_beta_loop _ _ _))
       (sq_G1 (Circle_rec_beta_loop _ _ _))}.
Proof.
  apply cu_fill_left.
Defined. (* data: the cap is used in [c2t'] *)

(** We define the map from the Torus to the Circles *)
Definition t2c : Torus -> Circle * Circle.
Proof.
  snapply Torus_rec.
  + exact (base, base). (* The point of the torus is taken to (base, base *)
  + exact (path_prod' loop 1). (* loop_a is taken to loop in the first *)
  + exact (path_prod' 1 loop). (* loop_b is taken to loop in the second *)
  + exact (sq_prod (hr, vr)). (* The square is the obvious product of squares *)
Defined. (* computes: [t2c] on points *)

(** We now define the curried function from the circles to the torus. *)
(** As upstream, [Funext] could be removed from this definition by
    [intro] and [revert], at the cost of redoing the cube algebra of
    [c2t'_beta]. *)
Definition c2t' `{Funext} : Circle -> Circle -> Torus.
Proof.
  snapply Circle_rec.
  + snapply Circle_rec.     (* Double circle recursion *)
    - exact tbase.      (* The basepoint is sent to the point of the torus *)
    - exact loop_b.     (* The second loop is sent to loop_b *)
  + apply path_forall.  (* We use function extensionality here to induct *)
    snapply Circle_ind.  (* Circle induction as a DPath *)
    - exact loop_a.     (* The first loop is sent to loop_a *)
    - srapply sq_dp^-1. (* This DPath is actually a square *)
      apply (pr1 c2t_square_and_cube). (* We apply the cap we found above *)
Defined. (* computes: [c2t'] on points *)

Example t2c_tbase : t2c tbase = (base, base) := idpath.

Example c2t'_base `{Funext} : c2t' base base = tbase := idpath.

(** Here is the uncurried version *)
Definition c2t `{Funext} : Circle * Circle -> Torus.
Proof.
  apply uncurry, c2t'.
Defined. (* computes: [c2t] on points *)

Example c2t_base `{Funext} : c2t (base, base) = tbase := idpath.

(** * 2. The computation rule of [c2t'] as a cube *)

(** Computation rules for c2t' as a cube filler *)
Definition c2t'_beta `{Funext} :
  {bl1 : PathSquare (ap (fun y => c2t' base y) loop) loop_b 1 1 &
  {bl2 : PathSquare (ap (fun x => c2t' x base) loop) loop_a 1 1 &
  PathCube (sq_ap011 c2t' loop loop) surf bl2 bl2 bl1 bl1}}.
Proof.
  nrefine (_;_;_).
  unfold sq_ap011.
  (* 1. Unfusing ap *)
  nrefine (cu_concat_lr (cu_ds (dp_apD_nat
    (fun y => ap_compose _ (fun f => f y) _) _)) _
    (sji0:=?[X1]) (sji1:=?X1) (sj0i:=?[Y1]) (sj1i:=?Y1) (pj11:=1)).
  (* 2. Reducing c2t' on loop *)
  nrefine (cu_concat_lr (cu_ds (dp_apD_nat
    (fun x => ap_apply_l _ _ @ apD10 (ap _(Circle_rec_beta_loop _ _ _)) x) _)) _
    (sji0:=?[X2]) (sji1:=?X2) (sj0i:=?[Y2]) (sj1i:=?Y2) (pj11:=1)).
  (* 3. Reducing ap10 on function extensionality *)
  nrefine (cu_concat_lr (cu_ds (dp_apD_nat (ap10_path_forall _ _ _) _)) _
    (sji0:=?[X3]) (sji1:=?X3) (sj0i:=?[Y3]) (sj1i:=?Y3) (pj11:=1)).
  (* 4. Reducing Circle_ind on loop *)
  nrefine (cu_concat_lr (cu_G11 (ap _ (Circle_ind_beta_loop _ _ _))) _
    (sji0:=?[X4]) (sji1:=?X4) (sj0i:=?[Y4]) (sj1i:=?Y4) (pj11:=1)).
  (* 5. collapsing equivalence *)
  nrefine (cu_concat_lr (cu_G11 (eisretr _ _)) _
    (sji0:=?[X5]) (sji1:=?X5) (sj0i:=?[Y5]) (sj1i:=?Y5) (pj11:=1)).
  (* 6. filling the cube *)
  apply c2t_square_and_cube.2.
Defined. (* data: the cube is used in both homotopies *)

(** * 3. The equivalence *)

Local Open Scope path_scope.
Local Open Scope cube_scope.

(** We now prove that t2c is a section of c2t *)
Definition t2c2t `{Funext} : c2t o t2c == idmap.
Proof.
  (* We start with Torus induction *)
  nrefine (Torus_ind _ 1 _ _ _).
  (* Our DPathSquare is really just a cube *)
  apply cu_ds^-1.
  (* We pretend that our sides have sq_dpath o sq_dpath^-1
    and get rid of them *)
  refine (cu_GGGGcc (eisretr _ _)^ (eisretr _ _)^
    (eisretr _ _)^ (eisretr _ _)^ _).
  (* Apply a symmetry to get the faces on the right side *)
  apply cu_rot_tb_fb.
  (* Clean up other faces *)
  refine (cu_ccGGGG (eisretr _ _)^ (eisretr _ _)^
    (eisretr _ _)^ (eisretr _ _)^ _).
  (* Now we finish the proof with the following composition of cubes *)
  exact ((sq_ap_compose t2c c2t surf)
    @lr (cu_ap c2t (Torus_rec_beta_surf _ _ _ _ _ ))
    @lr (sq_ap_uncurry _ _ _)
    @lr (pr2 (pr2 c2t'_beta))
    @lr (cu_flip_lr (sq_ap_idmap _))).
Defined. (* data: a homotopy of the equivalence *)


Local Notation apcs := (ap_compose_sq _ _ _).

Definition sq_ap011_compose {A B C D : Type} (f : A -> B -> C) (g : C -> D)
  {a a' : A} (p : a = a') {b b' : B} (q : b = b')
  : PathCube (sq_ap011 (fun x y => g (f x y)) p q) (sq_ap g (sq_ap011 f p q))
      apcs apcs apcs apcs.
Proof.
  by destruct p, q.
Defined. (* data: a cube used in [c2t2c] *)

(** We now prove t2c is a retraction of c2t *)
Definition c2t2c `{Funext} : t2c o c2t == idmap.
Proof.
  napply prod_ind.
  (* Start with double circle induction *)
  snrefine (Circle_ind _ (Circle_ind _ 1 _) _).
  (* Change the second loop case into a square and shelve *)
  1: apply sq_dp^-1, sq_tr^-1; shelve.
  (* Take the forall out of the DPath *)
  apply dp_forall_domain.
  intro x; apply sq_dp^-1; revert x.
  snrefine (Circle_ind _ _ _).
  1: apply sq_tr^-1; shelve.
  apply dp_cu.
  nrefine (cu_ccGGcc _ _ _).
  1,2: exact (ap sq_dp (Circle_ind_beta_loop _ _ _)
    @ eisretr _ _)^.
  apply cu_rot_tb_fb.
  nrefine (cu_ccGGGG _ _ _ _ _).
  1,2,3,4: exact (eisretr _ _)^.
  exact ((sq_ap011_compose c2t' t2c loop loop)
    @lr (cu_ap t2c (c2t'_beta.2.2))
    @lr (Torus_rec_beta_surf _ _ _ _ _)
    @lr (cu_flip_lr (sq_ap_idmap _))
    @lr (sq_ap_uncurry _ _ _)).
Defined. (* data: a homotopy of the equivalence *)

Definition equiv_torus_prod_Circle `{Funext} : Torus <~> Circle * Circle
  := equiv_adjointify t2c c2t c2t2c t2c2t.

Example equiv_torus_prod_Circle_tbase `{Funext}
  : equiv_torus_prod_Circle tbase = (base, base) := idpath.
