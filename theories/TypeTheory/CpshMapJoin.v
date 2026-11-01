(** Joining maps of types over a disjunction. Over the restriction
    [y c, S ∨ S'] of a cube to the union of two sieves, a map [T → Y]
    is given by a map on [y c, S] and a map on [y c, S'] (each between
    the restrictions of [T] and [Y]) that have the same values where
    both sieves hold. The join takes the first map where [S] holds and
    the second elsewhere; its naturality, at an arrow from a point
    where [S] fails to one where it holds, is the agreement. Values in
    different fibres are compared as pairs of a code and an element
    ([KanPiApp.elv]), so the transports between the points of [y c, S]
    and [y c, S ∨ S'] over the same map are invisible.

    Original over KanJoin and UnivCompType. The join of maps on
    [φ ∨ ψ] from maps on [φ] and on [ψ] that agree on [φ ∧ ψ] is used,
    without being stated, by Angiuli, Brunerie, Coquand, Harper, Hou
    and Licata, "Syntax and models of Cartesian cubical type theory",
    MSCS 31(4) (2021), section 2.12, page 450, where the composite in
    the universe glues [λx.coe] on [α] and [λx.x] on [r = r'].

    Contents:
    1. Values along paths
    2. The join
    3. Naturality

    Layer: TypeTheory.
    Dependencies: UnivCompType, UnivPartial, KanJoin, KanPiApp,
    PresheafPartialMap, PresheafCofType, PresheafTypes, CubeSieve,
    CartesianCube; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, Yoneda; Hierarchy Lattice; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Lattice.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve PresheafTypes PresheafCwF
  PresheafCofType KanPiApp KanJoin PresheafPartialMap UnivPartial UnivCompType.

Section CpshMapJoin.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation Restr := (psh_restrict U0 El0 cofc El_cofc).
  Local Notation cof_point := (cof_point U0 El0 cofc El_cofc).
  Local Notation cof_holds := (cof_holds U0 El0 cofc El_cofc).
  Local Notation restr_mono := (restr_mono U0 El0 cofc El_cofc).
  Local Notation elv := (elv (U := U0) (El := El0)).

  #[local] Instance ishprop_El0_cofc (b : Bool) : IsHProp (El0 (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. Values along paths *)

  Lemma elv_transport_ty {D : PreCategory} {X X' : CodePsh U0 El0 D} (e : X = X') (a : D)
    (u : El0 (cpsh_ob X a)) : elv (transport (fun Z => El0 (cpsh_ob Z a)) e u) = elv u.
  Proof. exact (elv_transport (fun Z => cpsh_ob Z a) e u). Qed.

  (** The action of a type along maps with the same arrow, between
      equal points ([KanPiApp.elv_cpsh_mor] with the arrow named). *)
  Lemma elv_cpsh_mor_at {Θ : Psh} (X : CodePsh U0 El0 (elements Θ)) {m k : opposite cart_cube}
    {z z' : Θ m} {v v' : Θ k} (P : z = z') (Q : v = v') (g : hom m k)
    (e : fmor Θ g z = v) (e' : fmor Θ g z' = v')
    {u : El0 (cpsh_ob X (m; z))} {u' : El0 (cpsh_ob X (m; z'))} (eu : elv u = elv u')
    : elv (cpsh_mor X (a := (m; z)) (b := (k; v)) (g; e) u)
      = elv (cpsh_mor X (a := (m; z')) (b := (k; v')) (g; e') u').
  Proof. exact (elv_cpsh_mor X P Q (g; e) (g; e') idpath eu). Qed.

  (** [f] at [b], read at [a] along [P : a = b]. *)
  Definition tr_map {D : PreCategory} (X Y : CodePsh U0 El0 D) {a b : D} (P : a = b)
    (f : El0 (cpsh_ob X b) -> El0 (cpsh_ob Y b)) (u : El0 (cpsh_ob X a)) : El0 (cpsh_ob Y a)
    := transport (fun d => El0 (cpsh_ob Y d)) P^ (f (transport (fun d => El0 (cpsh_ob X d)) P u)).

  Example tr_map_idpath {D : PreCategory} (X Y : CodePsh U0 El0 D) {a : D}
    (f : El0 (cpsh_ob X a) -> El0 (cpsh_ob Y a)) (u : El0 (cpsh_ob X a))
    : tr_map X Y idpath f u = f u := idpath.

  Lemma elv_tr_map {D : PreCategory} (X Y : CodePsh U0 El0 D) {a b : D} (P : a = b)
    (f : El0 (cpsh_ob X b) -> El0 (cpsh_ob Y b)) (u : El0 (cpsh_ob X a))
    : elv (tr_map X Y P f u) = elv (f (transport (fun d => El0 (cpsh_ob X d)) P u)).
  Proof. exact (elv_transport (cpsh_ob Y) P^ _). Qed.

  (** A map carried along paths of its two types. *)
  Definition cpshmap_transport {D : PreCategory} {X X' Y Y' : CodePsh U0 El0 D} (eX : X = X')
    (eY : Y = Y') (w : CpshMap U0 El0 X Y) : CpshMap U0 El0 X' Y'
    := transport (fun Z => CpshMap U0 El0 Z Y') eX
         (transport (fun Z => CpshMap U0 El0 X Z) eY w).

  Example cpshmap_transport_idpath {D : PreCategory} {X Y : CodePsh U0 El0 D}
    (w : CpshMap U0 El0 X Y) : cpshmap_transport idpath idpath w = w := idpath.

  Lemma elv_cpshmap_transport {D : PreCategory} {X X' Y Y' : CodePsh U0 El0 D} (eX : X = X')
    (eY : Y = Y') (w : CpshMap U0 El0 X Y) (a : D) (u : El0 (cpsh_ob X' a))
    (u' : El0 (cpsh_ob X a)) (eu : elv u = elv u')
    : elv ((cpshmap_transport eX eY w).1 a u) = elv (w.1 a u').
  Proof. destruct eX, eY. destruct (elv_inj eu). reflexivity. Qed.

  (** * 2. The join *)

  Context {c : cart_cube} {S S' : DSieve c}.

  Local Notation Θ := (Restr (y c) (ds_cof (ds_or S S'))).
  Local Notation in_l := (fun (m : cart_cube) (f : hom m c) (p : ds_holds S f)
                           => snd (ds_holds_or S S' f) (inl p)).
  Local Notation in_r := (fun (m : cart_cube) (f : hom m c) (p : ds_holds S' f)
                           => snd (ds_holds_or S S' f) (inr p)).
  (** The inclusions of [y c, S] and [y c, S'] into [y c, S ∨ S']. *)
  Definition restr_l : NatTrans (Restr (y c) (ds_cof S)) Θ := restr_mono in_l.

  Definition restr_r : NatTrans (Restr (y c) (ds_cof S')) Θ := restr_mono in_r.

  Example restr_l_map (m : cart_cube) (z : Restr (y c) (ds_cof S) m) : (restr_l m z).1 = z.1
    := idpath.

  Example restr_r_map (m : cart_cube) (z : Restr (y c) (ds_cof S') m) : (restr_r m z).1 = z.1
    := idpath.

  Local Notation sub_l X := (psh_ty_mor U0 El0 cart_cube restr_l X).
  Local Notation sub_r X := (psh_ty_mor U0 El0 cart_cube restr_r X).

  (** [z] as the point [z ∨] of [y c, S ∨ S'] read from [y c, S]. *)
  Definition pt_l {m : opposite cart_cube} (z : Θ m) (p : ds_holds S z.1)
    : ((m; z) : elements Θ) = (m; restr_l m (cof_point S z.1 p))
    := ap (fun z0 => (m; z0)) (path_sigma_hprop z (restr_l m (cof_point S z.1 p)) idpath).

  Definition pt_r {m : opposite cart_cube} (z : Θ m) (p : ds_holds S' z.1)
    : ((m; z) : elements Θ) = (m; restr_r m (cof_point S' z.1 p))
    := ap (fun z0 => (m; z0)) (path_sigma_hprop z (restr_r m (cof_point S' z.1 p)) idpath).

  (** [w1] and [w2] have the same values where both [S] and [S'] hold. *)
  Definition MapsAgree {T Y : CodePsh U0 El0 (elements Θ)} (w1 : CpshMap U0 El0 (sub_l T) (sub_l Y))
    (w2 : CpshMap U0 El0 (sub_r T) (sub_r Y)) : Type
    := forall (m : opposite cart_cube) (f : hom m c) (p : ds_holds S f) (p' : ds_holds S' f)
         (u : El0 (cpsh_ob (sub_l T) (m; cof_point S f p)))
         (u' : El0 (cpsh_ob (sub_r T) (m; cof_point S' f p'))),
       elv u = elv u' -> elv (w1.1 (m; cof_point S f p) u) = elv (w2.1 (m; cof_point S' f p') u').

  (** [w1] where [S] holds, else [w2]. *)
  Definition join_at {T Y : CodePsh U0 El0 (elements Θ)} (w1 : CpshMap U0 El0 (sub_l T) (sub_l Y))
    (w2 : CpshMap U0 El0 (sub_r T) (sub_r Y)) (a : elements Θ)
    : El0 (cpsh_ob T a) -> El0 (cpsh_ob Y a)
    := match orb_case _ _ (cof_holds _ a.2) with
       | inl p => tr_map T Y (pt_l a.2 p) (w1.1 (a.1; cof_point S a.2.1 p))
       | inr p => tr_map T Y (pt_r a.2 p) (w2.1 (a.1; cof_point S' a.2.1 p))
       end.

  Example join_at_unfold {T Y : CodePsh U0 El0 (elements Θ)}
    (w1 : CpshMap U0 El0 (sub_l T) (sub_l Y)) (w2 : CpshMap U0 El0 (sub_r T) (sub_r Y))
    (a : elements Θ) (p : ds_holds S a.2.1) (u : El0 (cpsh_ob T a))
    (e : orb_case _ _ (cof_holds _ a.2) = inl p)
    : join_at w1 w2 a u = tr_map T Y (pt_l a.2 p) (w1.1 (a.1; cof_point S a.2.1 p)) u.
  Proof.
    unfold join_at. exact (ap (fun oc => match oc with
                                        | inl p => tr_map T Y (pt_l a.2 p) (w1.1 (a.1; cof_point S a.2.1 p))
                                        | inr p => tr_map T Y (pt_r a.2 p) (w2.1 (a.1; cof_point S' a.2.1 p))
                                        end u) e).
  Qed.

  Lemma elv_join_l {T Y : CodePsh U0 El0 (elements Θ)} (w1 : CpshMap U0 El0 (sub_l T) (sub_l Y))
    (w2 : CpshMap U0 El0 (sub_r T) (sub_r Y)) (ag : MapsAgree w1 w2)
    (a : elements Θ) (u : El0 (cpsh_ob T a)) (p : ds_holds S a.2.1)
    (u' : El0 (cpsh_ob (sub_l T) (a.1; cof_point S a.2.1 p))) (eu : elv u = elv u')
    : elv (join_at w1 w2 a u) = elv (w1.1 (a.1; cof_point S a.2.1 p) u').
  Proof.
    unfold join_at. destruct (orb_case _ _ (cof_holds _ a.2)) as [p0|p0];
      refine (elv_tr_map _ _ _ _ _ @ _).
    - refine (elv_cpshmap U0 El0 w1 (ap (fun q => (a.1; cof_point S a.2.1 q)) (path_ishprop p0 p)) _).
      exact (elv_transport (cpsh_ob T) _ _ @ eu).
    - refine (ag _ _ p p0 u' _ _)^. exact (eu^ @ (elv_transport (cpsh_ob T) _ _)^).
  Qed.

  Lemma elv_join_r {T Y : CodePsh U0 El0 (elements Θ)} (w1 : CpshMap U0 El0 (sub_l T) (sub_l Y))
    (w2 : CpshMap U0 El0 (sub_r T) (sub_r Y)) (ag : MapsAgree w1 w2)
    (a : elements Θ) (u : El0 (cpsh_ob T a)) (p : ds_holds S' a.2.1)
    (u' : El0 (cpsh_ob (sub_r T) (a.1; cof_point S' a.2.1 p))) (eu : elv u = elv u')
    : elv (join_at w1 w2 a u) = elv (w2.1 (a.1; cof_point S' a.2.1 p) u').
  Proof.
    unfold join_at. destruct (orb_case _ _ (cof_holds _ a.2)) as [p0|p0];
      refine (elv_tr_map _ _ _ _ _ @ _).
    - exact (ag _ _ p0 p _ u' (elv_transport (cpsh_ob T) _ _ @ eu)).
    - refine (elv_cpshmap U0 El0 w2 (ap (fun q => (a.1; cof_point S' a.2.1 q)) (path_ishprop p0 p)) _).
      exact (elv_transport (cpsh_ob T) _ _ @ eu).
  Qed.

  (** * 3. Naturality *)

  Local Notation RS := (Restr (y c) (ds_cof S)).
  Local Notation RS' := (Restr (y c) (ds_cof S')).

  (** Where [S] holds at a point, it holds along an arrow from it. *)
  Lemma holds_mor {R : DSieve c} {m k : opposite cart_cube} {z : Θ m} {v : Θ k} (g : hom m k)
    (e : fmor Θ g z = v) (p : ds_holds R z.1) : ds_holds R v.1.
  Proof.
    exact (transport (fun h => ds_holds R h) (ap pr1 e)
             (cof_holds R (fmor (Restr (y c) (ds_cof R)) g (cof_point R z.1 p)))).
  Qed.

  Lemma join_natural {T Y : CodePsh U0 El0 (elements Θ)} (w1 : CpshMap U0 El0 (sub_l T) (sub_l Y))
    (w2 : CpshMap U0 El0 (sub_r T) (sub_r Y)) (ag : MapsAgree w1 w2)
    (a b : elements Θ) (f : hom a b) (u : El0 (cpsh_ob T a))
    : join_at w1 w2 b (cpsh_mor T f u) = cpsh_mor Y f (join_at w1 w2 a u).
  Proof.
    destruct a as [m z], b as [k v], f as [g e]. apply elv_inj.
    destruct (orb_case _ _ (cof_holds _ z)) as [p|p].
    - pose (p' := holds_mor g e p).
      pose (fS := exist (fun g0 : hom m k => fmor RS g0 (cof_point S z.1 p) = cof_point S v.1 p')
                    g (path_sigma_hprop (fmor RS g (cof_point S z.1 p)) (cof_point S v.1 p')
                         (ap pr1 e))
                  : hom (A := elements RS) (m; cof_point S z.1 p) (k; cof_point S v.1 p')).
      pose (uS := transport (fun d => El0 (cpsh_ob T d)) (pt_l z p) u).
      refine (elv_join_l w1 w2 ag (k; v) _ p' (cpsh_mor (sub_l T) fS uS) _ @ _).
      { refine (elv_cpsh_mor_at T (path_sigma_hprop z (restr_l m (cof_point S z.1 p)) idpath)
                  (path_sigma_hprop v (restr_l k (cof_point S v.1 p')) idpath) g e _
                  (elv_transport (cpsh_ob T) (pt_l z p) u)^ @ _).
        reflexivity. }
      refine (ap elv (w1.2 _ _ fS uS) @ _).
      refine (_ @ (elv_cpsh_mor_at Y (path_sigma_hprop z (restr_l m (cof_point S z.1 p)) idpath)
                     (path_sigma_hprop v (restr_l k (cof_point S v.1 p')) idpath) g e _
                     (elv_join_l w1 w2 ag (m; z) u p uS (elv_transport (cpsh_ob T) _ _)^))^).
      exact (ap elv (idpath (cpsh_mor Y (fmor (elements_on_nattrans restr_l) fS)
                               (w1.1 (m; cof_point S z.1 p) uS)))).
    - pose (p' := holds_mor g e p).
      pose (fS := exist (fun g0 : hom m k => fmor RS' g0 (cof_point S' z.1 p) = cof_point S' v.1 p')
                    g (path_sigma_hprop (fmor RS' g (cof_point S' z.1 p)) (cof_point S' v.1 p')
                         (ap pr1 e))
                  : hom (A := elements RS') (m; cof_point S' z.1 p) (k; cof_point S' v.1 p')).
      pose (uS := transport (fun d => El0 (cpsh_ob T d)) (pt_r z p) u).
      refine (elv_join_r w1 w2 ag (k; v) _ p' (cpsh_mor (sub_r T) fS uS) _ @ _).
      { refine (elv_cpsh_mor_at T (path_sigma_hprop z (restr_r m (cof_point S' z.1 p)) idpath)
                  (path_sigma_hprop v (restr_r k (cof_point S' v.1 p')) idpath) g e _
                  (elv_transport (cpsh_ob T) (pt_r z p) u)^ @ _).
        reflexivity. }
      refine (ap elv (w2.2 _ _ fS uS) @ _).
      refine (_ @ (elv_cpsh_mor_at Y (path_sigma_hprop z (restr_r m (cof_point S' z.1 p)) idpath)
                     (path_sigma_hprop v (restr_r k (cof_point S' v.1 p')) idpath) g e _
                     (elv_join_r w1 w2 ag (m; z) u p uS (elv_transport (cpsh_ob T) _ _)^))^).
      exact (ap elv (idpath (cpsh_mor Y (fmor (elements_on_nattrans restr_r) fS)
                               (w2.1 (m; cof_point S' z.1 p) uS)))).
  Qed.

  (** The join, a map [T → Y] over [y c, S ∨ S']. *)
  Definition cpshmap_join {T Y : CodePsh U0 El0 (elements Θ)}
    (w1 : CpshMap U0 El0 (sub_l T) (sub_l Y)) (w2 : CpshMap U0 El0 (sub_r T) (sub_r Y))
    (ag : MapsAgree w1 w2) : CpshMap U0 El0 T Y
    := (join_at w1 w2; join_natural w1 w2 ag).

  Example cpshmap_join_value {T Y : CodePsh U0 El0 (elements Θ)}
    (w1 : CpshMap U0 El0 (sub_l T) (sub_l Y)) (w2 : CpshMap U0 El0 (sub_r T) (sub_r Y))
    (ag : MapsAgree w1 w2) (a : elements Θ) (u : El0 (cpsh_ob T a))
    : (cpshmap_join w1 w2 ag).1 a u = join_at w1 w2 a u := idpath.

End CpshMapJoin.
