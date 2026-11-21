(** Cofibers of maps. The cofiber of [f : X -> Y] is the kernel's
    pushout of the span [Y <- X -> 1]: [Y] with the image of [f]
    contracted to the point [cf_apex f], each [x : X] giving the path
    [cfglue f x] from [cofib f (f x)] to it. A map out of the cofiber is
    a map [g : Y -> Z] with a null homotopy of [g ∘ f]
    ([equiv_cofiber_rec]). The cofiber of an equivalence is contractible
    ([contr_cofiber_isequiv]); the converse fails, an acyclic type's map
    to [Unit] having a contractible cofiber. The cofiber of the
    inclusion of a point [b : B] is [B] ([equiv_cofiber_point]).

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.cofibers-of-maps ([cofiber],
    [equiv-up-cofiber], [is-contr-cofiber-is-equiv],
    [compute-cofiber-point]); Fredrik Bakke, Egbert Rijke and the
    agda-unimath contributors. Here the cofiber is the kernel's
    [Pushout] and its universal property the kernel's
    [equiv_Pushout_rec]; the names [Cofiber], [cofib], [cf_apex],
    [cfglue], [cofiber_rec] and [cofiber_ind] are those of Coq-HoTT's
    Homotopy/Cofiber (pin fd312335), outside the closed core, whose
    re-proof (section 32 of the concept map) continues in
    SyntheticHomotopy/CofiberConnectivity.

    Contents:
    1. The cofiber, its points and its glue
    2. Recursion and induction
    3. The universal property
    4. The cofiber of an equivalence and of a point

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.cofibers-of-maps (`cofiber`, `equiv-up-cofiber`,
    `dependent-cogap-cofiber`, `is-contr-cofiber-is-equiv`,
    `compute-cofiber-point`); commit 75518656f287c203b41cb7f71df46e02b987a084;
    146 upstream lines; reproved.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Colimits.Pushout Homotopy.NullHomotopy.

(** * 1. The cofiber, its points and its glue *)

Definition Cofiber {X Y : Type} (f : X -> Y) : Type := Pushout f (const_tt X).

Definition cofib {X Y : Type} (f : X -> Y) : Y -> Cofiber f := pushl.

Definition cf_apex {X Y : Type} (f : X -> Y) : Cofiber f := pushr tt.

Definition cfglue {X Y : Type} (f : X -> Y) (x : X) : cofib f (f x) = cf_apex f := pglue x.

(** The cofiber is pointed at its apex. *)
Definition pCofiber {X Y : Type} (f : X -> Y) : pType := Build_pType (Cofiber f) (cf_apex f).

(** * 2. Recursion and induction *)

(** A map out of the cofiber is a map [g] out of [Y] with [g ∘ f] constant. *)
Definition cofiber_rec {X Y Z : Type} (f : X -> Y) (g : Y -> Z) (null : NullHomotopy (g o f))
  : Cofiber f -> Z
  := Pushout_rec Z g (fun _ => null.1) null.2.

Example cofiber_rec_cofib {X Y Z : Type} (f : X -> Y) (g : Y -> Z) (null : NullHomotopy (g o f))
  (y : Y) : cofiber_rec f g null (cofib f y) = g y
  := idpath.

Example cofiber_rec_apex {X Y Z : Type} (f : X -> Y) (g : Y -> Z) (null : NullHomotopy (g o f))
  : cofiber_rec f g null (cf_apex f) = null.1
  := idpath.

Definition cofiber_rec_beta_cfglue {X Y Z : Type} (f : X -> Y) (g : Y -> Z)
  (null : NullHomotopy (g o f)) (x : X)
  : ap (cofiber_rec f g null) (cfglue f x) = null.2 x
  := Pushout_rec_beta_pglue Z g (fun _ => null.1) null.2 x.

Definition cofiber_ind {X Y : Type} (f : X -> Y) (P : Cofiber f -> Type)
  (g : forall y, P (cofib f y))
  (null : {b : P (cf_apex f) & forall x, transport P (cfglue f x) (g (f x)) = b})
  : forall c, P c
  := Pushout_ind P g (fun u => match u with tt => null.1 end) null.2.

Example cofiber_ind_cofib {X Y : Type} (f : X -> Y) (P : Cofiber f -> Type)
  (g : forall y, P (cofib f y))
  (null : {b : P (cf_apex f) & forall x, transport P (cfglue f x) (g (f x)) = b}) (y : Y)
  : cofiber_ind f P g null (cofib f y) = g y
  := idpath.

Definition cofiber_ind_beta_cfglue {X Y : Type} (f : X -> Y) (P : Cofiber f -> Type)
  (g : forall y, P (cofib f y))
  (null : {b : P (cf_apex f) & forall x, transport P (cfglue f x) (g (f x)) = b}) (x : X)
  : apD (cofiber_ind f P g null) (cfglue f x) = null.2 x
  := Pushout_ind_beta_pglue P g _ null.2 x.

(** * 3. The universal property *)

(** A map out of the cofiber is the same as its restriction to [Y] with
    the null homotopy it carries. *)
Definition cofiber_unrec {X Y Z : Type} (f : X -> Y) (h : Cofiber f -> Z)
  : {g : Y -> Z & NullHomotopy (g o f)}
  := (h o cofib f; (h (cf_apex f); fun x => ap h (cfglue f x))).

(** [cofiber_rec] undoes [cofiber_unrec], pointwise. *)
Definition cofiber_rec_unrec {X Y Z : Type} (f : X -> Y) (h : Cofiber f -> Z)
  : cofiber_rec f (cofiber_unrec f h).1 (cofiber_unrec f h).2 == h.
Proof.
  srapply (Pushout_ind _ (fun _ => idpath) (fun u => match u with tt => idpath end)).
  intro x. cbn. rewrite transport_paths_FlFr, concat_p1, Pushout_rec_beta_pglue.
  apply concat_Vp.
Qed.

Definition equiv_cofiber_rec `{Funext} {X Y Z : Type} (f : X -> Y)
  : {g : Y -> Z & NullHomotopy (g o f)} <~> (Cofiber f -> Z).
Proof.
  srapply (equiv_adjointify (fun gn => cofiber_rec f gn.1 gn.2) (cofiber_unrec f)).
  - intro h. apply path_forall. exact (cofiber_rec_unrec f h).
  - intros [g [z n]]. unfold cofiber_unrec. cbn.
    apply (ap (fun n' => (g; (z; n')))). apply path_forall. intro x.
    exact (cofiber_rec_beta_cfglue f g (z; n) x).
Defined. (* computes: [equiv_cofiber_rec_cofib], [equiv_cofiber_rec_inverse] *)

Example equiv_cofiber_rec_cofib `{Funext} {X Y Z : Type} (f : X -> Y) (g : Y -> Z)
  (null : NullHomotopy (g o f)) (y : Y)
  : equiv_cofiber_rec f (g; null) (cofib f y) = g y
  := idpath.

Example equiv_cofiber_rec_inverse `{Funext} {X Y Z : Type} (f : X -> Y) (h : Cofiber f -> Z)
  : (equiv_cofiber_rec f)^-1 h = cofiber_unrec f h
  := idpath.

(** * 4. The cofiber of an equivalence and of a point *)

(** The apex of the cofiber of an equivalence is an equivalence from [Unit],
    by the kernel's [isequiv_pushout_isequiv]. *)
Instance contr_cofiber_isequiv {X Y : Type} (f : X -> Y) `{IsEquiv _ _ f}
  : Contr (Cofiber f)
  := contr_equiv Unit (Build_Equiv _ _ (pushr' f (const_tt X)) _).

(** The cofiber of the inclusion of a point is the type, by [cofib]. *)
Definition equiv_cofiber_point {B : Type} (b : B) : B <~> Cofiber (fun _ : Unit => b)
  := Build_Equiv _ _ (pushl' (fun _ : Unit => b) (const_tt Unit)) _.

Example equiv_cofiber_point_apply {B : Type} (b b' : B)
  : equiv_cofiber_point b b' = cofib (fun _ : Unit => b) b'
  := idpath.

(** The apex of the cofiber of a point is the point itself. *)
Definition cofiber_point_apex {B : Type} (b : B)
  : (equiv_cofiber_point b)^-1 (cf_apex (fun _ : Unit => b)) = b
  := idpath.
