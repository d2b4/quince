(** Paths between recursion data of the triple join. A path
    [TriJoinRecPath f g] gives paths between the three point maps,
    squares over the three path maps and a prism over the triangles;
    the unbundled data [TriJoinRecData'] and paths [TriJoinRecPath']
    treat the common case where the point maps agree definitionally,
    and the tactic [bundle_trijoinrecpath] passes from one to the
    other. With them, [trijoin_rec_inv] is split surjective
    ([trijoin_rec_beta]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.TriJoin (lines 258-394); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's definitions and proofs.

    Contents:
    1. Prisms and paths of recursion data
    2. Bundling and the beta rule

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.TriJoin (lines 258–394:
    prism, prism_id, TriJoinRecPath, TriJoinRecData', TriJoinRecPath',
    bundling, trijoin_rec_beta); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 119 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import TriJoinRec.

Local Open Scope path_scope.

(** * 1. Prisms and paths of recursion data *)

(** The type of fillers for a triangular prism with five 2d faces
    [abc], [abc'], [k12], [k13], [k23]. *)
Definition prism {P : Type}
  {a b c : P} {ab : a = b} {ac : a = c} {bc : b = c} (abc : ab @ bc = ac)
  {a' b' c' : P} {ab' : a' = b'} {ac' : a' = c'} {bc' : b' = c'}
  (abc' : ab' @ bc' = ac')
  {k1 : a = a'} {k2 : b = b'} {k3 : c = c'}
  (k12 : ab @ k2 = k1 @ ab') (k13 : ac @ k3 = k1 @ ac')
  (k23 : bc @ k3 = k2 @ bc')
  := concat_p_pp _ _ _ @ whiskerR abc k3 @ k13
    = whiskerL ab k23
    @ concat_p_pp _ _ _ @ whiskerR k12 bc'
    @ concat_pp_p _ _ _ @ whiskerL k1 abc'.

(** The "identity" filler is slightly non-trivial, because the fillers
    for the squares, e.g. [ab @ 1 = 1 @ ab], must be non-trivial. *)
Definition prism_id {P : Type}
  {a b c : P} {ab : a = b} {ac : a = c} {bc : b = c} (abc : ab @ bc = ac)
  : prism abc abc (equiv_p1_1q idpath) (equiv_p1_1q idpath)
      (equiv_p1_1q idpath).
Proof.
  induction ab, bc, abc; simpl.
  reflexivity.
Defined. (* computes: [prism_ind] returns its datum at it *)

(** At the trivial triangle the identity prism is reflexivity. *)
Example prism_id_1 {P : Type} (a : P)
  : prism_id (concat_1p (idpath a)) = idpath
  := idpath.

(** The paths between elements of [TriJoinRecData A B C P]. Under
    [Funext], this type will be equivalent to the identity type. But
    without [Funext], this definition will be more useful. *)
Record TriJoinRecPath {A B C P : Type} {f g : TriJoinRecData A B C P} := {
    h1 : forall a, j1 f a = j1 g a;
    h2 : forall b, j2 f b = j2 g b;
    h3 : forall c, j3 f c = j3 g c;
    h12 : forall a b, j12 f a b @ h2 b = h1 a @ j12 g a b;
    h13 : forall a c, j13 f a c @ h3 c = h1 a @ j13 g a c;
    h23 : forall b c, j23 f b c @ h3 c = h2 b @ j23 g b c;
    h123 : forall a b c,
      prism (j123 f a b c) (j123 g a b c) (h12 a b) (h13 a c) (h23 b c);
  }.

Arguments TriJoinRecPath {A B C P} f g.

(** We also define data for [trijoin_rec] that unbundles the first three
    components. This lets us talk about paths between two such when the
    first three components are definitionally equal. This is a common
    special case, and this set-up greatly simplifies a lot of path
    algebra in later proofs. *)
Record TriJoinRecData' {A B C P : Type} {j1' : A -> P} {j2' : B -> P}
  {j3' : C -> P} := {
    j12' : forall a b, j1' a = j2' b;
    j13' : forall a c, j1' a = j3' c;
    j23' : forall b c, j2' b = j3' c;
    j123' : forall a b c, j12' a b @ j23' b c = j13' a c;
  }.

Arguments TriJoinRecData' {A B C P} j1' j2' j3'.
Arguments Build_TriJoinRecData' {A B C P}%_type_scope
  (j1' j2' j3' j12' j13' j23' j123')%_function_scope.

Definition prism' {P : Type} {a b c : P}
  {ab : a = b} {ac : a = c} {bc : b = c} (abc : ab @ bc = ac)
  {ab' : a = b} {ac' : a = c} {bc' : b = c} (abc' : ab' @ bc' = ac')
  (k12 : ab = ab') (k13 : ac = ac') (k23 : bc = bc')
  := abc @ k13 = (k12 @@ k23) @ abc'.

Record TriJoinRecPath' {A B C P : Type} {j1' : A -> P} {j2' : B -> P}
  {j3' : C -> P} {f g : TriJoinRecData' j1' j2' j3'} := {
    h12' : forall a b, j12' f a b = j12' g a b;
    h13' : forall a c, j13' f a c = j13' g a c;
    h23' : forall b c, j23' f b c = j23' g b c;
    h123' : forall a b c,
      prism' (j123' f a b c) (j123' g a b c) (h12' a b) (h13' a c) (h23' b c);
  }.

Arguments TriJoinRecPath' {A B C P} {j1' j2' j3'} f g.

(** * 2. Bundling and the beta rule *)

(** We can bundle and unbundle these types of data. For unbundling, we
    just handle [TriJoinRecData] for now. *)

Definition bundle_trijoinrecdata {A B C P : Type} {j1' : A -> P}
  {j2' : B -> P} {j3' : C -> P}
  (f : TriJoinRecData' j1' j2' j3')
  : TriJoinRecData A B C P
  := Build_TriJoinRecData j1' j2' j3' (j12' f) (j13' f) (j23' f) (j123' f).

Definition unbundle_trijoinrecdata {A B C P : Type}
  (f : TriJoinRecData A B C P)
  : TriJoinRecData' (j1 f) (j2 f) (j3 f)
  := Build_TriJoinRecData' (j1 f) (j2 f) (j3 f) (j12 f) (j13 f) (j23 f)
       (j123 f).

(** Unbundling and bundling again gives back the data, judgmentally. *)
Example bundle_unbundle_trijoinrecdata {A B C P : Type}
  (f : TriJoinRecData A B C P)
  : bundle_trijoinrecdata (unbundle_trijoinrecdata f) = f
  := idpath.

(** The proof by induction that is easily available to us here is what
    saves work in more complicated contexts. *)
Definition bundle_prism {P : Type} {a b c : P}
  {ab : a = b} {ac : a = c} {bc : b = c} (abc : ab @ bc = ac)
  {ab' : a = b} {ac' : a = c} {bc' : b = c} (abc' : ab' @ bc' = ac')
  (k12 : ab = ab') (k13 : ac = ac') (k23 : bc = bc')
  (k123 : prism' abc abc' k12 k13 k23)
  : prism abc abc' (equiv_p1_1q k12) (equiv_p1_1q k13) (equiv_p1_1q k23).
Proof.
  induction ab.
  induction bc.
  induction abc.
  induction k12.
  induction k23.
  induction k13.
  unfold prism' in k123.
  induction (moveR_Vp _ _ _ k123); clear k123.
  simpl.
  reflexivity.
Defined. (* data: a prism filler, a component of later paths of data *)

Definition bundle_trijoinrecpath {A B C P : Type} {j1' : A -> P}
  {j2' : B -> P} {j3' : C -> P}
  {f g : TriJoinRecData' j1' j2' j3'} (h : TriJoinRecPath' f g)
  : TriJoinRecPath (bundle_trijoinrecdata f) (bundle_trijoinrecdata g).
Proof.
  snapply Build_TriJoinRecPath.
  1, 2, 3: reflexivity.
  1, 2, 3: intros; apply equiv_p1_1q.
  - apply (h12' h).
  - apply (h13' h).
  - apply (h23' h).
  - cbn beta zeta.
    intros a b c.
    apply bundle_prism, (h123' h).
Defined. (* computes: its components are read off *)

Example bundle_trijoinrecpath_h1 {A B C P : Type} {j1' : A -> P}
  {j2' : B -> P} {j3' : C -> P}
  {f g : TriJoinRecData' j1' j2' j3'} (h : TriJoinRecPath' f g) (a : A)
  : h1 (bundle_trijoinrecpath h) a = idpath
  := idpath.

(** A tactic that helps us apply the previous result. *)
Ltac bundle_trijoinrecpath :=
  hnf;
  match goal with |- TriJoinRecPath ?F ?G =>
    refine (bundle_trijoinrecpath (f:=unbundle_trijoinrecdata F)
                                  (g:=unbundle_trijoinrecdata G) _) end;
  snapply Build_TriJoinRecPath'.

(** Using these paths, we can restate the beta rule for [trijoin_rec].
    The statement using [TriJoinRecPath'] typechecks only because
    [trijoin_rec] computes definitionally on the path constructors. *)
Definition trijoin_rec_beta' {A B C P : Type} (f : TriJoinRecData A B C P)
  : TriJoinRecPath' (unbundle_trijoinrecdata (trijoin_rec_inv (trijoin_rec f)))
                    (unbundle_trijoinrecdata f).
Proof.
  snapply Build_TriJoinRecPath'; cbn.
  - apply trijoin_rec_beta_join12.
  - apply trijoin_rec_beta_join13.
  - apply trijoin_rec_beta_join23.
  - intros a b c.
    unfold prism'.
    apply moveR_pM.
    napply trijoin_rec_beta_join123.
Defined. (* data: a path of data, the beta rule *)

(** We can upgrade this to an unprimed path. This says that
    [trijoin_rec_inv] is split surjective. *)
Definition trijoin_rec_beta {A B C P : Type} (f : TriJoinRecData A B C P)
  : TriJoinRecPath (trijoin_rec_inv (trijoin_rec f)) f
  := bundle_trijoinrecpath (trijoin_rec_beta' f).
