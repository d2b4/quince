(** [trijoin_rec_inv] is injective up to homotopy
    ([isinj_trijoin_rec_inv]): a path between the data of two maps out
    of the triple join gives a homotopy between the maps. Then
    [triangle_ind] and [prism_ind] and their tactics, which reduce goals
    about recursion data and their paths to the trivial triangle and the
    identity prism by path induction.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.TriJoin (lines 395-533); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's definitions and proofs.

    Contents:
    1. [trijoin_rec_inv] is injective
    2. Path induction on triangles and prisms

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.TriJoin (lines 395–533:
    triangle_ind, isinj_trijoin_rec_inv, prism_ind and the tactics); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 126 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import JoinRecData TriJoinInd TriJoinRec
  TriJoinRecPath.

Local Open Scope path_scope.

(** * 1. [trijoin_rec_inv] is injective *)

(** We begin with a general purpose lemma. *)
Definition triangle_ind {P : Type} (a : P)
  (Q : forall (b c : P) (ab : a = b) (ac : a = c) (bc : b = c)
         (abc : ab @ bc = ac), Type)
  (s : Q a a idpath idpath idpath idpath)
  : forall b c ab ac bc abc, Q b c ab ac bc abc.
Proof.
  intros.
  induction ab.
  induction bc.
  induction abc.
  apply s.
Defined. (* computes: at the trivial triangle it returns its datum *)

Example triangle_ind_trivial {P : Type} (a : P)
  (Q : forall (b c : P) (ab : a = b) (ac : a = c) (bc : b = c)
         (abc : ab @ bc = ac), Type)
  (s : Q a a idpath idpath idpath idpath)
  : triangle_ind a Q s a a idpath idpath idpath idpath = s
  := idpath.

(** We need to explicitly reason about the proof given by
    [transport_paths FlFr] so we give it a name here. *)
Local Definition transport_paths_FlFr' {A B : Type} {f g : A -> B}
  {x1 x2 : A}
  (p : x1 = x2) (q : f x1 = g x1) (r : (f x2) = (g x2))
  (h : (ap f p) @ r = q @ (ap g p))
  : transport (fun x => f x = g x) p q = r.
Proof.
  by transport_paths FlFr.
Defined. (* data: unfolded by the next proof *)

(** This lemma handles the path algebra in the last goal of the next
    result. *)
Local Definition isinj_trijoin_rec_inv_helper {J P : Type} {f g : J -> P}
  {a b c : J} {ab : a = b} {ac : a = c} {bc : b = c} {abc : ab @ bc = ac}
  {H1 : f a = g a} {H2 : f b = g b} {H3 : f c = g c}
  {H12 : ap f ab @ H2 = H1 @ ap g ab}
  {H13 : ap f ac @ H3 = H1 @ ap g ac}
  {H23 : ap f bc @ H3 = H2 @ ap g bc}
  (H123 : prism (ap_triangle f abc) (ap_triangle g abc) H12 H13 H23)
  : (transport_pp (fun x => f x = g x) ab bc H1
       @ ap (transport (fun x => f x = g x) bc)
            (transport_paths_FlFr' ab H1 H2 H12))
      @ transport_paths_FlFr' bc H2 H3 H23
    = transport2 (fun x => f x = g x) abc H1
        @ transport_paths_FlFr' ac H1 H3 H13.
Proof.
  revert b c ab ac bc abc H2 H3 H12 H13 H23 H123.
  napply triangle_ind; cbn.
  unfold ap_triangle, transport_paths_FlFr', transport; cbn -[concat_pp_p].
  generalize dependent (f a); intro fa; clear f.
  generalize dependent (g a); intro ga; clear g a.
  intros H1 H2 H3 H12 H13 H23.
  rewrite ap_idmap.
  revert H12; equiv_intro (equiv_1p_q1 (p:=H2) (q:=H1)) H12'; induction H12'.
  revert H13; equiv_intro (equiv_1p_q1 (p:=H3) (q:=H2)) H13'; induction H13'.
  induction H3.
  intro H123.
  unfold prism in H123.
  rewrite whiskerL_1p_1 in H123.
  cbn in *.
  rewrite ! concat_p1 in H123.
  induction H123.
  reflexivity.
Qed.

(** [trijoin_rec_inv] is essentially injective, as a map between
    0-groupoids. *)
Definition isinj_trijoin_rec_inv {A B C P : Type} {f g : TriJoin A B C -> P}
  (h : TriJoinRecPath (trijoin_rec_inv f) (trijoin_rec_inv g))
  : f == g.
Proof.
  snapply trijoin_ind.
  1: apply (h1 h).
  1: apply (h2 h).
  1: apply (h3 h).
  1, 2, 3: intros; napply transport_paths_FlFr'.
  1: apply (h12 h).
  1: apply (h13 h).
  1: apply (h23 h).
  intros a b c; cbn beta.
  apply isinj_trijoin_rec_inv_helper.
  exact (h123 h a b c).
Defined. (* data: a homotopy, composed by later proofs *)

(** * 2. Path induction on triangles and prisms *)

(** We now introduce several lemmas and tactics that will dispense with
    some routine goals. The idea is that a generic triangle can be
    assumed to be trivial on the first vertex, and a generic prism can
    be assumed to be the identity on the domain. In order to apply the
    [triangle_ind] and [prism_ind] lemmas that make this precise, we
    need to generalize various terms in the goal. *)

(** This destructs a seven component term [f], tries to generalize each
    piece evaluated appropriately, and clears all pieces. If called with
    [a], [b] and [c] all valid terms, we expect all seven components to
    be generalized. But one can also call it with one of [a], [b] and
    [c] a dummy value (e.g. [_X_]) that causes four of the [generalize]
    tactics to fail. In this case, four components will be simply
    cleared, and three will be generalized and cleared, so this applies
    when the goal only depends on three of the seven components. *)
Ltac generalize_some f a b c :=
  let f1 := fresh in let f2 := fresh in let f3 := fresh in
  let f12 := fresh in let f13 := fresh in let f23 := fresh in
  let f123 := fresh in
  destruct f as [f1 f2 f3 f12 f13 f23 f123]; cbn;
  try generalize (f123 a b c); clear f123;
  try generalize (f23 b c); clear f23;
  try generalize (f13 a c); clear f13;
  try generalize (f12 a b); clear f12;
  try generalize (f3 c); clear f3;
  try generalize (f2 b); clear f2;
  try generalize (f1 a); clear f1.

(** Use this with [f : TriJoinRecData A B C P], [a : A], [b : B],
    [c : C]. *)
Ltac triangle_ind f a b c :=
  generalize_some f a b c;
  (* [generalize_some] goes one step too far, so intro the last
     variable. *)
  intro f;
  apply triangle_ind.

(** Use this with [f : TriJoinRecData A B C P]. Two of the arguments
    [a], [b] and [c] should be elements of [A], [B] and [C],
    respectively, and the third should be a dummy value (e.g. [_X_])
    that causes the generalize tactic to fail. It applies to goals that
    only depend on the components of [f] involving just two of [A], [B]
    and [C]. *)
Ltac triangle_ind_two f a b c :=
  generalize_some f a b c;
  intro f;
  apply paths_ind.

(** The prism analog of [triangle_ind]. To prove something about all
    prisms, it's enough to prove it for the "identity" prism. Note that
    we don't specialize to a prism concentrated on a single vertex,
    since sometimes we have to deal with a composite of two prisms. *)
Definition prism_ind {P : Type} (a b c : P) (ab : a = b) (ac : a = c)
  (bc : b = c) (abc : ab @ bc = ac)
  (Q : forall (a' b' c' : P) (ab' : a' = b') (ac' : a' = c') (bc' : b' = c')
         (abc' : ab' @ bc' = ac')
         (k1 : a = a') (k2 : b = b') (k3 : c = c')
         (k12 : ab @ k2 = k1 @ ab') (k13 : ac @ k3 = k1 @ ac')
         (k23 : bc @ k3 = k2 @ bc')
         (k123 : prism abc abc' k12 k13 k23), Type)
  (s : Q a b c ab ac bc abc idpath idpath idpath (equiv_p1_1q idpath)
         (equiv_p1_1q idpath) (equiv_p1_1q idpath) (prism_id abc))
  : forall a' b' c' ab' ac' bc' abc' k1 k2 k3 k12 k13 k23 k123,
      Q a' b' c' ab' ac' bc' abc' k1 k2 k3 k12 k13 k23 k123.
Proof.
  intros.
  induction k1, k2, k3.
  revert k123.
  revert k12; equiv_intro (equiv_p1_1q (p:=ab) (q:=ab')) k12'; induction k12'.
  revert k13; equiv_intro (equiv_p1_1q (p:=ac) (q:=ac')) k13'; induction k13'.
  revert k23; equiv_intro (equiv_p1_1q (p:=bc) (q:=bc')) k23'; induction k23'.
  induction ab, bc, abc; simpl in *.
  unfold prism; simpl.
  equiv_intro (equiv_concat_r (concat_1p (whiskerL 1 abc') @ whiskerL_1p_1 abc')^
                 idpath) k123'.
  induction k123'.
  simpl.
  exact s.
Defined. (* computes: the tactics below reduce through it *)

(** Use this with [f g : TriJoinRecData A B C P], [h : TriJoinRecPath f g]
    (so [g] is the *co*domain of [h]), [a : A], [b : B], [c : C]. *)
Ltac prism_ind g h a b c :=
  generalize_some h a b c;
  generalize_some g a b c;
  apply prism_ind.

(** Use this with [f g : TriJoinRecData A B C P],
    [h : TriJoinRecPath f g] (so [g] is the *co*domain of [h]). Two of
    the arguments [a], [b] and [c] should be elements of [A], [B] and
    [C], respectively, and the third should be a dummy value (e.g.
    [_X_]) that causes the generalize tactic to fail. It applies to
    goals that only depend on the components of [g] and [h] involving
    just two of [A], [B] and [C]. So it is dealing with one square face
    of the prism. *)
Ltac prism_ind_two g h a b c :=
  generalize_some h a b c;
  generalize_some g a b c;
  apply square_ind.
