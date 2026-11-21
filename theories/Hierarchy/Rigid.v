(** Rigid types: types all of whose automorphisms are homotopic to
    each other. Under function extensionality a type is rigid when its
    automorphisms form a contractible type, and under univalence when
    [BAut A] is contractible; propositions are rigid. Multiplying by an
    [(n+1)]-connected rigid type [A] does not change the automorphism
    group of an [(n+1)]-type [X]: [BAut X <~> BAut (X * A)]. A. B.
    Booij, M. H. Escardó, P. L. Lumsdaine and M. Shulman,
    "Parametricity, automorphisms of the universe, and excluded
    middle", arXiv:1701.05617v2: rigid types are defined before Theorem
    12 (p. 10), and [baut_prod_rigid_equiv] is the first step of the
    proof of Theorem 13 (p. 11).

    Re-proved from Coq-HoTT (commit fd312335), module Universes.Rigid;
    the Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. Rigid types
    2. Propositions are rigid
    3. Equivalences of BAut
    4. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Universes.Rigid; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 129 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import BAut.

Local Open Scope trunc_scope.
Local Open Scope path_scope.

(** * 1. Rigid types *)

Class IsRigid (A : Type) :=
  path_aut_rigid : forall f g : A <~> A, f == g.

(** Assuming funext, rigidity is equivalent to contractibility of [A <~> A]. *)

Instance contr_aut_rigid `{Funext} (A : Type) `{IsRigid A}
  : Contr (A <~> A).
Proof.
  apply (Build_Contr _ equiv_idmap).
  intros f; apply path_equiv, path_arrow, path_aut_rigid.
Defined. (* data: the center, [equiv_idmap] *)

(** Assuming univalence, rigidity is equivalent to contractibility of [BAut A]. *)

Instance contr_baut_rigid `{Univalence} {A : Type} `{IsRigid A}
  : Contr (BAut A).
Proof.
  refine (contr_change_center (point (BAut A))).
  refine (contr_trunc_conn (Tr 0)).
  apply istrunc_S.
  intros Z W; baut_reduce.
  exact (istrunc_equiv_istrunc (n := -1) (A <~> A)
                      (path_baut (point (BAut A)) (point (BAut A)))).
Defined. (* data: the center, the base point *)

Definition rigid_contr_Baut `{Univalence} {A : Type} `{Contr (BAut A)}
  : IsRigid A.
Proof.
  unfold IsRigid.
  equiv_intro ((path_baut (point (BAut A)) (point (BAut A)))^-1) f.
  equiv_intro ((path_baut (point (BAut A)) (point (BAut A)))^-1) g.
  apply ap10, ap, ap, path_contr.
Qed.

(** * 2. Propositions are rigid *)

Instance rigid_ishprop
       (A : Type) `{IsHProp A} : IsRigid A.
Proof.
  intros f g x; apply path_ishprop.
Qed.

(** * 3. Equivalences of BAut *)

(** Under a truncatedness/connectedness assumption, multiplying by a rigid type doesn't change the automorphism oo-group. *)

(** A lemma: a "monoid homomorphism up to homotopy" between endomorphism monoids restricts to automorphism groups. *)
Definition aut_homomorphism_end `{Funext} {X Y : Type}
           (M : (X -> X) -> (Y -> Y))
           (Mid : M idmap == idmap)
           (MC : forall f g, M (g o f) == M g o M f)
  : (X <~> X) -> (Y <~> Y).
Proof.
  assert (MS : forall f g, g o f == idmap -> (M g) o (M f) == idmap).
  { intros g f s x.
    transitivity (M (f o g) x).
    + symmetry. exact (MC g f x).
    + transitivity (M idmap x).
      * apply ap10, ap, path_arrow.
        intros y; apply s.
      * apply Mid. }
  assert (ME : (forall f, IsEquiv f -> IsEquiv (M f))).
  { intros f ?.
    refine (isequiv_adjointify (M f) (M f^-1) _ _);
      apply MS; [ apply eisretr | apply eissect ]. }
  exact (fun f => (Build_Equiv _ _ (M f) (ME f _))).
Defined. (* data: a map of automorphisms *)

Definition baut_prod_rigid_equiv `{Univalence}
           (X A : Type) (n : trunc_index)
           `{IsTrunc n.+1 X} `{IsRigid A} `{IsConnected n.+1 A}
  : BAut X <~> BAut (X * A).
Proof.
  refine (Build_Equiv _ _ (baut_prod_r X A) _).
  apply isequiv_surj_emb.
  { apply BuildIsSurjection; intros Z.
    baut_reduce.
    refine (tr (point _ ; _)).
    apply path_sigma_hprop; reflexivity. }
  { apply isembedding_isequiv_ap.
    intros Z W.
    pose (L := fun e : Z <~> W => equiv_functor_prod_r (B := A) e).
    refine (isequiv_commsq
             L (ap (baut_prod_r X A))
             (path_baut Z W)
             (path_baut (baut_prod_r X A Z) (baut_prod_r X A W))
             (fun e => (ap_baut_prod_r X A e)^)).
    refine ((isconnected_elim (Tr (-1)) (A := A) _ _).1).
    { rapply contr_inhabited_hprop.
      exact (merely_isconnected n A). }
    intros a0.
    baut_reduce.
    pose (M := fun f:X*A -> X*A => fun x => fst (f (x,a0))).
    assert (MH : forall (a:A) (f:X*A -> X*A) (x:X),
               fst (f (x,a)) = fst (f (x,a0))).
    { refine (conn_map_elim (Tr n) (unit_name a0) _ _).
      intros; reflexivity. }
    assert (MC : forall (f g :X*A -> X*A), M (g o f) == M g o M f).
    { intros f g x; unfold M.
      transitivity (fst (g (fst (f (x,a0)), snd (f (x,a0))))).
      - reflexivity.
      - apply MH. }
    pose (M' := aut_homomorphism_end M (fun x => 1) MC).
    assert (Mker : forall f, M' f == 1%equiv -> f == 1%equiv).
    { unfold M', M; cbn. intros f p.
      pose (fh := fun x a => (MH a f x) @ p x).
      pose (g := fun x a => snd (f (x,a))).
      assert (ge : forall x, IsEquiv (g x)).
      { apply isequiv_from_functor_sigma.
        refine (isequiv_commsq' _ f
                  (equiv_sigma_prod0 X A) (equiv_sigma_prod0 X A) _).
        intros [x a]; cbn.
        apply path_prod; [ apply fh | reflexivity ]. }
      intros [x a].
      pose (gisid := path_aut_rigid (Build_Equiv _ _ (g x) (ge x)) 1).
      apply path_prod.
      - apply fh.
      - apply gisid. }
    assert (Minj : forall f g, M' f == M' g -> f == g).
    { intros f g p z.
      apply moveL_equiv_M.
      revert z.
      refine (Mker (g^-1 oE f) _).
      intros x.
      refine (MC f g^-1 x @ _).
      change ((M' g)^-1 (M f x) = x).
      apply moveR_equiv_V, p. }
    refine (isequiv_adjointify L M' _ _);
      intros e;
      apply path_equiv, path_arrow;
      try apply Minj;
      intros x; reflexivity. }
Defined. (* data: an equivalence *)

(** * 4. Examples *)

(** [Unit] is rigid, as a proposition. *)
Example rigid_unit : IsRigid Unit := _.

(** So [BAut Empty] is contractible. *)
Example contr_baut_empty `{Univalence} : Contr (BAut Empty) := _.

(** [aut_homomorphism_end] at the identity of endomorphisms is the
    identity on automorphisms. *)
Example aut_homomorphism_end_idmap `{Funext} (X : Type) (e : X <~> X) (x : X)
  : aut_homomorphism_end (X := X) (Y := X) idmap (fun _ => idpath)
      (fun _ _ _ => idpath) e x = e x
  := idpath.
