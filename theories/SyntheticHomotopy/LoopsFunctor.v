(** The action of a pointed map on loops, as a pointed map. A pointed
    map [f : X ->* Y] acts on loops by section 9's [loops_fun], the
    conjugate of [ap f] by its pointing path; it keeps the constant
    loop, so it is a pointed map [loops X ->* loops Y], and iterating
    gives [iterated_loops n X ->* iterated_loops n Y]. Both are
    functorial up to paths of pointed maps: composites go to
    composites and the identity to the identity.

    Re-proved from Coq-HoTT Pointed.Loops ([is0functor_loops],
    [is1functor_loops], [is0functor_iterated_loops],
    [is1functor_iterated_loops], its identity and composition laws but
    not its action on homotopies, which is here for one level only
    ([ploops_fun_htpy]), [unfold_iterated_loops'],
    [unfold_iterated_fmap_loops]), whose functor laws are wild-category
    instances above the kernel line; here they are paths of pointed
    maps under [Funext], proved by reducing the pointing paths to
    reflexivity, and pointed homotopies without it ([ploops_fun_htpy],
    [ploops_fun_compose_htpy], [ploops_fun_pconst]), and the action on loops is Algebra/OoGroup's
    [loops_fun], not a second definition.

    Contents:
    1. The action on loops as a pointed map
    2. Its laws
    3. Iterated loops
    4. Unfolding iterated loops

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Pointed.Loops (is0functor_loops,
    is1functor_loops, is0functor_iterated_loops, is1functor_iterated_loops
    without its action on homotopies, unfold_iterated_loops',
    unfold_iterated_fmap_loops); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 465 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops Pointed.pEquiv.
From Quince.Algebra Require Import OoGroup.

Local Open Scope pointed_scope.

(** * 1. The action on loops as a pointed map *)

(** [loops_fun f] keeps the constant loop by Algebra/OoGroup's
    transparent [loops_fun_1], so that the laws below can compute. *)
Definition ploops_fun {X Y : pType} (f : X ->* Y) : loops X ->* loops Y
  := Build_pMap (loops_fun f) (loops_fun_1 f).

Example ploops_fun_apply {X : pType} (p : loops X)
  : ploops_fun (@pmap_idmap X) p = 1^ @ (ap idmap p @ 1) := idpath.

(** * 2. Its laws *)

Section Laws.

  Context `{Funext}.

  Lemma ploops_fun_compose {X Y Z : pType} (g : Y ->* Z) (f : X ->* Y)
    : ploops_fun (g o* f) = ploops_fun g o* ploops_fun f.
  Proof.
    apply path_pforall.
    destruct Y as [Y y], Z as [Z z], f as [f e], g as [g d]; cbn in *. destruct e, d.
    snapply Build_pHomotopy.
    - intro p. unfold loops_fun. simpl.
      exact (concat_1p _ @ concat_p1 _ @ ap_compose f g p
             @ (ap (ap g) (concat_1p _ @ concat_p1 _))^ @ (concat_p1 _)^ @ (concat_1p _)^).
    (* At the constant loop every step above is reflexivity. *)
    - reflexivity.
  Qed.

  Lemma ploops_fun_idmap {X : pType} : ploops_fun (@pmap_idmap X) = pmap_idmap.
  Proof.
    apply path_pforall. snapply Build_pHomotopy.
    - intro p. unfold loops_fun. simpl. exact (concat_1p _ @ concat_p1 _ @ ap_idmap p).
    - reflexivity.
  Qed.

End Laws.

(** The same laws as pointed homotopies, without funext: upstream's
    [is1functor_loops] and [fmap_loops_pconst]. *)

Definition ploops_fun_htpy {A B : pType} {f g : A ->* B} (p : f ==* g)
  : ploops_fun f ==* ploops_fun g.
Proof.
  pointed_reduce.
  srapply Build_pHomotopy; cbn.
  { intro q. unfold loops_fun; cbn.
    refine (_ @ (concat_p1 _)^ @ (concat_1p _)^).
    apply moveR_Vp.
    apply (concat_Ap (fun x => p x @ 1)). }
  simpl. generalize (p point0). generalize (g point0).
  intros _ []. reflexivity.
Defined. (* data: a pointed homotopy *)

Definition ploops_fun_compose_htpy {A B C : pType} (g : B ->* C) (f : A ->* B)
  : ploops_fun (g o* f) ==* ploops_fun g o* ploops_fun f.
Proof.
  pointed_reduce.
  snapply Build_pHomotopy.
  - intro p. unfold loops_fun. simpl.
    exact (concat_1p _ @ concat_p1 _ @ ap_compose f g p
           @ (ap (ap g) (concat_1p _ @ concat_p1 _))^ @ (concat_p1 _)^ @ (concat_1p _)^).
  - reflexivity.
Defined. (* data: a pointed homotopy *)

Definition ploops_fun_pconst {A B : pType} : ploops_fun (@pconst A B) ==* pconst.
Proof.
  srapply Build_pHomotopy.
  - intro p. cbn. unfold loops_fun; cbn.
    exact (concat_1p _ @ concat_p1 _ @ ap_const _ _).
  - reflexivity.
Defined. (* data: a pointed homotopy *)

Definition ploops_fun_idmap_htpy (A : pType) : ploops_fun (@pmap_idmap A) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  - intro p. unfold loops_fun. simpl. exact (concat_1p _ @ concat_p1 _ @ ap_idmap p).
  - reflexivity.
Defined. (* data: a pointed homotopy *)

(** * 3. Iterated loops *)

Fixpoint iloops_fun (n : nat) {X Y : pType} (f : X ->* Y)
  : iterated_loops n X ->* iterated_loops n Y
  := match n with
     | O => f
     | S n => ploops_fun (iloops_fun n f)
     end.

Example iloops_fun_one {X Y : pType} (f : X ->* Y) (p : loops X)
  : iloops_fun 1 f p = loops_fun f p := idpath.

Section Iterated.

  Context `{Funext}.

  Lemma iloops_fun_compose (n : nat) {X Y Z : pType} (g : Y ->* Z) (f : X ->* Y)
    : iloops_fun n (g o* f) = iloops_fun n g o* iloops_fun n f.
  Proof.
    induction n as [| n IH]; [reflexivity |].
    exact (ap ploops_fun IH @ ploops_fun_compose _ _).
  Qed.

  Lemma iloops_fun_idmap (n : nat) {X : pType} : iloops_fun n (@pmap_idmap X) = pmap_idmap.
  Proof.
    induction n as [| n IH]; [reflexivity |].
    exact (ap ploops_fun IH @ ploops_fun_idmap).
  Qed.

  (** The same, at each element. *)
  Lemma iloops_fun_compose_apply (n : nat) {X Y Z : pType} (g : Y ->* Z) (f : X ->* Y)
    (p : iterated_loops n X) : iloops_fun n (g o* f) p = iloops_fun n g (iloops_fun n f p).
  Proof. exact (ap10 (ap pointed_fun (iloops_fun_compose n g f)) p). Qed.

  Lemma iloops_fun_idmap_apply (n : nat) {X : pType} (p : iterated_loops n X)
    : iloops_fun n (@pmap_idmap X) p = p.
  Proof. exact (ap10 (ap pointed_fun (iloops_fun_idmap n)) p). Qed.

End Iterated.

(** * 4. Unfolding iterated loops *)

(** [loops_fun] of an equivalence is an equivalence: [ap e] between
    conjugations. *)
Global Instance isequiv_loops_fun {X Y : pType} (e : X ->* Y) `{IsEquiv _ _ e}
  : IsEquiv (loops_fun e).
Proof.
  pose proof (isequiv_compose (ap e (x := point X) (y := point X))
                (fun q => q @ point_eq e)).
  exact (isequiv_compose (fun p : loops X => ap e p @ point_eq e)
           (fun q => (point_eq e)^ @ q)).
Defined. (* data: the inverse, used by iloops_unfold's equivalence *)

(** [Ω^(n+1) X] is [Ω (Ω^n X)]; [iloops_unfold n X] takes it to
    [Ω^n (Ω X)], loops of the identity at each level. *)
Fixpoint iloops_unfold (n : nat) (X : pType) : iterated_loops (S n) X ->* iterated_loops n (loops X)
  := match n with
     | O => pmap_idmap
     | S n => ploops_fun (iloops_unfold n X)
     end.

Example iloops_unfold_one (X : pType) (p : iterated_loops 2 X)
  : iloops_unfold 1 X p = loops_fun pmap_idmap p := idpath.

Global Instance isequiv_iloops_unfold (n : nat) (X : pType) : IsEquiv (iloops_unfold n X).
Proof.
  induction n as [| n IH]; [exact _ |]. exact (isequiv_loops_fun (iloops_unfold n X)).
Defined. (* data: the inverse of a pointed equivalence *)

Definition pequiv_iloops_unfold (n : nat) (X : pType)
  : iterated_loops (S n) X <~>* iterated_loops n (loops X)
  := Build_pEquiv (iloops_unfold n X) _.

Example pequiv_iloops_unfold_zero (X : pType) (p : loops X) : pequiv_iloops_unfold 0 X p = p
  := idpath.

Section Unfold.

  Context `{Funext}.

  (** The unfolding is natural: [Ω^(n+1) f] is [Ω^n (Ω f)]. *)
  Lemma iloops_unfold_natural (n : nat) {X Y : pType} (f : X ->* Y)
    : iloops_unfold n Y o* iloops_fun (S n) f = iloops_fun n (ploops_fun f) o* iloops_unfold n X.
  Proof.
    induction n as [| n IH].
    - apply path_pforall. exact (pmap_postcompose_idmap _ @* (pmap_precompose_idmap _)^*).
    - exact ((ploops_fun_compose _ _)^ @ ap ploops_fun IH @ ploops_fun_compose _ _).
  Qed.

End Unfold.
