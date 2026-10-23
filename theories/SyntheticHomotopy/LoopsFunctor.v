(** The action of a pointed map on loops, as a pointed map. A pointed
    map [f : X ->* Y] acts on loops by section 9's [loops_fun], the
    conjugate of [ap f] by its pointing path; it keeps the constant
    loop, so it is a pointed map [loops X ->* loops Y], and iterating
    gives [iterated_loops n X ->* iterated_loops n Y]. Both are
    functorial up to paths of pointed maps: composites go to
    composites and the identity to the identity.

    Re-proved from Coq-HoTT Pointed.Loops ([is0functor_loops],
    [is1functor_loops], [is0functor_iterated_loops],
    [is1functor_iterated_loops]), whose functor laws are wild-category
    instances above the kernel line; here they are paths of pointed
    maps under [Funext], proved by reducing the pointing paths to
    reflexivity, and the action on loops is Algebra/OoGroup's
    [loops_fun], not a second definition.

    Contents:
    1. The action on loops as a pointed map
    2. Its laws
    3. Iterated loops

    Layer: SyntheticHomotopy.
    Dependencies: Algebra OoGroup; HoTT Basics, Types, Pointed.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops.
From Quince.Algebra Require Import OoGroup.

Local Open Scope pointed_scope.

(** * 1. The action on loops as a pointed map *)

(** [loops_fun f] keeps the constant loop: [ap f 1] is [1], and what is
    left cancels. Transparent, so that the laws below can compute. *)
Definition loops_fun_point {X Y : pType} (f : X ->* Y) : loops_fun f 1 = 1
  := ap (fun q => (point_eq f)^ @ q) (concat_1p (point_eq f)) @ concat_Vp (point_eq f).

Definition ploops_fun {X Y : pType} (f : X ->* Y) : loops X ->* loops Y
  := Build_pMap (loops_fun f) (loops_fun_point f).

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
