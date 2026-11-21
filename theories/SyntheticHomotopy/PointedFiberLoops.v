(** Pointed fibres and the loops functor. The fibre of the action of a
    pointed map on loops is the loop space of its fibre, and so for
    iterated loops; under it, [pfib] goes to [pfib]. The triple fibre's
    projection, read through the double fibre's loop spaces, is the
    loops functor composed with inversion of loops, and the double
    fibre's identification with the base's loops is natural in squares
    of pointed maps.

    Re-proved from Coq-HoTT (commit fd312335), module Pointed.pFiber,
    lines 20–58 and 122–end; the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), loaded by the kernel and not
    importable; its first part is Hierarchy/PointedFiber. Upstream's
    [fmap loops] and [fmap (iterated_loops n)], wild-category functor
    instances above the kernel line, are LoopsFunctor's [ploops_fun]
    and [iloops_fun], and [emap loops] is [pequiv_ploops_fun] below.

    Contents:
    1. The loops functor on pointed equivalences
    2. Fibres of the loops functor
    3. The triple fibre
    4. Naturality of the double fibre
    5. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Pointed.pFiber (lines 20–58, 122–end:
    pfiber_fmap_loops, pr1_pfiber_fmap_loops, pfiber_fmap_iterated_loops,
    pfiber2_fmap_loops, pfiber2_loops_natural_functor, pfiber2_loops_natural);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 101 upstream lines;
    adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber.
From HoTT Require Import Pointed.Core Pointed.pEquiv Pointed.Loops.
From Quince.Hierarchy Require Import PointedFiber.
From Quince.SyntheticHomotopy Require Import LoopsFunctor.

Local Open Scope pointed_scope.

(** * 1. The loops functor on pointed equivalences *)

Definition pequiv_ploops_fun {X Y : pType} (e : X <~>* Y) : loops X <~>* loops Y
  := Build_pEquiv (ploops_fun e) _.

(** * 2. Fibres of the loops functor *)

Definition pfiber_fmap_loops {A B : pType} (f : A ->* B)
  : pfiber (ploops_fun f) <~>* loops (pfiber f).
Proof.
  srapply Build_pEquiv'.
  { etransitivity.
    2: srapply equiv_path_sigma.
    simpl; unfold hfiber.
    srapply equiv_functor_sigma_id.
    intro p; cbn.
    refine (_ oE equiv_moveL_Mp _ _ _).
    refine (_ oE equiv_concat_r (concat_p1 _) _).
    refine (_ oE equiv_moveL_Vp _ _ _).
    refine (_ oE equiv_path_inverse _ _).
    apply equiv_concat_l.
    apply transport_paths_Fl. }
  by pointed_reduce.
Defined. (* data: the equivalence *)

Definition pr1_pfiber_fmap_loops {A B} (f : A ->* B)
  : ploops_fun (pfib f) o* pfiber_fmap_loops f
    ==* pfib (ploops_fun f).
Proof.
  srapply Build_pHomotopy.
  - intros [u v].
    refine (concat_1p _ @ concat_p1 _ @ _).
    exact (@ap_pr1_path_sigma _ _ (point A; point_eq f) (point A; point_eq f) _ _).
  - abstract (pointed_reduce_rewrite; reflexivity).
Defined. (* data: a pointed homotopy *)

Definition pfiber_fmap_iterated_loops {A B : pType} (n : nat) (f : A ->* B)
  : pfiber (iloops_fun n f) <~>* iterated_loops n (pfiber f).
Proof.
  induction n.
  1: reflexivity.
  refine (_ o*E pfiber_fmap_loops _ ).
  exact (pequiv_ploops_fun IHn).
Defined. (* data: the equivalence *)

(** * 3. The triple fibre *)

(** The triple-fibre map is the negative of the loops functor. *)
Definition pfiber2_fmap_loops {A B : pType} (f : A ->* B)
  : pfiber2_loops f o* pfib (pfib (pfib f))
    ==* ploops_fun f o* (loops_inv _ o* pfiber2_loops (pfib f)).
Proof.
  pointed_reduce.
  simple refine (Build_pHomotopy _ _).
  - intros [[[x p] q] r]. simpl in *.
    (* Upstream: [destruct q] does not generalize over [p]. *)
    move q before x; revert dependent x;
      refine (paths_ind_r _ _ _); intros p r; cbn.
    rewrite paths_ind_r_transport.
    rewrite transport_arrow_toconst, transport_paths_Fl.
    (* Here the right side is a path [q] under [match q with 1 => 1
       end], which is [q]; upstream's [fmap loops] has [1 @ _] there. *)
    lazymatch goal with
    | |- _ = match ?q with _ => _ end =>
        transitivity q; [| destruct q; reflexivity]
    end.
    rewrite !concat_p1, inv_V, ap_V.
    refine (((r^)..2)^ @ _).
    rewrite transport_paths_Fl; cbn.
    rewrite pr1_path_V, !ap_V, !inv_V.
    apply concat_p1.
  - reflexivity.
Qed.

(** * 4. Naturality of the double fibre *)

(** The path algebra of the pointwise part of
    [pfiber2_loops_natural_functor], with free endpoints. *)
Local Definition pfiber2_loops_natural_functor_helper {D : Type} {x y z : D}
  (p : x = y) (q : y = z)
  : (p^ @ 1) @ (((1 @ (1 @ p)^)^ @ q) @ 1) = 1 @ (q @ 1).
Proof.
  by destruct p, q.
Defined. (* computes: in pfiber2_loops_natural_functor's pointing path *)

(** [pfiber2_loops] commutes with the fibre functor of any square of
    pointed maps. *)
Definition pfiber2_loops_natural_functor {A B C D : pType}
  {f : A ->* B} {g : C ->* D} {h : A ->* C} {k : B ->* D}
  (p : k o* f ==* g o* h)
  : pfiber2_loops g o* functor_pfiber (square_functor_pfiber p)
    ==* ploops_fun k o* pfiber2_loops f.
Proof.
  pointed_reduce.
  cbn in H.
  snapply Build_pHomotopy.
  - intros [[c w] v].
    cbn in c, w, v.
    destruct v.
    lhs napply pfiber2_loops_beta.
    cbn.
    destruct H^; clear H p.
    exact (pfiber2_loops_natural_functor_helper dpoint_eq1 (ap k w)).
  - cbn; cbv delta
      [point_htpy square_functor_pfiber
       functor_hfiber2 functor_sigma
       functor_pfiber];
    cbn.
    (* Upstream: in effect [destruct H^], with [H] also replaced by
       [idpath]. *)
    generalize dependent (p point2).
    napply paths_ind_r.
    destruct dpoint_eq1.
    reflexivity.
Defined. (* data: a pointed homotopy *)

(** The same for a square of equivalences; the map of double fibres is
    [functor_pfiber] of the same square. *)
Definition pfiber2_loops_natural {A B C D : pType}
  {f : A ->* B} {g : C ->* D} (h : A <~>* C) (k : B <~>* D)
  (p : k o* f ==* g o* h)
  : pfiber2_loops g
      o* pequiv_pfiber (pequiv_pfiber h k p) h (square_pequiv_pfiber h k p)
    ==* ploops_fun k o* pfiber2_loops f
  := pfiber2_loops_natural_functor p.

(** * 5. Examples *)

(** [pequiv_ploops_fun] is [ploops_fun] on underlying maps. *)
Example pequiv_ploops_fun_apply {X Y : pType} (e : X <~>* Y) (p : loops X)
  : pequiv_ploops_fun e p = ploops_fun e p := idpath.

(** At no iteration, the fibre of [iloops_fun 0 f] is the fibre of [f]
    itself. *)
Example pfiber_fmap_iterated_loops_zero {A B : pType} (f : A ->* B)
  (x : pfiber f)
  : pfiber_fmap_iterated_loops 0 f x = x := idpath.
