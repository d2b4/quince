(** The product of a family of topological spaces. Over [X : I -> Type]
    with a topology on each [X i], a [cylinder] is given by an index [i]
    and an open [U] of [X i], and holds at [f : forall i, X i] when
    [U (f i)] does; the meets of finite lists of cylinders
    ([cylinder_meet]) are a base ([IsBase]), and the topology they
    generate is the product topology [open_pi]. The evaluations
    [fun f => f i] are continuous ([continuous_eval]), and a filter
    converges to [f] exactly when its image under each evaluation
    converges to [f i] ([pi_lim_iff]). A map into the product is
    continuous when its coordinates are ([continuous_pi]), under
    [PropResizing].
    As with two factors (ProductTopology), continuity is proved point by
    point: Base's [continuous_base] would need the cylinders' index, a
    universe above the subsets, to fit their universe.

    Original over Base, CompactProductTop and FilterLimit; the
    definitions are the textbook ones, as on the nLab page "Tychonoff
    theorem" (last revised 2024-10-11), section "Proof via ultrafilter
    convergence", which uses them.

    Contents:
    1. Cylinders and their meets
    2. The product topology
    3. Evaluations and limits
    4. Examples

    Layer: Topology.
    Dependencies: Space, Base, Interior, CompactProductTop, Filter, FilterLimit;
    Hierarchy List, Operations, Notations, HPropLattice, Subsets, LatticeHom; HoTT
    Basics, Types, Truncations, Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import List Operations Notations HPropLattice Subsets LatticeHom.
From Quince.Topology Require Import Space Base Interior CompactProductTop Filter FilterLimit.

Local Open Scope hierarchy_scope.

Section Pi.

  Context {I : Type} (X : I -> Type) `{forall i, Open (X i)}.

  (** * 1. Cylinders and their meets *)

  (** The index of a cylinder: an index and an open of that factor. *)
  Definition cyl_index : Type := {i : I & {U : X i -> HProp & is_open U}}.

  Definition cylinder (j : cyl_index) : (forall i, X i) -> HProp
    := fun f => j.2.1 (f j.1).

  Definition cylinder_meet (l : list cyl_index) : (forall i, X i) -> HProp
    := list_meet cylinder l.

  Lemma cylinder_meet_app (l m : list cyl_index) (f : forall i, X i)
    (a : cylinder_meet l f) (b : cylinder_meet m f)
    : cylinder_meet (l ++ m)%list f.
  Proof.
    induction l as [| j l IH]; [exact b |]. exact (fst a, IH (snd a)).
  Qed.

  Lemma cylinder_meet_app_l (l m : list cyl_index) (f : forall i, X i)
    (a : cylinder_meet (l ++ m)%list f)
    : cylinder_meet l f.
  Proof.
    induction l as [| j l IH]; [exact tt |]. exact (fst a, IH (snd a)).
  Qed.

  Lemma cylinder_meet_app_r (l m : list cyl_index) (f : forall i, X i)
    (a : cylinder_meet (l ++ m)%list f)
    : cylinder_meet m f.
  Proof.
    induction l as [| j l IH]; [exact a |]. exact (IH (snd a)).
  Qed.

  (** * 2. The product topology *)

  Global Instance isbase_cylinder_meet : IsBase cylinder_meet.
  Proof.
    split.
    - intro f. exact (tr (nil; tt)).
    - intros l m f a b. refine (tr ((l ++ m)%list; (cylinder_meet_app l m f a b, _))).
      intros g c. exact (cylinder_meet_app_l l m g c, cylinder_meet_app_r l m g c).
  Qed.

  Definition open_pi : Open (forall i, X i) := open_base cylinder_meet.

  Definition istopology_pi `{Funext} : @IsTopology (forall i, X i) open_pi
    := istopology_base cylinder_meet.

  Definition open_cylinder_meet (l : list cyl_index)
    : @is_open (forall i, X i) open_pi (cylinder_meet l)
    := open_base_member cylinder_meet l.

  Definition open_cylinder (j : cyl_index) : @is_open (forall i, X i) open_pi (cylinder j)
    := fun f a => tr (cons j nil; ((a, tt), fun g c => fst c)).

  (** * 3. Evaluations and limits *)

  Global Instance continuous_eval (i : I)
    : @IsContinuous (forall i, X i) (X i) open_pi _ (fun f => f i).
  Proof.
    intros U oU f u. exact (tr (cons (i; (U; oU)) nil; ((u, tt), fun g c => fst c))).
  Qed.

  Theorem pi_lim_iff (F : ((forall i, X i) -> HProp) -> HProp) `{!IsPreFilter F}
    (f : forall i, X i)
    : @is_filter_lim _ open_pi F f
      <-> forall i, is_filter_lim (filter_image (fun g => g i) F) (f i).
  Proof.
    split.
    - intros l i P p. apply l. strip_truncations. destruct p as [U [[oU u] s]].
      exact (tr (cylinder (i; (U; oU)); (open_cylinder _, u, fun g c => s (g i) c))).
    - intros l W w. strip_truncations. destruct w as [V [[oV v] s]].
      refine (Trunc_rec _ (oV f v)). intros [m [c t]].
      refine (filter_imply _ _ (fun g d => s g (t g d)) _). clear t. revert c.
      induction m as [| j m IH]; intro c; [exact filter_top |]. destruct j as [i [U oU]].
      exact (@filter_meet _ F _ (cylinder (i; (U; oU))) (cylinder_meet m)
               (l i U (locally_open U oU (f i) (fst c))) (IH (snd c))).
  Qed.

End Pi.

(** A map into the product is continuous when its coordinates are. As
    for two factors (ProductTopology's [continuous_pair]), the preimage
    of an open is a neighbourhood of each of its points, through the
    preimage of a meet of cylinders, and so open under [PropResizing]. *)

Theorem continuous_pi `{PropResizing} `{Univalence} {I Z : Type} (X : I -> Type)
  `{forall i, Open (X i)} `{IsTopology Z} (F : Z -> forall i, X i)
  (cF : forall i, IsContinuous (fun z => F z i))
  : @IsContinuous Z (forall i, X i) _ (open_pi X) F.
Proof.
  intros W oW. apply open_of_neighborhood. intros z w.
  refine (Trunc_functor (-1) _ (oW (F z) w)). intros [l [c s]].
  exists (preimage F (cylinder_meet X l)). refine (_, c, fun z' r => s (F z') r).
  clear c s. induction l as [| [i [U oU]] l IH]; [exact open_top |].
  exact (open_meet _ _ (continuous_preimage (IsContinuous := cF i) U oU) IH).
Qed.


(** * 4. Examples *)

Example cyl_index_at {I : Type} (X : I -> Type) `{forall i, Open (X i)}
  : cyl_index X = {i : I & {U : X i -> HProp & is_open U}}
  := idpath.

Example cylinder_eval_at {I : Type} (X : I -> Type) `{forall i, Open (X i)} (i : I)
  (U : X i -> HProp) (oU : is_open U) (f : forall i, X i)
  : cylinder X (i; (U; oU)) f = U (f i)
  := idpath.

Example cylinder_meet_cons {I : Type} (X : I -> Type) `{forall i, Open (X i)}
  (j : cyl_index X) (l : list (cyl_index X))
  : cylinder_meet X (cons j l) = cylinder X j ⊓ cylinder_meet X l
  := idpath.

Example open_pi_at {I : Type} (X : I -> Type) `{forall i, Open (X i)}
  (W : (forall i, X i) -> HProp)
  : @is_open (forall i, X i) (open_pi X) W
    = forall f, W f -> merely {l : list (cyl_index X)
                               & (cylinder_meet X l f * subset (cylinder_meet X l) W)%type}
  := idpath.

