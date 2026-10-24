(** Compactness by ultrafilters. Under [ExcludedMiddle], a compact
    space is one in which every ultrafilter has a limit
    ([compact_ultrafilter_lim]); the converse
    ([compact_of_ultrafilter_lim]) also takes the ultrafilter principle
    on the space ([HasUltrafilters]); together they are
    [compact_iff_ultrafilter_lim].

    The first direction: if an ultrafilter [F] had no limit, every
    point would lie in an open that [F] does not hold; finitely many of
    these opens cover the space, so [F] holds their join and, being
    prime, one of them. The converse: if no finite list of a cover
    covered the space, the subsets holding every point outside the
    members of some list would be a filter, the complements of the
    members of the cover belong to it, and an ultrafilter finer than it
    has a limit, which lies in a member of the cover; the ultrafilter
    then holds that member and its complement.

    Original over Ultrafilter, FilterLimit and Compact; nLab, "compact
    space" (revised 2025-08-18), section "Compactness via convergence":
    under the ultrafilter theorem, a space is compact iff every
    ultrafilter on it converges.

    Contents:
    1. A compact space has ultrafilter limits
    2. Ultrafilter limits give compactness
    3. Examples

    Layer: Topology.
    Dependencies: Space, Compact, Filter, FilterConstructions,
    FilterLimit, Ultrafilter; Hierarchy List, ListLength, Operations,
    Notations, HPropLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import List ListLength Operations Notations HPropLattice Subsets.
From Quince.Topology Require Import Space Compact Filter FilterConstructions FilterLimit
  Ultrafilter.

Local Open Scope hierarchy_scope.

Section UltrafilterCompact.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsTopology X}.

  (** * 1. A compact space has ultrafilter limits *)

  Theorem compact_ultrafilter_lim (cX : IsCompact (⊤ : X -> HProp))
    (F : (X -> HProp) -> HProp) `{!IsUltrafilter F}
    : merely {x : X & is_filter_lim F x}.
  Proof.
    destruct (LEM (merely {x : X & is_filter_lim F x}) _) as [l | n]; [exact l |].
    assert (h : forall x, merely {U : X -> HProp & (is_open U * U x * ~ F U)%type}).
    { intro x. destruct (LEM (merely {U : X -> HProp & (is_open U * U x * ~ F U)%type}) _)
        as [m | m]; [exact m |].
      refine (Empty_rec (n (tr (x; fun P lp => _)))). strip_truncations.
      destruct lp as [U [[oU u] s]]. destruct (LEM (F U) _) as [f | nf].
      - exact (filter_imply U P s f).
      - exact (Empty_rec (m (tr (U; (oU, u, nf))))). }
    pose (I := {U : X -> HProp & (is_open U * ~ F U)%type}).
    refine (Trunc_rec _ (cX I (fun i => i.1) (fun i => fst i.2) _)).
    - intros [l hl].
      refine (Empty_rec (Trunc_rec (fun i : {i : I & (InList i l * F i.1)%type}
                                    => snd i.1.2 (snd i.2))
                           (ultrafilter_list_join F (fun i : I => i.1) l
                              (filter_forall F _ (fun x => _))))).
      refine (Trunc_rec _ (hl x tt)). intros [i [il u]]. exact (list_join_intro _ l x i il u).
    - intros x _. refine (Trunc_functor (-1) _ (h x)). intros [U [[oU u] nf]].
      exact ((U; (oU, nf)); u).
  Qed.

  (** * 2. Ultrafilter limits give compactness *)

  (** The subsets that hold every point outside the members of some
      list of indices. *)
  Definition outside_filter {I : Type} (U : I -> X -> HProp) : (X -> HProp) -> HProp
    := fun P => Build_HProp (merely {l : list I
                                     & forall x, (forall i, InList i l -> ~ U i x) -> P x}).

  Global Instance isprefilter_outside {I : Type} (U : I -> X -> HProp)
    : IsPreFilter (outside_filter U).
  Proof.
    split.
    - intros P Q s p. refine (Trunc_functor (-1) _ p). intros [l g].
      exact (l; fun x a => s x (g x a)).
    - exact (tr (nil; fun _ _ => tt)).
    - intros P Q p q. strip_truncations. destruct p as [l g], q as [l' g'].
      refine (tr (app l l'; fun x a => (g x _, g' x _))).
      + exact (fun i il => a i (equiv_inlist_app l l' i (inl il))).
      + exact (fun i il => a i (equiv_inlist_app l l' i (inr il))).
  Qed.

  (** With no finite subcover, it is a filter. *)
  Lemma isfilter_outside {I : Type} (U : I -> X -> HProp)
    (n : ~ merely {l : list I & covers_list U l ⊤})
    : IsFilter (outside_filter U).
  Proof.
    split; [exact _ |]. intros P p. strip_truncations. destruct p as [l g].
    destruct (LEM (merely {x : X & forall i, InList i l -> ~ U i x}) _) as [m | m].
    - refine (Trunc_functor (-1) _ m). intros [x a]. exact (x; g x a).
    - refine (Empty_rec (n (tr (l; fun x _ => _)))).
      destruct (LEM (merely {i : I & (InList i l * U i x)%type}) _) as [k | k]; [exact k |].
      exact (Empty_rec (m (tr (x; fun i il u => k (tr (i; (il, u))))))).
  Qed.

  Theorem compact_of_ultrafilter_lim `{!HasUltrafilters X}
    (h : forall F : (X -> HProp) -> HProp, IsUltrafilter F -> merely {x : X & is_filter_lim F x})
    : IsCompact (⊤ : X -> HProp).
  Proof.
    intros I U oU c.
    destruct (LEM (merely {l : list I & covers_list U l ⊤}) _) as [m | n]; [exact m |].
    refine (Empty_rec _).
    refine (Trunc_rec _ (ultrafilter_above _ (isfilter_outside U n))). intros [G [uG le]].
    refine (Trunc_rec _ (h G uG)). intros [x l].
    refine (Trunc_rec _ (c x tt)). intros [i u].
    pose proof (l (U i) (locally_open (U i) (oU i) x u)) as gu.
    pose proof (le (complement (U i)) (tr (cons i nil; fun y a => a i (inl idpath)))) as gc.
    refine (Trunc_rec _ (filter_inhabited _ (filter_meet _ _ gu gc))).
    intros [y [v w]]. exact (w v).
  Qed.

  Corollary compact_iff_ultrafilter_lim `{!HasUltrafilters X}
    : IsCompact (⊤ : X -> HProp)
      <-> (forall F : (X -> HProp) -> HProp, IsUltrafilter F -> merely {x : X & is_filter_lim F x}).
  Proof.
    split.
    - intros cX F uF. exact (compact_ultrafilter_lim cX F).
    - exact compact_of_ultrafilter_lim.
  Qed.

End UltrafilterCompact.

(** * 3. Examples *)

Example outside_filter_at `{Univalence} `{ExcludedMiddle} {X I : Type} `{IsTopology X}
  (U : I -> X -> HProp) (P : X -> HProp)
  : outside_filter U P
    = Build_HProp (merely {l : list I & forall x, (forall i, InList i l -> ~ U i x) -> P x})
  := idpath.

(** The point filters, ultrafilters, converge to their points. *)
Example ultrafilter_point_lim {X : Type} `{IsTopology X} (x : X)
  : merely {y : X & is_filter_lim (filter_point x) y}
  := tr (x; is_filter_lim_point x).
