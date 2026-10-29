(** Products of connected subsets. The product of two preconnected
    subsets is preconnected, through the slices [fun b => (x, b)] and
    [fun a => (a, y')]: a split of [S * T] puts [(x, y')] beside
    [(x, y)] in the first slice, and then beside [(x', y')] in the
    second. The product of a family of preconnected subsets is
    preconnected when the index type has decidable paths: a point of
    the second side has a meet of cylinders inside it, and changing the
    point of the first side one coordinate at a time along that meet's
    list ([merge]) reaches a point in both sides, each change staying
    in the first side by the slice through that coordinate ([update]).
    Mathlib proves the indexed case from the closure of the points
    that differ from one point in finitely many coordinates, by
    excluded middle; the decidable paths here take the place of its
    classical update.
    Original over Connected, ProductTopology and PiTopology; the
    statement shapes are Mathlib's [IsPreconnected.prod],
    [IsConnected.prod], [isPreconnected_univ_pi] and
    [isConnected_univ_pi] (Mathlib, commit
    56a005855ea17e0b0958f73ec801ae140b0a1679,
    [Topology.Connected.Basic]).
    Contents:
    1. Two factors
    2. Updating one coordinate
    3. Indexed products
    4. Examples
    Layer: Topology.
    Dependencies: Space, Connected, ProductTopology, PiTopology;
    Hierarchy Operations, Notations, HPropLattice, Subsets; HoTT Basics,
    Types, Truncations.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import List Operations Notations HPropLattice Subsets.
From Quince.Topology Require Import Space Connected ProductTopology PiTopology.

Local Open Scope hierarchy_scope.

(** * 1. Two factors *)

Section Prod.

  Context `{PropResizing} `{Univalence} {X Y : Type} `{IsTopology X, IsTopology Y}.

  Theorem preconnected_prod (S : X -> HProp) (T : Y -> HProp)
    (cS : IsPreconnected S) (cT : IsPreconnected T)
    : @IsPreconnected (X * Y) open_prod (prod_subset S T).
  Proof.
    intros U V oU oV cov disj [x y] [x' y'] [sx ty] [sx' ty'] u v.
    pose proof (continuous_const (X := Y) x). pose proof (continuous_const (X := X) y').
    pose proof (continuous_pair (fun _ : Y => x) idmap).
    pose proof (continuous_pair idmap (fun _ : X => y')).
    assert (u' : U (x, y')).
    { refine (preconnected_in T cT (preimage (fun b => (x, b)) U) (preimage (fun b => (x, b)) V)
                (continuous_preimage U oU) (continuous_preimage V oV) _ _ y y' ty ty' u).
      - exact (fun b tb => cov (x, b) (sx, tb)).
      - exact (fun b tb => disj (x, b) (sx, tb)). }
    exact (cS (preimage (fun a => (a, y')) U) (preimage (fun a => (a, y')) V)
              (continuous_preimage U oU) (continuous_preimage V oV)
              (fun a sa => cov (a, y') (sa, ty')) (fun a sa => disj (a, y') (sa, ty'))
              x x' sx sx' u' v).
  Qed.

  Corollary connected_prod (S : X -> HProp) (T : Y -> HProp)
    (cS : IsConnectedSubset S) (cT : IsConnectedSubset T)
    : @IsConnectedSubset (X * Y) open_prod (prod_subset S T).
  Proof.
    refine (_, preconnected_prod S T (snd cS) (snd cT)).
    pose proof (fst cS) as a. pose proof (fst cT) as b. strip_truncations.
    exact (tr ((a.1, b.1); (a.2, b.2))).
  Qed.

  (** The spaces' form. *)
  Corollary preconnected_prod_top (cX : IsPreconnected (⊤ : X -> HProp))
    (cY : IsPreconnected (⊤ : Y -> HProp))
    : @IsPreconnected (X * Y) open_prod ⊤.
  Proof.
    intros U V oU oV cov disj p q _ _ u v.
    exact (preconnected_prod ⊤ ⊤ cX cY U V oU oV (fun r _ => cov r tt)
             (fun r _ => disj r tt) p q (tt, tt) (tt, tt) u v).
  Qed.

End Prod.

Section Update.

  Context `{Funext} {I : Type} `{DecidablePaths I} (X : I -> Type).

  (** * 2. Updating one coordinate *)

  Definition pi_subset (S : forall i, X i -> HProp) : (forall i, X i) -> HProp
    := fun f => Build_HProp (forall i, S i (f i)).

  Definition update (f : forall i, X i) (i : I) (a : X i) : forall j, X j
    := fun j => match dec_paths i j with
                | inl p => transport X p a
                | inr _ => f j
                end.

  Lemma update_same (f : forall i, X i) (i : I) (a : X i) : update f i a i = a.
  Proof.
    unfold update. destruct (dec_paths i i) as [p | n]; [| elim (n idpath)].
    exact (ap (fun q => transport X q a) (path_ishprop p idpath)).
  Qed.

  Lemma update_cases (f : forall i, X i) (i : I) (a : X i) (j : I)
    : (update f i a j = f j) + {p : i = j & update f i a j = transport X p a}.
  Proof.
    unfold update. destruct (dec_paths i j) as [p | n]; [right; exact (p; idpath) | left].
    reflexivity.
  Qed.

  Lemma update_self (f : forall i, X i) (i : I) : update f i (f i) = f.
  Proof.
    apply path_forall. intro j.
    destruct (update_cases f i (f i) j) as [e | [p e]]; [exact e | exact (e @ apD f p)].
  Qed.

  Lemma update_pi_subset (S : forall i, X i -> HProp) (f : forall i, X i)
    (sf : pi_subset S f) (i : I) (a : X i) (sa : S i a)
    : pi_subset S (update f i a).
  Proof.
    intro j. destruct (update_cases f i a j) as [e | [p e]].
    - exact (transport (S j) e^ (sf j)).
    - destruct p. exact (transport (S i) e^ sa).
  Qed.

  (** [merge f g l] changes [f] to [g] at the indices of the cylinders
      of [l], the last first. *)
  Fixpoint merge `{forall i, Open (X i)} (f g : forall i, X i) (l : list (cyl_index X))
    : forall i, X i
    := match l with
       | nil => f
       | cons j m => update (merge f g m) j.1 (g j.1)
       end.

  Context `{forall i, Open (X i)}.

  Lemma update_keep (k g : forall i, X i) (i : I) (l : list (cyl_index X))
    (ck : cylinder_meet X l k) (cg : cylinder_meet X l g)
    : cylinder_meet X l (update k i (g i)).
  Proof.
    induction l as [| [j [W oW]] l IH]; [exact tt |].
    refine (_, IH (snd ck) (snd cg)). cbn.
    destruct (update_cases k i (g i) j) as [e | [p e]].
    - exact (transport W e^ (fst ck)).
    - destruct p. exact (transport W e^ (fst cg)).
  Qed.

  Lemma merge_cylinder (f g : forall i, X i) (l : list (cyl_index X))
    (c : cylinder_meet X l g)
    : cylinder_meet X l (merge f g l).
  Proof.
    induction l as [| [j [W oW]] l IH]; [exact tt |].
    refine (_, update_keep _ g j l (IH (snd c)) (snd c)). cbn.
    exact (transport W (update_same _ j (g j))^ (fst c)).
  Qed.

  Lemma merge_pi_subset (S : forall i, X i -> HProp) (f g : forall i, X i)
    (sf : pi_subset S f) (sg : pi_subset S g) (l : list (cyl_index X))
    : pi_subset S (merge f g l).
  Proof.
    induction l as [| j l IH]; [exact sf |].
    exact (update_pi_subset S _ IH j.1 (g j.1) (sg j.1)).
  Qed.

End Update.

(** * 3. Indexed products *)

Section Pi.

  Context `{PropResizing} `{Univalence} {I : Type} `{DecidablePaths I} (X : I -> Type)
    `{forall i, Open (X i)} `{forall i, IsTopology (X i)}.

  Lemma continuous_update (f : forall i, X i) (i : I)
    : @IsContinuous (X i) (forall j, X j) _ (open_pi X) (update X f i).
  Proof.
    refine (continuous_pi X _ _). intro j. unfold update. destruct (dec_paths i j) as [p | n].
    - destruct p. exact continuous_idmap.
    - exact (continuous_const (f j)).
  Qed.

  Context (S : forall i, X i -> HProp) (cS : forall i, IsPreconnected (S i))
    (U V : (forall i, X i) -> HProp)
    (oU : @is_open _ (open_pi X) U) (oV : @is_open _ (open_pi X) V)
    (cov : subset (pi_subset X S) (U ⊔ V))
    (disj : forall f, pi_subset X S f -> U f -> V f -> Empty).

  (** Within a split, changing one coordinate stays on the same side. *)
  Lemma preconnected_update (f : forall i, X i) (sf : pi_subset X S f) (u : U f)
    (i : I) (a : X i) (sa : S i a)
    : U (update X f i a).
  Proof.
    pose proof (continuous_update f i) as c.
    refine (preconnected_in (S i) (cS i) (preimage (update X f i) U)
              (preimage (update X f i) V) (continuous_preimage U oU)
              (continuous_preimage V oV) _ _ (f i) a (sf i) sa _).
    - exact (fun b sb => cov _ (update_pi_subset X S f sf i b sb)).
    - exact (fun b sb => disj _ (update_pi_subset X S f sf i b sb)).
    - exact (transport U (update_self X f i)^ u).
  Qed.

  Lemma merge_in (f g : forall i, X i) (sf : pi_subset X S f) (sg : pi_subset X S g)
    (u : U f) (l : list (cyl_index X))
    : U (merge X f g l).
  Proof.
    induction l as [| j l IH]; [exact u |].
    exact (preconnected_update _ (merge_pi_subset X S f g sf sg l) IH j.1 (g j.1) (sg j.1)).
  Qed.

End Pi.

Theorem preconnected_pi `{PropResizing} `{Univalence} {I : Type} `{DecidablePaths I}
  (X : I -> Type) `{forall i, Open (X i)} `{forall i, IsTopology (X i)}
  (S : forall i, X i -> HProp) (cS : forall i, IsPreconnected (S i))
  : @IsPreconnected (forall i, X i) (open_pi X) (pi_subset X S).
Proof.
  intros U V oU oV cov disj f g sf sg u v.
  pose proof (oV g v) as w. strip_truncations. destruct w as [l [c s]].
  exact (disj (merge X f g l) (merge_pi_subset X S f g sf sg l)
           (merge_in X S cS U V oU oV cov disj f g sf sg u l)
           (s _ (merge_cylinder X f g l c))).
Qed.

(** That [pi_subset X S] is inhabited when each [S i] is would take
    choice over [I], so it is a hypothesis. *)
Corollary connected_pi `{PropResizing} `{Univalence} {I : Type} `{DecidablePaths I}
  (X : I -> Type) `{forall i, Open (X i)} `{forall i, IsTopology (X i)}
  (S : forall i, X i -> HProp) (cS : forall i, IsPreconnected (S i))
  (n : merely {f : forall i, X i & pi_subset X S f})
  : @IsConnectedSubset (forall i, X i) (open_pi X) (pi_subset X S).
Proof. exact (n, preconnected_pi X S cS). Qed.

(** * 4. Examples *)

Example pi_subset_at `{Funext} {I : Type} (X : I -> Type) (S : forall i, X i -> HProp)
  (f : forall i, X i)
  : pi_subset X S f = Build_HProp (forall i, S i (f i))
  := idpath.

Example update_bool_at : update (fun _ : Bool => nat) (fun _ => 0%nat) true 5%nat true = 5%nat
  := idpath.

Example update_bool_other : update (fun _ : Bool => nat) (fun _ => 0%nat) true 5%nat false = 0%nat
  := idpath.

Example merge_nil {I : Type} `{DecidablePaths I} (X : I -> Type) `{forall i, Open (X i)}
  (f g : forall i, X i)
  : merge X f g nil = f
  := idpath.
