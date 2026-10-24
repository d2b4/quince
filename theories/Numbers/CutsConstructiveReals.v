(** Dedekind cuts are the constructive reals, under [Univalence] alone.
    Over the constructive ordered field of CutsConstructiveField, the
    rationals of the field are the rational cuts, closeness reads off
    rational points, the field is Archimedean in the rationals' form
    (the HoTT Book's Theorem 11.2.6), and every Cauchy approximation
    has a limit (Definition 11.2.10, Theorem 11.2.12), built as the Book
    builds it: [q] is lower for the limit when some [q + ε + θ] is lower
    for [x_ε]. So the cuts are an instance of Numbers/ConstructiveReals'
    interface. No excluded middle is used: the limit's predicates
    quantify over positive rationals only, unlike CutsComplete's least
    upper bound, which quantifies over cuts.

    Original. The statements are the HoTT Book's (first edition,
    current online build, section 11.2.1-11.2.2, pp. 379-381: Theorem
    11.2.6, Definition 11.2.10 and Theorem 11.2.12), cited for their
    statements only; the proofs are written fresh, by the route of
    docs/hints/02-numbers.md, the limit's closeness through CutsApprox's
    [cut_approx] in place of the Book's density argument.

    Contents:
    1. The rationals of the field
    2. Closeness and the Archimedean property
    3. The limit of a Cauchy approximation
    4. The constructive reals
    5. Examples

    Layer: Numbers.
    Dependencies: Int, IntRing, Rationals, RationalsOrderedField, RationalsTactic,
    Linarith, OfInt, OfQ, OfQConstructive, QPos, Premetric, ConstructiveReals,
    Cuts, CutsAdd, CutsMult, CutsOrder, CutsApprox, CutsRing,
    CutsApart, CutsMinMax, CutsApartRing, CutsConstructiveField,
    CutsRationals, Hierarchy Operations, Notations, Monoid, Ring,
    ConstructiveField, ConstructiveOrderedField; HoTT Basics, Types,
    Truncations, Colimits.Quotient, Spaces.Int.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring ConstructiveField
  ConstructiveOrderedField.
From Quince.Numbers Require Import Int IntRing Rationals RationalsOrderedField RationalsTactic
  Linarith OfInt OfQ OfQConstructive QPos Premetric ConstructiveReals Cuts CutsAdd CutsMult
  CutsOrder CutsApprox CutsRing CutsApart CutsMinMax CutsApartRing CutsConstructiveField
  CutsRationals.
Local Open Scope hierarchy_scope.

(** * 1. The rationals of the field *)

Lemma Q_frac_mult_den (n d : Int) (p : int_pos d) : frac n d p * of_int d = of_int n.
Proof.
  rewrite (Q_of_int_frac n), (Q_of_int_frac d).
  apply qglue. frac_simpl. int_ring.
Qed.

Section ConstructiveReals.

  Context `{Univalence}.

  (** The field's image of a rational is its rational cut. *)
  Lemma cof_of_Q_cut (q : Q) : cof_of_Q q = Q_cut q.
  Proof.
    revert q. srapply Quotient_ind_hprop. intros [n d p].
    change (of_int n * recip (of_int d) (cof_of_int_den_apart (Build_Frac n d p))
            = Q_cut (frac n d p)).
    assert (e : of_int (A := Cut) n = Q_cut (frac n d p) * of_int d).
    { rewrite !of_int_cut. exact (ap Q_cut (Q_frac_mult_den n d p)^ @ Q_cut_mult _ _). }
    rewrite e. generalize (cof_of_int_den_apart (Build_Frac n d p)). intro a.
    refine ((sg_assoc (op := mult) _ _ _)^ @ _).
    exact (ap (mult _) (field_recip_r _ a) @ monoid_unit_r _).
  Qed.

  (** * 2. Closeness and the Archimedean property *)

  (** [a < b + e] holds when a rational upper for [a] has its shift by
      [- e] lower for [b]. *)
  Lemma lt_plus_Q_cut (e : Q) (a b : Cut)
    : a < b + cof_of_Q e <-> merely {r : Q & prod (upper a r) (lower b (r - e))}.
  Proof.
    rewrite cof_of_Q_cut. split.
    - intro h. refine (Trunc_functor (-1) _ h). intros [r [u l]].
      exact (r; (u, fst (lower_plus_Q_cut b e r) l)).
    - intro h. refine (Trunc_functor (-1) _ h). intros [r [u l]].
      exact (r; (u, snd (lower_plus_Q_cut b e r) l)).
  Qed.

  Lemma close_cut (e : Q) (a b : Cut)
    : close e a b
      <-> prod (merely {r : Q & prod (upper a r) (lower b (r - e))})
               (merely {r : Q & prod (upper b r) (lower a (r - e))}).
  Proof.
    split.
    - intros [c c']. exact (fst (lt_plus_Q_cut e a b) c, fst (lt_plus_Q_cut e b a) c').
    - intros [c c']. exact (snd (lt_plus_Q_cut e a b) c, snd (lt_plus_Q_cut e b a) c').
  Qed.

  (** The HoTT Book's Theorem 11.2.6. *)
  Theorem iscofarchimedean_cut : IsCofArchimedean Cut.
  Proof.
    intros a b h. refine (Trunc_functor (-1) _ h). intros [q [u l]].
    exists q. rewrite cof_of_Q_cut.
    exact (fst (upper_iff_lt_Q_cut a q) u, fst (lower_iff_Q_cut_lt b q) l).
  Qed.

  (** * 3. The limit of a Cauchy approximation *)

  Definition lim_lower (x : Approximation Cut) (q : Q) : HProp
    := Build_HProp (merely {e : Qpos & {t : Qpos & lower (x e) (q + e.1 + t.1)}}).

  Definition lim_upper (x : Approximation Cut) (r : Q) : HProp
    := Build_HProp (merely {e : Qpos & {t : Qpos & upper (x e) (r - e.1 - t.1)}}).

  Lemma lim_disjoint (x : Approximation Cut) (q : Q)
    : lim_lower x q -> lim_upper x q -> Empty.
  Proof.
    intros hl hu. refine (Trunc_rec _ hl). intros [e [t l]].
    refine (Trunc_rec _ hu). intros [d [s u]].
    refine (Trunc_rec _ (fst (fst (close_cut _ _ _) (approx_within x e d)))). intros [r [ur lr]].
    pose proof (lower_lt_upper _ _ _ l ur) as h1.
    pose proof (lower_lt_upper _ _ _ lr u) as h2.
    pose proof (t.2 : 0 < t.1). pose proof (s.2 : 0 < s.1). cbn in h2. linarith.
  Qed.

  Lemma lim_located (x : Approximation Cut) (q r : Q) (p : q < r)
    : merely (lim_lower x q + lim_upper x r).
  Proof.
    assert (pe : 0 < (r - q) / 8) by linarith.
    set (e := ((r - q) / 8; pe) : Qpos).
    assert (pl : q + 3 * e.1 < r - 3 * e.1) by (cbn; linarith).
    refine (Trunc_functor (-1) _ (cut_located (x e) _ _ pl)). intros [l | u].
    - left. apply tr. exists e, e. refine (lower_down _ _ _ _ l). cbn; linarith.
    - right. apply tr. exists e, e. refine (upper_up _ _ _ _ u). cbn; linarith.
  Qed.

  Definition cut_lim (x : Approximation Cut) : Cut.
  Proof.
    snapply (Build_Cut (lim_lower x) (lim_upper x)).
    - refine (Trunc_functor (-1) _ (cut_lower_inhabited (x qpos_one))). intros [c l].
      exists (c - 3). apply tr. exists qpos_one, qpos_one.
      refine (lower_down _ _ _ _ l). cbn; linarith.
    - refine (Trunc_functor (-1) _ (cut_upper_inhabited (x qpos_one))). intros [c u].
      exists (c + 3). apply tr. exists qpos_one, qpos_one.
      refine (upper_up _ _ _ _ u). cbn; linarith.
    - intro q. split.
      + intro h. refine (Trunc_functor (-1) _ h). intros [e [t l]].
        pose proof (t.2 : 0 < t.1). assert (pt : 0 < t.1 / 2) by linarith.
        exists (q + t.1 / 4). refine (_, tr (e; ((t.1 / 2; pt); _))); cbn.
        * linarith.
        * refine (lower_down _ _ _ _ l). linarith.
      + intro h. refine (Trunc_rec _ h). intros [r [p h']].
        refine (Trunc_functor (-1) _ h'). intros [e [t l]].
        exists e, t. refine (lower_down _ _ _ _ l). linarith.
    - intro r. split.
      + intro h. refine (Trunc_functor (-1) _ h). intros [e [t u]].
        pose proof (t.2 : 0 < t.1). assert (pt : 0 < t.1 / 2) by linarith.
        exists (r - t.1 / 4). refine (_, tr (e; ((t.1 / 2; pt); _))); cbn.
        * linarith.
        * refine (upper_up _ _ _ _ u). linarith.
      + intro h. refine (Trunc_rec _ h). intros [q [p h']].
        refine (Trunc_functor (-1) _ h'). intros [e [t u]].
        exists e, t. refine (upper_up _ _ _ _ u). linarith.
    - exact (lim_disjoint x).
    - exact (lim_located x).
  Defined. (* data: its value is computed with *)

  Definition cut_lim_lower (x : Approximation Cut) (q : Q)
    : lower (cut_lim x) q = lim_lower x q
    := idpath.

  (** The HoTT Book's Theorem 11.2.12: a narrow interval around [x_d]
      (CutsApprox's [cut_approx]) puts rational points of the limit on
      either side of it. *)
  Theorem islimit_cut_lim (x : Approximation Cut) : IsApproxLimit x (cut_lim x).
  Proof.
    intros e d. apply (snd (close_cut _ _ _)).
    pose proof (e.2 : 0 < e.1). pose proof (d.2 : 0 < d.1).
    assert (pe : 0 < e.1 / 2) by linarith.
    assert (pt : 0 < e.1 / 4) by linarith.
    refine (Trunc_rec _ (cut_approx (x d) (e.1 / 2) pe)). intros [c [l u]].
    split; apply tr.
    - exists (c + 5 * e.1 / 8). split.
      + refine (upper_up _ _ _ _ u). linarith.
      + apply tr. exists d, (e.1 / 4; pt). refine (lower_down _ _ _ _ l). cbn; linarith.
    - exists (c + 7 * e.1 / 8 + d.1). split.
      + apply tr. exists d, (e.1 / 4; pt). refine (upper_up _ _ _ _ u). cbn; linarith.
      + refine (lower_down _ _ _ _ l). cbn; linarith.
  Qed.

  (** * 4. The constructive reals *)

  Global Instance isconstructivereals_cut : IsConstructiveReals Cut.
  Proof.
    snapply Build_IsConstructiveReals.
    - exact isconstructiveorderedfield_cut.
    - exact iscofarchimedean_cut.
    - intro x. exact (cut_lim x; islimit_cut_lim x).
  Defined. (* data: its limit is computed with *)

End ConstructiveReals.

(** * 5. Examples *)

(** The constant approximation at a cut, its closeness that of the
    field. *)
Local Definition const_cut `{Univalence} `{Funext} (a : Cut) : Approximation Cut
  := @const_approximation Cut _ ispremetric_cr a.

(** The limit of the constant approximation at the cut of zero has
    [- 3] in its lower cut and [3] in its upper cut. *)
Example cut_lim_const_lower `{Univalence} `{Funext}
  : lower (cut_lim (const_cut (Q_cut 0))) (- 3).
Proof.
  apply tr. exists qpos_one, qpos_one. cbn. linarith.
Qed.

Example cut_lim_const_upper `{Univalence} `{Funext}
  : upper (cut_lim (const_cut (Q_cut 0))) 3.
Proof.
  apply tr. exists qpos_one, qpos_one. cbn. linarith.
Qed.

(** In the cuts the limit of a constant approximation is its value. *)
Example cr_limit_const_cut `{Univalence} `{Funext}
  : (cr_limit (const_cut (Q_cut 0))).1 = Q_cut 0
  := cr_limit_const (Q_cut 0).

(** Closeness of rational cuts at [1]: [0] and [1/2]. *)
Example close_cut_zero_half `{Univalence} : close 1 (Q_cut 0) (Q_cut (1 / 2)).
Proof.
  apply (snd (close_cut _ _ _)). split; apply tr.
  - exists (1 / 4). split; cbn; linarith.
  - exists (3 / 4). split; cbn; linarith.
Qed.
