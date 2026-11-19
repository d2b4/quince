(** The reflection of one coordinate. Fix a coordinate [r]; [reflect_coord b]
    changes its sign when [b] is [false] and is the identity when [b] is [true]
    ([reflect_coord], [flip_coord] its factor on each coordinate). It is an
    involution ([reflect_coord_reflect_coord]) preserving [dot], so open sets
    pull back to open sets ([isopenvec_reflect_coord]); it is smooth
    ([issmoothmap_reflect_coord]). Scaling row and column [r] of a matrix by two
    signs scales its determinant by them ([det_flip_coord]). A real with square
    [1] is the sign of some [b] ([sign_of_square]), and two such reals less than
    [1] apart in square are equal ([sign_near]).

    Original, over [LinearAlgebra/Determinant] and [Differential/Orientation]; the
    tool of [Differential/OrientationAtlas], where Michor's 10.7 is cited.

    Contents:
    1. The reflection
    2. Signs

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import DotProduct Determinant.
From Quince.Analysis Require Import Derivatives PartialIncrement OpenVec.
From Quince.Differential Require Import CkOn SmoothOn Orientation.

Local Open Scope hierarchy_scope.

(** * 1. The reflection *)

Definition bool_sign (b : Bool) : R := if b then 1 else - (1).

Example bool_sign_false : bool_sign false = - (1) := idpath.

Lemma bool_sign_sq `{ua : Univalence} (b : Bool) : bool_sign b * bool_sign b = 1.
Proof. destruct b; cbn; cring_paths. Qed.

Section Reflect.

  (** The factor on coordinate [a]: the sign of [b] at [r], and [1] elsewhere. *)
  Definition flip_coord {n : nat} (r : Fin n) (b : Bool) (a : Fin n) : R
    := match dec_paths a r with inl _ => bool_sign b | inr _ => 1 end.

  Definition reflect_coord {n : nat} (r : Fin n) (b : Bool) (v : fvec (R := R) n) : fvec (R := R) n
    := fun a => (flip_coord r) b a * v a.

  Lemma flip_coord_here {n : nat} (r : Fin n) (b : Bool) : flip_coord r b r = bool_sign b.
  Proof. unfold flip_coord. destruct (dec_paths r r) as [_ | q]; [reflexivity | destruct (q idpath)]. Qed.

  Lemma flip_coord_there
      {n : nat} (r : Fin n) (b : Bool) (a : Fin n) (q : a <> r) : flip_coord r b a = 1.
  Proof. unfold flip_coord. destruct (dec_paths a r) as [p | _]; [destruct (q p) | reflexivity]. Qed.

  Example reflect_coord_false_at `{ua : Univalence}
      {n : nat} (r : Fin n) (v : fvec (R := R) n) : reflect_coord r false v r = - v r.
  Proof. unfold reflect_coord. rewrite (flip_coord_here r). cbn. cring_paths. Qed.

  Lemma flip_coord_sq `{ua : Univalence}
      {n : nat} (r : Fin n) (b : Bool) (a : Fin n) : flip_coord r b a * (flip_coord r) b a = 1.
  Proof. unfold flip_coord. destruct (dec_paths a r); [exact (bool_sign_sq b) | cring_paths]. Qed.

  Lemma reflect_coord_reflect_coord `{ua : Univalence}
      `{H : Funext} {n : nat} (r : Fin n)
      (b : Bool) (v : fvec (R := R) n) : reflect_coord r b (reflect_coord r b v) = v.
  Proof.
    apply path_forall; intro a. unfold reflect_coord.
    refine (_ @ ap (fun x => x * v a) (flip_coord_sq r b a) @ _); cring_paths.
  Qed.

  Lemma reflect_coord_plus `{ua : Univalence}
      `{H : Funext} {n : nat} (r : Fin n) (b : Bool) (y k : fvec (R := R) n)
    : reflect_coord r b (y + k) = (reflect_coord r) b y + (reflect_coord r) b k.
  Proof.
    apply path_forall; intro a.
    change (flip_coord r b a * (y a + k a) = (flip_coord r) b a * y a + (flip_coord r) b a * k a). cring_paths.
  Qed.

  Lemma dot_reflect_coord `{ua : Univalence}
      {n : nat} (r : Fin n)
      (b : Bool) (k : fvec (R := R) n) : dot (reflect_coord r b k) (reflect_coord r b k) = dot k k.
  Proof.
    apply sum_fin_ext; intro a. unfold reflect_coord.
    refine (_ @ ap (fun x => x * (k a * k a)) (flip_coord_sq r b a) @ _); cring_paths.
  Qed.

  Lemma isopenvec_reflect_coord `{ua : Univalence}
      `{H : Funext} {n : nat} (r : Fin n)
      (b : Bool) (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    : IsOpenVec (preimage (reflect_coord r b) W).
  Proof.
    intros y hy. pose proof (oW _ hy) as h. strip_truncations. destruct h as [e [he hb]].
    apply tr. exists e. refine (he, fun k hk => _).
    change (W (reflect_coord r b (y + k))). rewrite (reflect_coord_plus r). apply hb.
    rewrite (dot_reflect_coord r). exact hk.
  Qed.

  Lemma issmoothmap_reflect_coord `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (r : Fin n)
      (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (b : Bool)
    : IsSmoothMapOn U (reflect_coord r b).
  Proof.
    intro a.
    exact (issmoothon_mult U oU _ _ (issmoothon_const U oU (flip_coord r b a)) (issmoothon_coord U oU a)).
  Qed.

  (** Row and column [r] scaled by two signs. *)
  Theorem det_flip_coord `{ua : Univalence}
      `{H : Funext} {n : nat} (r : Fin n) (c b : Bool) (A : matrix (R := R) n n)
    : det (fun l k => (flip_coord r) c l * A l k * (flip_coord r) b k) = bool_sign c * det A * bool_sign b.
  Proof.
    refine (det_row_scale _ (fun l k => A l k * (flip_coord r) b k) r (bool_sign c) _ _ @ _).
    - intro k. rewrite (flip_coord_here r). cring_paths.
    - intros l q. apply path_forall; intro k. rewrite (flip_coord_there r c l q). cring_paths.
    - refine (ap (fun x => bool_sign c * x)
                ((det_transpose _)^ @ det_row_scale _ (fun k l => A l k) r (bool_sign b) _ _
                 @ ap (fun x => bool_sign b * x) (det_transpose A)) @ _).
      + intro l. rewrite (flip_coord_here r). cring_paths.
      + intros k q. apply path_forall; intro l. rewrite (flip_coord_there r b k q). cring_paths.
      + cring_paths.
  Qed.

  Lemma rpartial_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (c : R) (f : fvec (R := R) n -> R) (y : fvec (R := R) n) (j : Fin n) (l : R)
    (h : rpartial f y j l) : rpartial (fun z => c * f z) y j (c * l).
  Proof. exact (derivable_pt_lim_scal c _ 0 l h). Qed.

End Reflect.

(** * 2. Signs *)

(** A real with square [1] is the sign of some [b]. *)
Lemma sign_of_square `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : R) (ha : a * a = 1) : {b : Bool & a = bool_sign b}.
Proof.
  destruct (Rlt_trichotomy 0 a) as [[p | p] | p].
  - exists true. refine (sign_eq a 1 ha (bool_sign_sq true) _).
    assert (e : a * 1 = a) by cring_paths. rewrite e. exact p.
  - destruct R1_neq_R0. refine (ha^ @ _). rewrite <- p. cring_paths.
  - exists false. refine (sign_eq a (- (1)) ha (bool_sign_sq false) _).
    assert (e : a * - (1) = - a) by cring_paths. rewrite e. exact (Ropp_lt_0 _ p).
Qed.

(** Two signs less than [1] apart in square have a positive product. *)
Lemma sign_near `{lem : ExcludedMiddle} `{ua : Univalence}
    (a c : R) (ha : a * a = 1) (hc : c * c = 1) (q : (a - c) * (a - c) < 1)
  : a = c.
Proof.
  refine (sign_eq a c ha hc _).
  refine (Rmult_lt_reg_l 2 0 _ Rlt_0_2 _).
  assert (e0 : 2 * 0 = 0) by cring_paths. rewrite e0.
  assert (e : 2 * (a * c) = 1 + (1 - (a - c) * (a - c))).
  { transitivity ((a * a) + (c * c) - (a - c) * (a - c)); [cring_paths |].
    rewrite ha, hc. cring_paths. }
  rewrite e. exact (Rplus_lt_0_compat _ _ Rlt_0_1 (Rlt_minus_pos _ _ q)).
Qed.
