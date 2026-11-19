(** Algebras of real functions and their uniform closures. A predicate
    [A] on the real functions on a type [X] is a function algebra
    ([IsFunctionAlgebra A]) when it contains the constants and is closed
    under pointwise sums and products; it is then closed under constant
    multiples, negations, differences, and composition with polynomial
    functions ([falg_polyfun]). Its uniform closure ([uniform_closure A])
    holds of the functions approximated by members of [A] within every
    [e > 0] at every point; it contains [A], is closed under sums and
    constant multiples, and is closed ([uniform_closure_closed]): a
    function approximated by members of the closure is in it. [A]
    separates points ([separates_points A]) when any two distinct points
    have distinct values under some member; under [ExcludedMiddle], such
    an [A] takes any prescribed values of a function at any two points
    ([falg_interpolate]).

    Original, following Rudin, Principles of Mathematical Analysis,
    7.28 to 7.31, for the definitions and the two-point interpolation.

    Contents:
    1. Function algebras
    2. Polynomial functions of members
    3. The uniform closure
    4. Separating points and two-point interpolation
    5. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import PolyFun.

Local Open Scope hierarchy_scope.

(** * 1. Function algebras *)

Class IsFunctionAlgebra {X : Type} (A : (X -> R) -> HProp) := {
  falg_const : forall c : R, A (fun _ => c) ;
  falg_plus : forall f g : X -> R, A f -> A g -> A (fun x => f x + g x) ;
  falg_mult : forall f g : X -> R, A f -> A g -> A (fun x => f x * g x) }.

Section FunctionAlgebra.

  Lemma falg_ext
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp)
      (f g : X -> R) (e : forall x, f x = g x) : A f -> A g.
  Proof. exact (transport A (path_forall f g e)). Qed.

  Lemma falg_scal
      {X : Type} (A : (X -> R) -> HProp) `{IsFunctionAlgebra0 : !IsFunctionAlgebra A}
      (c : R) (f : X -> R) : A f -> A (fun x => c * f x).
  Proof. exact (falg_mult _ f (falg_const c)). Qed.

  Lemma falg_opp `{ua : Univalence}
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp) `{IsFunctionAlgebra0 : !IsFunctionAlgebra A}
      (f : X -> R) : A f -> A (fun x => - f x).
  Proof.
    intros hf. refine (falg_ext A _ _ _ (falg_scal A (- (1 : R)) f hf)). intros x. cring_paths.
  Qed.

  Lemma falg_minus `{ua : Univalence}
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp) `{IsFunctionAlgebra0 : !IsFunctionAlgebra A}
      (f g : X -> R) : A f -> A g -> A (fun x => f x - g x).
  Proof. intros hf hg. exact (falg_plus f _ hf (falg_opp A g hg)). Qed.

  (** * 2. Polynomial functions of members *)

  Lemma falg_polyfun
      {X : Type} (A : (X -> R) -> HProp) `{IsFunctionAlgebra0 : !IsFunctionAlgebra A}
      (p : R -> R) (hp : IsPolyFun p) (f : X -> R) : A f -> A (fun x => p (f x)).
  Proof.
    intros hf. induction hp as [c | | g1 g2 _ IH1 _ IH2 | g1 g2 _ IH1 _ IH2].
    - exact (falg_const c).
    - exact hf.
    - exact (falg_plus _ _ IH1 IH2).
    - exact (falg_mult _ _ IH1 IH2).
  Qed.

  (** * 3. The uniform closure *)

  Definition uniform_closure `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp) (f : X -> R) : HProp
    := Build_HProp (forall e : R, 0 < e
                    -> merely {g : X -> R & (A g * forall x, Rabs (g x - f x) < e)%type}).

  Lemma uniform_closure_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp) (f g : X -> R) (e : forall x, f x = g x)
    : uniform_closure A f -> (uniform_closure A) g.
  Proof. exact (transport (uniform_closure A) (path_forall f g e)). Qed.

  Lemma uniform_closure_member `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp) (f : X -> R) : A f -> (uniform_closure A) f.
  Proof.
    intros hf e p. refine (tr (f; (hf, fun x => _))).
    assert (e1 : f x - f x = 0) by cring_paths. rewrite e1, Rabs_R0. exact p.
  Qed.

  Lemma uniform_closure_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp) `{IsFunctionAlgebra0 : !IsFunctionAlgebra A}
      (f g : X -> R) (hf : uniform_closure A f) (hg : uniform_closure A g)
    : uniform_closure A (fun x => f x + g x).
  Proof.
    intros e p. assert (p2 : 0 < e / 2) by linarith.
    pose proof (hf _ p2) as a. pose proof (hg _ p2) as b. strip_truncations.
    destruct a as [a [ha ea]], b as [b [hb eb]].
    refine (tr (fun x => a x + b x; (falg_plus _ _ ha hb, fun x => _))).
    pose proof (ea x). pose proof (eb x). pose proof (Rabs_triang (a x - f x) (b x - g x)).
    assert (e1 : a x + b x - (f x + g x) = a x - f x + (b x - g x)) by cring_paths.
    rewrite e1. linarith.
  Qed.

  Lemma uniform_closure_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp) `{IsFunctionAlgebra0 : !IsFunctionAlgebra A}
      (c : R) (f : X -> R) (hf : uniform_closure A f)
    : uniform_closure A (fun x => c * f x).
  Proof.
    intros e p. pose proof (Rabs_pos c) as hc. assert (k : 0 < Rabs c + 1) by linarith.
    pose proof (hf _ (Rdiv_pos _ _ p k)) as a. strip_truncations. destruct a as [a [ha ea]].
    refine (tr (fun x => c * a x; (falg_scal A c a ha, fun x => _))).
    pose proof (Rmult_lt_compat_l _ _ _ k (ea x)) as h1.
    assert (e1 : (Rabs c + 1) * (e / (Rabs c + 1)) = e) by (cfield_paths; exact (Rlt_neq _ k)).
    assert (e2 : (Rabs c + 1) * Rabs (a x - f x) = Rabs c * Rabs (a x - f x) + Rabs (a x - f x))
      by cring_paths.
    assert (e3 : c * a x - c * f x = c * (a x - f x)) by cring_paths.
    rewrite e1, e2 in h1. rewrite e3, Rabs_mult. pose proof (Rabs_pos (a x - f x)). linarith.
  Qed.

  Theorem uniform_closure_closed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp) (f : X -> R)
    (h : forall e : R, 0 < e
         -> merely {g : X -> R & (uniform_closure A g * forall x, Rabs (g x - f x) < e)%type})
    : uniform_closure A f.
  Proof.
    intros e p. assert (p2 : 0 < e / 2) by linarith.
    pose proof (h _ p2) as a. strip_truncations. destruct a as [g [hg eg]].
    pose proof (hg _ p2) as b. strip_truncations. destruct b as [b [hb eb]].
    refine (tr (b; (hb, fun x => _))).
    pose proof (eg x). pose proof (eb x). pose proof (Rabs_triang (b x - g x) (g x - f x)).
    assert (e1 : b x - f x = b x - g x + (g x - f x)) by cring_paths.
    rewrite e1. linarith.
  Qed.

  (** * 4. Separating points and two-point interpolation *)

  Definition separates_points {X : Type} (A : (X -> R) -> HProp) : Type
    := forall x y : X, x <> y -> merely {g : X -> R & (A g * (g x <> g y))%type}.

  Lemma falg_interpolate_ne `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp) `{IsFunctionAlgebra0 : !IsFunctionAlgebra A}
      (f : X -> R) (x y : X) (g : X -> R) (hg : A g) (ne : g x <> g y)
    : {h : X -> R & (A h * (h x = f x) * (h y = f y))%type}.
  Proof.
    assert (nz : g y - g x <> 0).
    { intros r'. refine (Empty_rec (ne _)).
      assert (e1 : g y = g y - g x + g x) by cring_paths. rewrite r' in e1.
      refine (e1 @ _)^. cring_paths. }
    exists (fun t => f x + (f y - f x) / (g y - g x) * (g t - g x)). refine (_, _, _).
    - exact (falg_plus _ _ (falg_const _) (falg_scal A _ _ (falg_minus A _ _ hg (falg_const _)))).
    - cring_paths.
    - cfield_paths. exact nz.
  Qed.

  Theorem falg_interpolate `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {X : Type} (A : (X -> R) -> HProp) `{IsFunctionAlgebra0 : !IsFunctionAlgebra A}
      (sep : separates_points A) (f : X -> R) (x y : X)
    : merely {h : X -> R & (A h * (h x = f x) * (h y = f y))%type}.
  Proof.
    destruct (LEM (merely (x = y)) _) as [e | n].
    - strip_truncations. destruct e. exact (tr ((fun _ => f x); (falg_const _, idpath, idpath))).
    - pose proof (sep x y (fun e => n (tr e))) as s. strip_truncations. destruct s as [g [hg ne]].
      exact (tr (falg_interpolate_ne A f x y g hg ne)).
  Qed.

End FunctionAlgebra.

(** * 5. Examples *)

Example uniform_closure_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (A : (X -> R) -> HProp) (f : X -> R)
  : uniform_closure A f
    = Build_HProp (forall e : R, 0 < e
                   -> merely {g : X -> R & (A g * forall x, Rabs (g x - f x) < e)%type})
  := idpath.

Example separates_points_at {X : Type} (A : (X -> R) -> HProp)
  : separates_points A = forall x y : X, x <> y -> merely {g : X -> R & (A g * (g x <> g y))%type}
  := idpath.

(** The polynomial functions on [R] form a function algebra, and it
    separates points: the identity does. *)

Global Instance isfunctionalgebra_polyfun : IsFunctionAlgebra (fun f => Build_HProp (merely (IsPolyFun f))).
Proof.
  split.
  - intros c. exact (tr (polyfun_const c)).
  - intros f g hf hg. strip_truncations. exact (tr (polyfun_plus _ _ hf hg)).
  - intros f g hf hg. strip_truncations. exact (tr (polyfun_mult _ _ hf hg)).
Defined. (* data: an instance whose fields are computed with *)

Example separates_points_polyfun : separates_points (fun f => Build_HProp (merely (IsPolyFun f)))
  := fun x y ne => tr (idmap; (tr polyfun_id, ne)).
