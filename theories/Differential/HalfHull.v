(** A subset of the half-space open in it is an open set of [Rⁿ⁺¹] cut by the half-space, and
    smoothness on it can be read locally. For [A] with [IsOpenHalf A], [half_hull A] is the union of
    the balls whose part in the half-space lies in [A]; it is open ([isopenvec_half_hull]), it
    contains [A] ([half_hull_self]), and it meets the half-space in [A] ([half_hull_half]). A real
    function is smooth on [A] ([IsSmoothHalfFun]) when near each point it is the restriction of a
    smooth function; constants, products and differences are ([issmoothhalffun_const],
    [issmoothhalffun_mult], [issmoothhalffun_one_minus]), a smooth function after a smooth map is
    ([issmoothhalffun_compose]), and it is enough to know it on half-open neighbourhoods
    ([issmoothhalffun_local]). A half-open set holds a closed half-ball around each point
    ([half_ball_inside]).

    Original, the scalar case of [Differential/HalfSpace]'s [IsSmoothHalf], following Michor,
    *Topics in Differential Geometry* (2008), author's PDF, 10.8 (p. 128): an extension near each
    point, for his one extension on a neighbourhood of the domain, as [Differential/HalfSpace] says.

    Contents:
    1. The open set around a half-open set
    2. Smooth functions on a half-open set
    3. Closed half-balls

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Differential Require Import CkOn SmoothOn Atlas SmoothPlateau HalfSpace ClosedBall
  BumpCover.

Local Open Scope hierarchy_scope.

Section HalfHull.

  Context `{Funext} {n : nat}.

  Local Notation vec := (fvec (R := R) n.+1).

  (** * 1. The open set around a half-open set *)

  Definition half_hull `{ua : Univalence} (A : vec -> HProp) : vec -> HProp
    := fun x => Build_HProp (merely {y : vec & {r : R
         & prod (prod (A y) (0 < r))
             (prod (forall k, dot k k < r -> halfspace n (y + k) -> A (y + k))
                (dot (x - y) (x - y) < r))}}).

  Lemma isopenvec_half_hull `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) : IsOpenVec (half_hull A).
  Proof.
    intros x hx. pose proof hx as h. strip_truncations. destruct h as [y [r [[ay pr] [hb hd]]]].
    pose proof (near_open y r x hd) as hn. strip_truncations. destruct hn as [s [ps hs]].
    refine (tr (s; (ps, fun k hk => tr (y; (r; ((ay, pr), (hb, hs k hk))))))).
  Qed.

  Lemma half_hull_self `{ua : Univalence}
      (A : vec -> HProp) (oA : IsOpenHalf A) (x : vec) (ax : A x)
    : half_hull A x.
  Proof.
    pose proof (snd oA x ax) as h. strip_truncations. destruct h as [r [pr hr]].
    refine (tr (x; (r; ((ax, pr), (hr, _))))).
    assert (e : x - x = 0).
    { apply path_forall; intro k. change (x k + - x k = 0). cring_paths. }
    rewrite e, dot_zero_l. exact pr.
  Qed.

  Lemma half_hull_half `{ua : Univalence}
      (A : vec -> HProp) (x : vec) (hx : half_hull A x) (hs : halfspace n x)
    : A x.
  Proof.
    strip_truncations. destruct hx as [y [r [[_ _] [hb hd]]]].
    assert (e : y + (x - y) = x).
    { apply path_forall; intro k. change (y k + (x k + - y k) = x k). cring_paths. }
    pose proof (hb (x - y) hd) as h. rewrite e in h. exact (h hs).
  Qed.

  (** On the half-space, the hull is [A]. *)
  Example half_hull_at `{ua : Univalence}
      (A : vec -> HProp) (oA : IsOpenHalf A) (x : vec) (hs : halfspace n x)
    : half_hull A x <-> A x
    := (fun h => half_hull_half A x h hs, half_hull_self A oA x).

  (** * 2. Smooth functions on a half-open set *)

  (** Near each point of [A], [g] is the restriction of a smooth function. *)
  Definition IsSmoothHalfFun `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (g : vec -> R) : Type
    := forall y, A y -> merely {W : vec -> HProp & {G : vec -> R
         & prod (prod (IsOpenVec W) (W y))
             (prod (IsSmoothOn W G) (forall z, W z -> A z -> G z = g z))}}.

  Lemma issmoothhalffun_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (c : R) : IsSmoothHalfFun A (fun _ => c).
  Proof.
    intros y _. refine (tr ((fun _ => Build_HProp Unit); ((fun _ => c); ((isopenvec_full, tt), _)))).
    exact (issmoothon_const _ isopenvec_full c, fun _ _ _ => idpath).
  Qed.

  Lemma issmoothhalffun_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (f g : vec -> R) (hf : IsSmoothHalfFun A f)
    (hg : IsSmoothHalfFun A g) : IsSmoothHalfFun A (fun y => f y * g y).
  Proof.
    intros y ay. pose proof (hf y ay) as h1. pose proof (hg y ay) as h2. strip_truncations.
    destruct h1 as [W [F [[oW wy] [sF eF]]]], h2 as [W' [G [[oW' wy'] [sG eG]]]].
    pose proof (isopenvec_meet W W' oW oW') as oV.
    refine (tr (W ⊓ W'; (fun z => F z * G z; ((oV, (wy, wy')), (_, _))))).
    - exact (issmoothon_mult _ oV F G (issmoothon_subset W _ (fun z hz => fst hz) F sF)
               (issmoothon_subset W' _ (fun z hz => snd hz) G sG)).
    - intros z [wz wz'] az. rewrite (eF z wz az), (eG z wz' az). reflexivity.
  Qed.

  Lemma issmoothhalffun_one_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (g : vec -> R) (hg : IsSmoothHalfFun A g)
    : IsSmoothHalfFun A (fun y => 1 - g y).
  Proof.
    intros y ay. pose proof (hg y ay) as h. strip_truncations.
    destruct h as [W [G [[oW wy] [sG eG]]]].
    refine (tr (W; (fun z => 1 + (- 1) * G z; ((oW, wy), (_, _))))).
    - exact (issmoothon_plus _ oW _ _ (issmoothon_const _ oW 1)
               (issmoothon_mult _ oW _ _ (issmoothon_const _ oW (- 1)) sG)).
    - intros z wz az. rewrite (eG z wz az). cring_paths.
  Qed.

  (** A smooth function of [Rᵐ] after a smooth map. *)
  Lemma issmoothhalffun_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      {m : nat} (A : vec -> HProp) (T : vec -> fvec (R := R) m)
    (hT : IsSmoothHalf A T) (G : fvec (R := R) m -> R)
    (hG : IsSmoothOn (fun _ => Build_HProp Unit) G) : IsSmoothHalfFun A (fun y => G (T y)).
  Proof.
    intros y ay. refine (Trunc_functor (-1) _ (hT y ay)). intros [W [F [[oW wy] [sF eF]]]].
    refine (W; (fun z => G (F z); ((oW, wy), (_, fun z wz az => ap G (eF z wz az))))).
    exact (issmoothon_compose W oW _ isopenvec_full F G (fun _ _ => tt) sF hG).
  Qed.

  (** It is enough to know [g] on a half-open neighbourhood of each point. *)
  Theorem issmoothhalffun_local `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (g : vec -> R)
    (h : forall y, A y -> merely {O : vec -> HProp & {g' : vec -> R
           & prod (prod (IsOpenHalf O) (O y))
               (prod (IsSmoothHalfFun O g') (forall z, O z -> g' z = g z))}})
    (sA : forall y, A y -> halfspace n y)
    : IsSmoothHalfFun A g.
  Proof.
    intros y ay. pose proof (h y ay) as c. strip_truncations.
    destruct c as [O [g' [[oO oy] [sg eg]]]].
    pose proof (sg y oy) as c. strip_truncations. destruct c as [W [G [[oW wy] [sG eG]]]].
    pose proof (isopenvec_meet W (half_hull O) oW (isopenvec_half_hull O)) as oV.
    refine (tr (W ⊓ half_hull O; (G; ((oV, (wy, half_hull_self O oO y oy)), (_, _))))).
    - exact (issmoothon_subset W _ (fun z hz => fst hz) G sG).
    - intros z [wz hz] az. pose proof (half_hull_half O z hz (sA z az)) as oz.
      exact (eG z wz oz @ eg z oz).
  Qed.

  (** * 3. Closed half-balls *)

  Definition half_ball `{ua : Univalence} (c : vec) (r : R) : vec -> HProp
    := vec_closed_ball c r ⊓ halfspace n.

  Example half_ball_at `{ua : Univalence} (c y : vec) (r : R)
    : half_ball c r y = (vec_closed_ball c r ⊓ halfspace n) y
    := idpath.

  Lemma half_ball_inside `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (oA : IsOpenHalf A) (y : vec) (ay : A y)
    : merely {r : R & prod (0 < r) (subset (half_ball y r) A)}.
  Proof.
    pose proof (snd oA y ay) as h. strip_truncations. destruct h as [e [pe he]].
    destruct (small_radius e pe) as [r [pr rr]].
    refine (tr (r; (pr, fun x hx => _))).
    assert (s : y + (x - y) = x).
    { apply path_forall; intro k. change (y k + (x k + - y k) = x k). cring_paths. }
    pose proof (he (x - y) (Rle_lt_trans _ _ _ (fst hx) rr)) as q. rewrite s in q.
    exact (q (snd hx)).
  Qed.

End HalfHull.
