(** The complex derivative: [C_derivable_pt_lim f z l] says the difference
    quotient of [f] at [z] tends to [l], and [holomorphic_on U f f'] says
    [f'] is the derivative of [f] at every point of [U], as section 5
    passes a derivative in as a function. The derivative is unique and a
    differentiable map is continuous. The rules: constants, the identity,
    sums, opposites, products, the chain rule. Reciprocals, quotients,
    powers and polynomials are in Complex/CDerivativeRational.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First
    Course in Complex Analysis, edition 1.6 (August 2025), Definition
    2.2.1 (p. 26) and Proposition 2.2.5 (p. 27), read in the authors'
    PDF. The chain rule goes through the continuous slope [C_slope], as
    the map [φ] of that book's proof of Proposition 2.2.8 (p. 29, read on
    the rendered page) does, so [f (z + h) = f z] needs no separate case.

    Contents:
    1. The definitions
    2. Uniqueness and continuity
    3. Constants, the identity, sums, opposites, products
    4. The chain rule

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations Field CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import Complex ComplexModulus.
From Quince.Complex Require Import CLimit CLimitAlgebra.
Local Open Scope hierarchy_scope.

(** * 1. The definitions *)

Definition C_derivable_pt_lim `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (z l : C) : Type
  := C_limit (fun h => (f (z + h) - f z) / h) 0 l.

Definition Cdisc `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (r : R) (z : C) : Type := Cmod (z - c) < r.

Definition holomorphic_on `{lem : ExcludedMiddle} `{ua : Univalence}
  (U : C -> Type) (f f' : C -> C) : Type
  := forall z, U z -> C_derivable_pt_lim f z (f' z).

Example Cdisc_center `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (r : R) (hr : 0 < r) : Cdisc c r c.
Proof. unfold Cdisc. rewrite Cmod_sub_self. exact hr. Qed.

Lemma C_derivable_pt_lim_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : C -> C) (z l : C) (h : forall w, f w = g w)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z l.
Proof.
  apply C_limit_ext. intro k. rewrite (h (z + k)), (h z). reflexivity.
Qed.

(** * 2. Uniqueness and continuity *)

(** A derivative at [z] depends only on the map near [z]. *)
Lemma C_derivable_pt_lim_ball `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : C -> C) (z l : C) (d : R) (pd : 0 < d)
  (h : forall u, Cmod (u - z) < d -> f u = g u)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z l.
Proof.
  assert (ez : f z = g z) by (refine (h z _); rewrite Cmod_sub_self; exact pd).
  refine (C_limit_near_ext _ _ 0 _ _).
  refine (Cnear_mono _ _ _ (fun k Hk => _) (Cnear_ball 0 d pd)).
  change (Cmod (k - 0) < d) in Hk.
  assert (e : z + k - z = k - 0) by cring_paths.
  rewrite <- e in Hk.
  rewrite (h _ Hk), ez. reflexivity.
Qed.

Lemma C_derivable_pt_lim_unique `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z l m : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim f z m -> l = m.
Proof. apply C_limit_unique. Qed.

(** Off [0] a quotient times its denominator is its numerator. *)
Lemma Cdiv_mult_cancel `{lem : ExcludedMiddle} `{ua : Univalence}
  (a h : C) (n : h <> 0) : a / h * h = a.
Proof.
  transitivity (a * (h * / h)); [cring_paths |].
  rewrite (decfield_mult_inv h n). cring_paths.
Qed.

Lemma C_derivable_continuous `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z l : C)
  : C_derivable_pt_lim f z l -> C_continuous_at f z.
Proof.
  intro hf. apply C_limit_unshift.
  refine (C_limit_ext_off (fun h => f z + (f (z + h) - f z) / h * h) _ 0 _ _ _).
  { intros h n. rewrite (Cdiv_mult_cancel _ _ n). cring_paths. }
  refine (C_limit_value _ _ (f z + l * 0) _ _ _).
  { cring_paths. }
  exact (C_limit_plus _ _ _ _ _ (C_limit_const _ _) (C_limit_mult _ _ _ _ _ hf (C_limit_id 0))).
Qed.

(** * 3. Constants, the identity, sums, opposites, products *)

Lemma C_derivable_pt_lim_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c z : C) : C_derivable_pt_lim (fun _ => c) z 0.
Proof.
  refine (C_limit_ext (fun _ => 0) _ 0 0 _ (C_limit_const 0 0)).
  intro h. cring_paths.
Qed.

Lemma C_derivable_pt_lim_id `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) : C_derivable_pt_lim (fun w => w) z 1.
Proof.
  refine (C_limit_ext_off (fun _ => 1) _ 0 1 _ (C_limit_const 1 0)).
  intros h n. transitivity (h / h); [exact (decfield_mult_inv h n)^ | cring_paths].
Qed.

Lemma C_derivable_pt_lim_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : C -> C) (z l m : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z m
    -> C_derivable_pt_lim (fun w => f w + g w) z (l + m).
Proof.
  intros hf hg. refine (C_limit_ext _ _ 0 _ _ (C_limit_plus _ _ _ _ _ hf hg)).
  intro h. cring_paths.
Qed.

Lemma C_derivable_pt_lim_neg `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z l : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim (fun w => - f w) z (- l).
Proof.
  intro hf. refine (C_limit_ext _ _ 0 _ _ (C_limit_neg _ _ _ hf)).
  intro h. cring_paths.
Qed.

Lemma C_derivable_pt_lim_minus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : C -> C) (z l m : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z m
    -> C_derivable_pt_lim (fun w => f w - g w) z (l - m).
Proof.
  intros hf hg. exact (C_derivable_pt_lim_plus _ _ _ _ _ hf (C_derivable_pt_lim_neg _ _ _ hg)).
Qed.

Lemma C_derivable_pt_lim_mult `{lem : ExcludedMiddle} `{ua : Univalence} (f g : C -> C) (z l m : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z m
    -> C_derivable_pt_lim (fun w => f w * g w) z (l * g z + f z * m).
Proof.
  intros hf hg.
  pose proof (C_limit_shift _ _ _ (C_derivable_continuous g z m hg)) as cg.
  refine (C_limit_ext _ _ 0 _ _
            (C_limit_plus _ _ _ _ _ (C_limit_mult _ _ _ _ _ hf cg)
               (C_limit_mult _ _ _ _ _ (C_limit_const (f z) 0) hg))).
  intro h. cring_paths.
Qed.

Lemma C_derivable_pt_lim_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (f : C -> C) (z l : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim (fun w => c * f w) z (c * l).
Proof.
  intro hf.
  refine (C_limit_value _ _ _ _ _
            (C_derivable_pt_lim_mult _ _ z 0 l (C_derivable_pt_lim_const c z) hf)).
  cring_paths.
Qed.

(** * 4. The chain rule *)

(** The slope of [g] from [w0], with [m] as its value at [w0]. *)
Definition C_slope `{lem : ExcludedMiddle} `{ua : Univalence} (g : C -> C) (w0 m w : C) : C
  := match C_decpaths w w0 with
     | inl _ => m
     | inr _ => (g w - g w0) / (w - w0)
     end.

Example C_slope_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : C -> C) (w0 m : C) : C_slope g w0 m w0 = m.
Proof.
  unfold C_slope. destruct (C_decpaths w0 w0) as [_ | n]; [reflexivity | destruct (n idpath)].
Qed.

Lemma C_slope_off `{lem : ExcludedMiddle} `{ua : Univalence} (g : C -> C) (w0 m w : C) (n : w <> w0)
  : C_slope g w0 m w = (g w - g w0) / (w - w0).
Proof.
  unfold C_slope. destruct (C_decpaths w w0) as [p | _]; [destruct (n p) | reflexivity].
Qed.

(** A derivative at [w0] makes the slope continuous there. *)
Lemma C_slope_continuous `{lem : ExcludedMiddle} `{ua : Univalence} (g : C -> C) (w0 m : C)
  : C_derivable_pt_lim g w0 m -> C_continuous_at (C_slope g w0 m) w0.
Proof.
  intro hg. unfold C_continuous_at. rewrite C_slope_at. apply C_limit_unshift.
  refine (C_limit_ext_off _ _ 0 _ _ hg).
  intros h n.
  assert (e : w0 + h - w0 = h) by cring_paths.
  assert (nw : w0 + h <> w0).
  { intro p. rewrite p in e. apply n. rewrite <- e. cring_paths. }
  rewrite (C_slope_off _ _ _ _ nw), e. reflexivity.
Qed.

(** [g w - g w0] is the slope times [w - w0], at [w0] as well as off it. *)
Lemma C_slope_mult `{lem : ExcludedMiddle} `{ua : Univalence} (g : C -> C) (w0 m w : C)
  : g w - g w0 = C_slope g w0 m w * (w - w0).
Proof.
  destruct (C_decpaths w w0) as [p | n].
  - destruct p. assert (e : w - w = 0) by cring_paths.
    rewrite e. cring_paths.
  - assert (nw : w - w0 <> 0).
    { intro e. apply n. transitivity (w - w0 + w0); [cring_paths | rewrite e; cring_paths]. }
    rewrite (C_slope_off _ _ _ _ n), (Cdiv_mult_cancel _ _ nw). reflexivity.
Qed.

Lemma C_derivable_pt_lim_comp `{lem : ExcludedMiddle} `{ua : Univalence} (f g : C -> C) (z l m : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g (f z) m
    -> C_derivable_pt_lim (fun w => g (f w)) z (m * l).
Proof.
  intros hf hg.
  pose proof (C_limit_shift _ _ _ (C_derivable_continuous f z l hf)) as cf.
  pose proof (C_limit_comp _ _ _ _ cf (C_slope_continuous g (f z) m hg)) as cs.
  rewrite C_slope_at in cs.
  refine (C_limit_ext _ _ 0 _ _ (C_limit_mult _ _ _ _ _ cs hf)).
  intro h. rewrite (C_slope_mult g (f z) m (f (z + h))). cring_paths.
Qed.

Example holomorphic_on_id `{lem : ExcludedMiddle} `{ua : Univalence}
  (U : C -> Type) : holomorphic_on U (fun w => w) (fun _ => 1).
Proof. intros z _. exact (C_derivable_pt_lim_id z). Qed.

Example C_derivable_square `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) : C_derivable_pt_lim (fun w => w * w) z (z + z).
Proof.
  refine (C_limit_value _ _ _ _ _
            (C_derivable_pt_lim_mult _ _ z 1 1 (C_derivable_pt_lim_id z) (C_derivable_pt_lim_id z))).
  cring_paths.
Qed.
