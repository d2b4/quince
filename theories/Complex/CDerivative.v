(** The complex derivative: [C_derivable_pt_lim f z l] says the difference
    quotient of [f] at [z] tends to [l], and [holomorphic_on U f f'] says
    [f'] is the derivative of [f] at every point of [U], as section 5
    passes a derivative in as a function. The derivative is unique and a
    differentiable map is continuous. The rules: constants, the identity,
    sums, opposites, products, reciprocals, quotients, the chain rule,
    powers; and so every polynomial's evaluation is differentiable.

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
    5. Reciprocals and quotients
    6. Powers and polynomials

    Layer: Complex.
    Dependencies: Complex CLimit; Analysis Complex, ComplexModulus,
    Sequences; Algebra CRingTactic, RingHom, Polynomial, PolyEval; Reals
    Axioms, Derived, Ring, Order, Inequalities; Hierarchy List, Operations,
    Notations, Monoid, Ring, Field, Power; HoTT Basics, Types, Truncations,
    Colimits.Quotient.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import List Operations Notations Monoid Ring Field Power.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Algebra Require Import CRingTactic RingHom Polynomial PolyEval.
From Quince.Analysis Require Import Sequences Complex ComplexModulus.
From Quince.Complex Require Import CLimit.
Local Open Scope hierarchy_scope.

(** * 1. The definitions *)

Definition C_derivable_pt_lim (f : C -> C) (z l : C) : Type
  := C_limit (fun h => (f (z + h) - f z) / h) 0 l.

Definition Cdisc (c : C) (r : R) (z : C) : Type := Cmod (z - c) < r.

Definition holomorphic_on (U : C -> Type) (f f' : C -> C) : Type
  := forall z, U z -> C_derivable_pt_lim f z (f' z).

Example Cdisc_center (c : C) (r : R) (hr : 0 < r) : Cdisc c r c.
Proof. unfold Cdisc. rewrite Cmod_sub_self. exact hr. Qed.

Lemma C_derivable_pt_lim_ext (f g : C -> C) (z l : C) (h : forall w, f w = g w)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z l.
Proof.
  apply C_limit_ext. intro k. rewrite (h (z + k)), (h z). reflexivity.
Qed.

(** * 2. Uniqueness and continuity *)

Lemma C_derivable_pt_lim_unique (f : C -> C) (z l m : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim f z m -> l = m.
Proof. apply C_limit_unique. Qed.

(** Off [0] a quotient times its denominator is its numerator. *)
Lemma Cdiv_mult_cancel (a h : C) (n : h <> 0) : a / h * h = a.
Proof.
  transitivity (a * (h * / h)); [cring_paths |].
  rewrite (decfield_mult_inv h n). cring_paths.
Qed.

Lemma C_derivable_continuous (f : C -> C) (z l : C)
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

Lemma C_derivable_pt_lim_const (c z : C) : C_derivable_pt_lim (fun _ => c) z 0.
Proof.
  refine (C_limit_ext (fun _ => 0) _ 0 0 _ (C_limit_const 0 0)).
  intro h. cring_paths.
Qed.

Lemma C_derivable_pt_lim_id (z : C) : C_derivable_pt_lim (fun w => w) z 1.
Proof.
  refine (C_limit_ext_off (fun _ => 1) _ 0 1 _ (C_limit_const 1 0)).
  intros h n. transitivity (h / h); [exact (decfield_mult_inv h n)^ | cring_paths].
Qed.

Lemma C_derivable_pt_lim_plus (f g : C -> C) (z l m : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z m
    -> C_derivable_pt_lim (fun w => f w + g w) z (l + m).
Proof.
  intros hf hg. refine (C_limit_ext _ _ 0 _ _ (C_limit_plus _ _ _ _ _ hf hg)).
  intro h. cring_paths.
Qed.

Lemma C_derivable_pt_lim_neg (f : C -> C) (z l : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim (fun w => - f w) z (- l).
Proof.
  intro hf. refine (C_limit_ext _ _ 0 _ _ (C_limit_neg _ _ _ hf)).
  intro h. cring_paths.
Qed.

Lemma C_derivable_pt_lim_minus (f g : C -> C) (z l m : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z m
    -> C_derivable_pt_lim (fun w => f w - g w) z (l - m).
Proof.
  intros hf hg. exact (C_derivable_pt_lim_plus _ _ _ _ _ hf (C_derivable_pt_lim_neg _ _ _ hg)).
Qed.

Lemma C_derivable_pt_lim_mult (f g : C -> C) (z l m : C)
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

Lemma C_derivable_pt_lim_scal (c : C) (f : C -> C) (z l : C)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim (fun w => c * f w) z (c * l).
Proof.
  intro hf.
  refine (C_limit_value _ _ _ _ _
            (C_derivable_pt_lim_mult _ _ z 0 l (C_derivable_pt_lim_const c z) hf)).
  cring_paths.
Qed.

(** * 4. The chain rule *)

(** The slope of [g] from [w0], with [m] as its value at [w0]. *)
Definition C_slope (g : C -> C) (w0 m w : C) : C
  := match C_decpaths w w0 with
     | inl _ => m
     | inr _ => (g w - g w0) / (w - w0)
     end.

Example C_slope_at (g : C -> C) (w0 m : C) : C_slope g w0 m w0 = m.
Proof.
  unfold C_slope. destruct (C_decpaths w0 w0) as [_ | n]; [reflexivity | destruct (n idpath)].
Qed.

Lemma C_slope_off (g : C -> C) (w0 m w : C) (n : w <> w0)
  : C_slope g w0 m w = (g w - g w0) / (w - w0).
Proof.
  unfold C_slope. destruct (C_decpaths w w0) as [p | _]; [destruct (n p) | reflexivity].
Qed.

(** A derivative at [w0] makes the slope continuous there. *)
Lemma C_slope_continuous (g : C -> C) (w0 m : C)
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
Lemma C_slope_mult (g : C -> C) (w0 m w : C)
  : g w - g w0 = C_slope g w0 m w * (w - w0).
Proof.
  destruct (C_decpaths w w0) as [p | n].
  - destruct p. assert (e : w - w = 0) by cring_paths.
    rewrite e. cring_paths.
  - assert (nw : w - w0 <> 0).
    { intro e. apply n. transitivity (w - w0 + w0); [cring_paths | rewrite e; cring_paths]. }
    rewrite (C_slope_off _ _ _ _ n), (Cdiv_mult_cancel _ _ nw). reflexivity.
Qed.

Lemma C_derivable_pt_lim_comp (f g : C -> C) (z l m : C)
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

(** * 5. Reciprocals and quotients *)

Lemma C_mult_neq_0 (a b : C) (na : a <> 0) (nb : b <> 0) : a * b <> 0.
Proof.
  intro e. pose proof (Rmult_lt_0_compat _ _ (Cmod_pos a na) (Cmod_pos b nb)) as P.
  rewrite <- Cmod_mult, e, Cmod_0 in P. exact (Rlt_irrefl _ P).
Qed.

Lemma Cinv_mult (a b : C) (na : a <> 0) (nb : b <> 0) : / (a * b) = / a * / b.
Proof.
  pose proof (decfield_mult_inv (a * b) (C_mult_neq_0 a b na nb)) as e.
  pose proof (decfield_mult_inv a na) as ea. pose proof (decfield_mult_inv b nb) as eb.
  transitivity ((a * / a) * (b * / b) * / (a * b)).
  - rewrite ea, eb. cring_paths.
  - transitivity ((a * b * / (a * b)) * (/ a * / b)); [cring_paths | rewrite e; cring_paths].
Qed.

Lemma C_derivable_pt_lim_inv_id (w0 : C) (ne : w0 <> 0)
  : C_derivable_pt_lim (fun w => / w) w0 (- (/ w0 * / w0)).
Proof.
  pose proof (C_limit_shift _ _ _ (C_limit_id w0)) as c.
  refine (C_limit_near_ext (fun h => - (/ (w0 + h) * / w0)) _ _ _ _
            (C_limit_neg _ _ _ (C_limit_mult _ _ _ _ _ (C_limit_inv _ _ _ ne c)
                                  (C_limit_const _ _)))).
  refine (Cnear_mono _ _ _ (fun h H => _)
            (Cnear_and _ _ _ (Cnear_off 0) (C_limit_away _ _ _ ne c))).
  destruct H as [n H].
  assert (nw : w0 + h <> 0).
  { intro p. cbn beta in H. rewrite p, Cmod_0 in H.
    exact (Rlt_asym _ _ (Rhalf_pos _ (Cmod_pos w0 ne)) H). }
  rewrite (Cinv_diff _ _ nw ne).
  assert (e : w0 + h - w0 = h) by cring_paths.
  rewrite e.
  transitivity (- (/ (w0 + h) * / w0) * (h * / h)).
  - rewrite (decfield_mult_inv h n). cring_paths.
  - cring_paths.
Qed.

Lemma C_derivable_pt_lim_inv (f : C -> C) (z l : C) (hz : f z <> 0)
  : C_derivable_pt_lim f z l
    -> C_derivable_pt_lim (fun w => / f w) z (- (l / (f z * f z))).
Proof.
  intro hf.
  refine (C_limit_value _ _ _ _ _
            (C_derivable_pt_lim_comp f (fun w => / w) z l _ hf
               (C_derivable_pt_lim_inv_id (f z) hz))).
  rewrite (Cinv_mult _ _ hz hz). cring_paths.
Qed.

Lemma C_derivable_pt_lim_div (f g : C -> C) (z l m : C) (hz : g z <> 0)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z m
    -> C_derivable_pt_lim (fun w => f w / g w) z ((l * g z - f z * m) / (g z * g z)).
Proof.
  intros hf hg.
  refine (C_limit_value _ _ _ _ _
            (C_derivable_pt_lim_mult _ _ _ _ _ hf (C_derivable_pt_lim_inv g z m hz hg))).
  rewrite (Cinv_mult _ _ hz hz).
  pose proof (decfield_mult_inv (g z) hz) as e.
  transitivity (l * (g z * / g z) * / g z - f z * m * (/ g z * / g z)).
  - rewrite e. cring_paths.
  - cring_paths.
Qed.

(** * 6. Powers and polynomials *)

Lemma C_of_R_INR_S (n : nat) : C_of_R (INR (S n)) = 1 + C_of_R (INR n).
Proof.
  apply path_C; cbn.
  - reflexivity.
  - ring_paths.
Qed.

Theorem C_derivable_pt_lim_npow (n : nat) (z : C)
  : C_derivable_pt_lim (fun w => npow w (S n)) z (C_of_R (INR (S n)) * npow z n).
Proof.
  induction n as [| n IH].
  - refine (C_derivable_pt_lim_ext (fun w => w) _ _ _ _ _).
    { intro w. cbn. cring_paths. }
    refine (C_limit_value _ _ _ _ _ (C_derivable_pt_lim_id z)).
    rewrite C_of_R_INR_S. cbn. apply path_C; cbn; ring_paths.
  - refine (C_limit_value _ _ _ _ _
              (C_derivable_pt_lim_mult (fun w => w) _ _ _ _ (C_derivable_pt_lim_id z) IH)).
    rewrite (C_of_R_INR_S (S n)). cbn [npow]. cring_paths.
Qed.

(** By recursion on the coefficients: Horner's rule is built from the rules. *)
Lemma C_derivable_leval (p : list C) (z : C)
  : {l : C & C_derivable_pt_lim (fun x => leval idmap x p) z l}.
Proof.
  induction p as [| a p [l IH]].
  - exact (0; C_derivable_pt_lim_const 0 z).
  - exact (_; C_derivable_pt_lim_plus _ _ _ _ _ (C_derivable_pt_lim_const a z)
                (C_derivable_pt_lim_mult (fun w => w) _ _ _ _ (C_derivable_pt_lim_id z) IH)).
Qed.

Section Polynomials.
  Context `{Funext}.

  Local Instance ishprop_C_derivable (f : C -> C) (z : C)
    : IsHProp {l : C & C_derivable_pt_lim f z l}.
  Proof.
    apply hprop_allpath. intros [l hl] [m hm].
    srapply path_sigma_hprop.
    exact (C_derivable_pt_lim_unique f z l m hl hm).
  Qed.

  Theorem C_derivable_eval (P : poly (R := C)) (z : C)
    : {l : C & C_derivable_pt_lim (eval P) z l}.
  Proof.
    revert P. srapply Quotient_ind_hprop. intro p. exact (C_derivable_leval p z).
  Qed.
End Polynomials.

Example holomorphic_on_id (U : C -> Type) : holomorphic_on U (fun w => w) (fun _ => 1).
Proof. intros z _. exact (C_derivable_pt_lim_id z). Qed.

Example C_derivable_square (z : C) : C_derivable_pt_lim (fun w => w * w) z (z + z).
Proof.
  refine (C_limit_value _ _ _ _ _
            (C_derivable_pt_lim_mult _ _ z 1 1 (C_derivable_pt_lim_id z) (C_derivable_pt_lim_id z))).
  cring_paths.
Qed.
