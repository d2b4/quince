(** Smooth functions of one real variable. [IsCn n f] says that [f]
    has [n] successive derivatives at every point of [R], each given as
    a function ([IsCn], by recursion on [n]); [f] is smooth when it is
    [Cⁿ] for every [n] ([IsSmoothFun]). Derivatives are unique
    ([uniqueness_limite]), so any derivative of a [C^{n+1}] function is
    [Cⁿ] ([iscn_der]). The [Cⁿ] functions contain the constants, the
    polynomials and the smooth step and its derivatives, and are closed
    under sums, scalar multiples, products, reciprocals of maps without
    zeros and affine substitution [x ↦ f (c x + d)]; each closure is
    one induction on [n], the product by the product rule
    [(f g)' = f' g + f g'], the reciprocal by [(1 / f)' = - f' / f²],
    which is a product of [Cⁿ] functions. So the same holds for smooth
    functions. Examples: [IsCn 0 f] is [Unit], and the identity is
    smooth.

    Written here, for the smooth functions of J. van Neerven,
    *Functional Analysis*, arXiv 2112.11166v8, Section 2.3.b, p. 57,
    whose [C_c^∞(D)] is the space of compactly supported smooth
    functions on an open [D ⊆ Rᵈ] (page rendered and read; "smooth" is
    not spelled out there). Here [d = 1], [D = R], and smooth is taken
    as having derivatives of every order at every point.

    Contents:
    1. [Cⁿ] and smooth functions
    2. Closure under the operations
    3. Polynomials and the smooth step
    4. Smooth functions
    5. Examples

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import ChainRule.
From Quince.Analysis Require Import Reciprocal.
From Quince.Analysis Require Import PolyFun.
From Quince.Analysis Require Import PolyFunDeriv.
From Quince.Analysis Require Import SmoothStep.

Local Open Scope hierarchy_scope.

(** * 1. [Cⁿ] and smooth functions *)

(** [f] has [n] successive derivatives at every point. *)
Fixpoint IsCn `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (f : R -> R) : Type
  := match n with
     | O => Unit
     | S n => {df : R -> R & ((forall x, derivable_pt_lim f x (df x)) * IsCn n df)%type}
     end.

(** [f] is [Cⁿ] for every [n]. *)
Definition IsSmoothFun `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) : Type
  := forall n, IsCn n f.

Lemma iscn_ext `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (f g : R -> R) (e : forall x, f x = g x)
  : IsCn n f -> IsCn n g.
Proof.
  destruct n as [|n]; [exact idmap|].
  intros [df [d h]]. exact (df; (fun x => derivable_pt_lim_ext f g x _ e (d x), h)).
Qed.

Lemma iscn_pred `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : forall (f : R -> R), IsCn (S n) f -> IsCn n f.
Proof.
  induction n as [|n IH]; intros f; [exact (fun _ => tt)|].
  intros [df [d h]]. exact (df; (d, IH df h)).
Qed.

(** Any derivative of a [C^{n+1}] function is [Cⁿ]. *)
Lemma iscn_der `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (f df : R -> R) (d : forall x, derivable_pt_lim f x (df x))
  : IsCn (S n) f -> IsCn n df.
Proof.
  intros [g [dg h]].
  exact (iscn_ext n g df (fun x => uniqueness_limite f x _ _ (dg x) (d x)) h).
Qed.

Lemma iscn_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (f : R -> R) (h : IsCn (S n) f) (x : R)
  : continuity_pt f x.
Proof. exact (derivable_continuous_pt f x _ (fst h.2 x)). Qed.

(** * 2. Closure under the operations *)

Lemma iscn_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : forall (c : R), IsCn n (fun _ => c).
Proof.
  induction n as [|n IH]; intros c; [exact tt|].
  exact ((fun _ => 0); (fun x => derivable_pt_lim_const c x, IH 0)).
Qed.

Lemma iscn_plus `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : forall (f g : R -> R), IsCn n f -> IsCn n g -> IsCn n (fun x => f x + g x).
Proof.
  induction n as [|n IH]; intros f g; [exact (fun _ _ => tt)|].
  intros [df [d hf]] [dg [e hg]].
  exact ((fun x => df x + dg x);
         (fun x => derivable_pt_lim_plus f g x _ _ (d x) (e x), IH df dg hf hg)).
Qed.

Lemma iscn_scal `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : forall (c : R) (f : R -> R), IsCn n f -> IsCn n (fun x => c * f x).
Proof.
  induction n as [|n IH]; intros c f; [exact (fun _ => tt)|].
  intros [df [d hf]].
  exact ((fun x => c * df x); (fun x => derivable_pt_lim_scal c f x _ (d x), IH c df hf)).
Qed.

(** The product rule, order by order. *)
Lemma iscn_mult `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : forall (f g : R -> R), IsCn n f -> IsCn n g -> IsCn n (fun x => f x * g x).
Proof.
  induction n as [|n IH]; intros f g; [exact (fun _ _ => tt)|].
  intros hf hg. pose proof (iscn_pred _ _ hf) as pf. pose proof (iscn_pred _ _ hg) as pg.
  destruct hf as [df [d hf]], hg as [dg [e hg]].
  exact ((fun x => df x * g x + f x * dg x);
         (fun x => derivable_pt_lim_mult f g x _ _ (d x) (e x),
          iscn_plus n _ _ (IH df g hf pg) (IH f dg pf hg))).
Qed.

(** [(1 / f)' = (- f') (1 / f) (1 / f)]. *)
Lemma iscn_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : forall (f : R -> R) (nz : forall x, f x <> 0),
    IsCn n f -> IsCn n (fun x => / f x).
Proof.
  induction n as [|n IH]; intros f nz; [exact (fun _ => tt)|].
  intros hf. pose proof (IH f nz (iscn_pred _ _ hf)) as hi.
  destruct hf as [df [d hf]].
  refine ((fun x => - df x / (f x * f x)); (fun x => derivable_pt_lim_inv f x _ (nz x) (d x), _)).
  refine (iscn_ext n (fun x => (- 1 * df x) * (/ f x * / f x)) _ (fun x => _)
            (iscn_mult n _ _ (iscn_scal n _ _ hf) (iscn_mult n _ _ hi hi))).
  cfield_paths. exact (nz x).
Qed.

(** [x ↦ f (c x + d)], by the chain rule. *)
Lemma iscn_affine `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : forall (f : R -> R) (c d : R), IsCn n f -> IsCn n (fun x => f (c * x + d)).
Proof.
  induction n as [|n IH]; intros f c d; [exact (fun _ => tt)|].
  intros [df [e hf]].
  refine ((fun x => c * df (c * x + d)); (fun x => _, iscn_scal n c _ (IH df c d hf))).
  assert (a : derivable_pt_lim (fun y => c * y + d) x c).
  { refine (transport (derivable_pt_lim _ x) _ (derivable_pt_lim_plus _ _ x _ _
              (derivable_pt_lim_scal c _ x _ (derivable_pt_lim_id x))
              (derivable_pt_lim_const d x))).
    cring_paths. }
  refine (transport (derivable_pt_lim _ x) _
            (derivable_pt_lim_comp (fun y => c * y + d) f x _ _ a (e (c * x + d)))).
  cring_paths.
Qed.

(** * 3. Polynomials and the smooth step *)

Lemma iscn_polyfun `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : forall (f : R -> R), IsPolyFun f -> IsCn n f.
Proof.
  induction n as [|n IH]; intros f hf; [exact tt|].
  exact (polyfun_der hf; (derivable_polyfun hf, IH _ (polyfun_der_polyfun hf))).
Qed.

Lemma iscn_step_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : forall (k : nat), IsCn n (step_deriv k).
Proof.
  induction n as [|n IH]; intros k; [exact tt|].
  exact (step_deriv (S k); (step_deriv_derivable k, IH (S k))).
Qed.

(** * 4. Smooth functions *)

Lemma issmooth_ext `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (e : forall x, f x = g x) (h : IsSmoothFun f)
  : IsSmoothFun g.
Proof. exact (fun n => iscn_ext n f g e (h n)). Qed.

(** A function whose derivative is smooth is smooth. *)
Lemma issmooth_of_der `{lem : ExcludedMiddle} `{ua : Univalence}
    (f df : R -> R) (d : forall x, derivable_pt_lim f x (df x)) (h : IsSmoothFun df)
  : IsSmoothFun f.
Proof. intros [|n]; [exact tt | exact (df; (d, h n))]. Qed.

(** Any derivative of a smooth function is smooth. *)
Lemma issmooth_der `{lem : ExcludedMiddle} `{ua : Univalence}
    (f df : R -> R) (d : forall x, derivable_pt_lim f x (df x)) (h : IsSmoothFun f)
  : IsSmoothFun df.
Proof. exact (fun n => iscn_der n f df d (h (S n))). Qed.

(** A smooth function has a smooth derivative. *)
Lemma issmooth_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (h : IsSmoothFun f)
  : {df : R -> R & ((forall x, derivable_pt_lim f x (df x)) * IsSmoothFun df)%type}.
Proof.
  exact ((h 1%nat).1; (fst (h 1%nat).2, issmooth_der f _ (fst (h 1%nat).2) h)).
Defined. (* data: the derivative is the function this returns *)

Lemma issmooth_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (h : IsSmoothFun f) (x : R)
  : continuity_pt f x.
Proof. exact (iscn_continuous 0 f (h 1%nat) x). Qed.

Lemma issmooth_const `{lem : ExcludedMiddle} `{ua : Univalence} (c : R)
  : IsSmoothFun (fun _ => c).
Proof. exact (fun n => iscn_const n c). Qed.

Lemma issmooth_plus `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (hf : IsSmoothFun f) (hg : IsSmoothFun g)
  : IsSmoothFun (fun x => f x + g x).
Proof. exact (fun n => iscn_plus n f g (hf n) (hg n)). Qed.

Lemma issmooth_scal `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) (f : R -> R) (hf : IsSmoothFun f)
  : IsSmoothFun (fun x => c * f x).
Proof. exact (fun n => iscn_scal n c f (hf n)). Qed.

Lemma issmooth_mult `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (hf : IsSmoothFun f) (hg : IsSmoothFun g)
  : IsSmoothFun (fun x => f x * g x).
Proof. exact (fun n => iscn_mult n f g (hf n) (hg n)). Qed.

Lemma issmooth_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (nz : forall x, f x <> 0) (hf : IsSmoothFun f)
  : IsSmoothFun (fun x => / f x).
Proof. exact (fun n => iscn_inv n f nz (hf n)). Qed.

Lemma issmooth_affine `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (c d : R) (hf : IsSmoothFun f)
  : IsSmoothFun (fun x => f (c * x + d)).
Proof. exact (fun n => iscn_affine n f c d (hf n)). Qed.

Lemma issmooth_polyfun `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (hf : IsPolyFun f)
  : IsSmoothFun f.
Proof. exact (fun n => iscn_polyfun n f hf). Qed.

Lemma issmooth_smooth_step `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsSmoothFun smooth_step.
Proof.
  exact (issmooth_ext _ _ (fun t => (smooth_step_deriv t)^) (fun n => iscn_step_deriv n 0)).
Qed.

(** * 5. Examples *)

Example iscn_zero `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R)
  : IsCn 0 f = Unit
  := idpath.

Example issmooth_id `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsSmoothFun (fun x => x)
  := issmooth_polyfun _ polyfun_id.
