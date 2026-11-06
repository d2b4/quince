(** Goursat's theorem on a disc, with one exceptional point [p] at which [f] is
    only continuous: the integral round a triangle in the disc is zero. A triangle
    is a fan of three with vertex [p] when [p] is in the disc, and otherwise lies
    in a closed ball that misses [p].

    Original. T. Tao, Math 246A, Notes 3 (2016-10-02), Theorem 8, read in the
    page's text, has no exceptional point; the fan is written here.

    Layer: Complex.
    Dependencies: Complex CLimit, CDerivative, CSegment, CSegmentSplit,
    CHalfBall, CGoursatVertex; Analysis Complex, ComplexModulus; Reals Axioms,
    Derived, Ring, Order, MinMax; Algebra CRingTactic; Hierarchy Notations;
    HoTT Basics, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Ring Order MinMax.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CSegment CSegmentSplit CHalfBall
  CGoursatVertex.
Local Open Scope hierarchy_scope.

Section Disc.
  Context `{ExcludedMiddle} (f f' : C -> C) (c p : C) (r : R)
    (hf : forall z, Cdisc c r z -> z <> p -> C_derivable_pt_lim f z (f' z))
    (hp : C_continuous_at f p).

  Local Notation D := (Cdisc c r).

  Let conv := fun a b t ha hb t0 t1 => Cdisc_convex c a b r t ha hb t0 t1.
  Let hcD := disc_continuous f f' c p r hf hp.

  Theorem goursat (a b e I1 I2 I3 : C) (da : D a) (db : D b) (de : D e)
    (h1 : has_segment_integral f a b I1) (h2 : has_segment_integral f b e I2)
    (h3 : has_segment_integral f e a I3) : I1 + I2 + I3 = 0.
  Proof.
    destruct (Rle_lt_dec r (Cmod (p - c))) as [out | dp].
    - pose (rho := Rmax (Cmod (a - c)) (Rmax (Cmod (b - c)) (Cmod (e - c)))).
      assert (hrho : rho < r) by exact (Rmax_lub_lt _ _ _ da (Rmax_lub_lt _ _ _ db de)).
      assert (z0 : forall z, 0 ≤ 0 * Re (z - p) + 0 * Im (z - p)).
      { intro z. apply Rle_of_eq. ring_paths. }
      assert (sep : forall z, ball_side c p rho 0 0 0 z -> z <> p).
      { intros z [hz _] q. rewrite q in hz.
        exact (Rlt_irrefl _ (Rlt_le_trans _ _ _ (Rle_lt_trans _ _ _ hz hrho) out)). }
      exact (goursat_off f f' c p r hf rho 0 0 0 hrho sep a b e _
               (Rmax_l _ _, z0 a)
               (Rle_trans _ _ _ (Rmax_l _ _) (Rmax_r _ _), z0 b)
               (Rle_trans _ _ _ (Rmax_r _ _) (Rmax_r _ _), z0 e)
               (I1; (I2; (I3; (h1, h2, h3, idpath))))).
    - assert (dp' : D p) by exact dp.
      pose (ex' := convex_segment_exists f D conv hcD).
      destruct (ex' p a dp' da) as [Jpa hpa]. destruct (ex' a p da dp') as [Jap hap].
      destruct (ex' p b dp' db) as [Jpb hpb]. destruct (ex' b p db dp') as [Jbp hbp].
      destruct (ex' p e dp' de) as [Jpe hpe]. destruct (ex' e p de dp') as [Jep hep].
      pose proof (vertex_zero f f' c p r hf hp a b _ _ _ dp' da db hpa h1 hbp) as T1.
      pose proof (vertex_zero f f' c p r hf hp b e _ _ _ dp' db de hpb h2 hep) as T2.
      pose proof (vertex_zero f f' c p r hf hp e a _ _ _ dp' de da hpe h3 hap) as T3.
      pose proof (segment_reverse f D conv hcD p a _ _ dp' da hpa hap) as R1.
      pose proof (segment_reverse f D conv hcD p b _ _ dp' db hpb hbp) as R2.
      pose proof (segment_reverse f D conv hcD p e _ _ dp' de hpe hep) as R3.
      assert (e0 : I1 + I2 + I3 = (Jpa + I1 + Jbp) + (Jpb + I2 + Jep) + (Jpe + I3 + Jap)).
      { rewrite R1, R2, R3. cring_paths. }
      rewrite e0, T1, T2, T3. cring_paths.
  Qed.
End Disc.
