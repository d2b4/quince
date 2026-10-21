# Probability limit theorems and mathematical statistics

For sections 6 and 22 of the concept map.

## Works

- † Avigad, Hölzl and Serafin, "A formally verified proof of the central
  limit theorem", J. Automated Reasoning 59 (2017), arXiv 1405.7012:
  weak convergence, characteristic functions, Lévy's continuity theorem,
  in Isabelle.
- † Chatterjee, "A generalization of the Lindeberg principle", Ann.
  Probab. 34 (2006): Lindeberg's replacement proof of the central limit
  theorem, in its introduction.
- † van der Vaart, *Asymptotic Statistics* (Cambridge, 1998): the delta
  method (chapter 3), M- and Z-estimators and maximum likelihood (chapter
  5).
- Billingsley, *Probability and Measure*: convergence in distribution
  (section 25), characteristic functions (26), the central limit theorem
  (27).
- Casella and Berger, *Statistical Inference*; Lehmann and Casella,
  *Theory of Point Estimation*; Lehmann and Romano, *Testing Statistical
  Hypotheses*; Dembo and Zeitouni, *Large Deviations Techniques and
  Applications*.
- † Degenne, `testing_lower_bounds` (Lean): f-divergences and lower bounds
  for hypothesis testing.

## Proof ideas

- Central limit theorem (Lindeberg): replace the summands by Gaussians one
  at a time; a third-order Taylor bound on a smooth test function bounds
  each swap by third moments, so no complex numbers are needed. †
- Delta method: a first-order Taylor expansion of `g` at the mean, then
  Slutsky's lemma. †
- Cramér–Rao: Cauchy–Schwarz in `L²` between the estimator and the score,
  whose variance is the Fisher information.
- Neyman–Pearson: compare any test of the same level with the
  likelihood-ratio test pointwise, where the ratio exceeds its threshold.
- Rao–Blackwell: conditioning on a sufficient statistic keeps the mean and
  does not raise the variance, by conditional Jensen.
