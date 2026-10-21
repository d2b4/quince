# 22. Mathematical statistics (`theories/Statistics/`)

Long-run. Each node is split into sub-nodes before work starts. Limit
theorems come first: section 6's convergence in distribution and central
limit theorem rows. Then inference. General references are in
[../literature/statistics.md](../literature/statistics.md).

| Node | State | Sources |
| --- | --- | --- |
| Characteristic functions and Lévy's continuity theorem | absent | Original, following Billingsley, *Probability and Measure*, section 26; needs section 26's Fourier transform (a) and section 6's convergence in distribution |
| The delta method | absent | Original, following van der Vaart, *Asymptotic Statistics* (1998), chapter 3; needs section 6's central limit theorem and section 5's calculus on `R`ⁿ (a) |
| Sufficiency (a): finite and discrete models; the Fisher–Neyman factorisation; exponential families | absent | Original, following Casella and Berger, *Statistical Inference*, chapter 6; needs section 6's finite probability spaces |
| Sufficiency (b): dominated families; the Rao–Blackwell theorem | absent | Original, following Lehmann and Casella, *Theory of Point Estimation*, chapter 1; needs (a), section 13's Radon–Nikodym row, section 6's conditional expectation |
| Fisher information and the Cramér–Rao bound | absent | Original, following Lehmann and Casella, chapter 2; needs differentiation under the Lebesgue integral, from section 13's dominated convergence and section 5's mean value theorem |
| Maximum likelihood (a): consistency under Wald's conditions | absent | Original, following van der Vaart, chapter 5; needs section 6's strong law (c) and section 12's compact metric spaces |
| Maximum likelihood (b): asymptotic normality, with the inverse Fisher information as the variance | absent | Original, following van der Vaart, chapter 5; needs (a), the central limit theorem and the delta method |
| The Neyman–Pearson lemma | absent | Original, following Lehmann and Romano, *Testing Statistical Hypotheses*, chapter 3; Degenne's Lean project `testing_lower_bounds` for shapes; needs section 13's Radon–Nikodym row |
| The normal family: the multivariate normal; the χ², t and F densities; Cochran's theorem | absent | Original, following Casella and Berger, chapter 5; needs section 5's Gamma function, section 13's integration on `R`ⁿ (a), section 11's spectral theorem |
| Large deviations: Cramér's theorem on `R` | absent | Original, following Dembo and Zeitouni, *Large Deviations Techniques and Applications*, chapter 2; needs section 6's concentration (a) and section 14's convex functions |
| The Glivenko–Cantelli theorem | absent | Original, following van der Vaart, chapter 19; needs section 6's strong law; section 20's VC rows generalise it |
| Bayesian inference: conjugate families; Doob's posterior consistency; the Bernstein–von Mises theorem a far target | absent | Original, following van der Vaart, chapter 10; needs section 5's Gamma function and section 6's martingale convergence |
