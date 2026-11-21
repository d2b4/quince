(** Ratios shared by several pages: the conditional probability
    P(A|B) = P(A ∩ B) / P(B) of [BayesRule] and [ProbInd], the Bayes
    factor p(y|m1) / p(y|m2) of [BfTrans] and [LbfDer], and the
    coefficient of determination R² = 1 - RSS / TSS of [FstatRsq] and
    [RsqResvar], each defined once.

    Source: StatProofBook, definitions shared by the pages P12
    (bayes-rule), P241 (prob-ind), P163 (bf-trans), P137 (lbf-der),
    P442 (fstat-rsq) and P440 (rsq-resvar); no single page.
    Layer: StatsBook.
    Provenance: StatProofBook; module (shared library); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 0 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms.
Local Open Scope hierarchy_scope.

(** Conditional probability: P(A|B) = P(A ∩ B) / P(B). *)
Definition cond_prob `{lem : ExcludedMiddle} `{ua : Univalence} (P_AB P_B : R) : R := P_AB / P_B.

Example cond_prob_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) : cond_prob a b = a / b := idpath.

(** The Bayes factor of model [m1] against [m2]: p(y|m1) / p(y|m2). *)
Definition bayes_factor `{lem : ExcludedMiddle} `{ua : Univalence}
  (py_m1 py_m2 : R) : R := py_m1 / py_m2.

Example bayes_factor_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) : bayes_factor a b = a / b := idpath.

(** The coefficient of determination: R² = 1 - RSS / TSS. *)
Definition rsq `{lem : ExcludedMiddle} `{ua : Univalence} (TSS RSS : R) : R := 1 - RSS / TSS.

Example rsq_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (t r : R) : rsq t r = 1 - r / t := idpath.
