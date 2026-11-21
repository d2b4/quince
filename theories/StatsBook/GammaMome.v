(** Method of moments for Gamma-distributed data.
    Inverting the mean k theta and the variance k theta^2 of
    Gamma(k, theta) recovers the shape k and the scale theta.

    Source: Original. The Gamma companion of StatProofBook P28
    (beta-mome), which has no StatProofBook page; reached through the
    ledger's StatProofBook route (a Rocq Stdlib proof kept outside the
    repository, then the HoTT port).
    Layer: StatsBook.
    Provenance: StatProofBook; module (original, no page); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 45 upstream lines; adapted.

    License: CC BY-SA 4.0, the license of this directory; see the
    LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
Local Open Scope hierarchy_scope.

(** The population moments of Gamma(k, theta). *)
Definition gamma_mean (k theta : R) : R := k * theta.

Definition gamma_var (k theta : R) : R := k * theta * theta.

(** The method-of-moments estimators from the sample mean and variance. *)
Definition theta_mom `{lem : ExcludedMiddle} `{ua : Univalence}
    (y_bar v_bar : R) : R := v_bar / y_bar.

Definition k_mom `{lem : ExcludedMiddle} `{ua : Univalence}
    (y_bar v_bar : R) : R := (y_bar * y_bar) / v_bar.

Example gamma_mean_unfold (k t : R) : gamma_mean k t = k * t := idpath.
Example k_mom_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (y v : R) : k_mom y v = (y * y) / v := idpath.

Section Gamma.
  Context (k theta : R) (Hk : 0 < k) (Ht : 0 < theta).

  Let Hm `{ua : Univalence} : 0 < k * theta := Rmult_lt_0_compat _ _ Hk Ht.
  Let Hv `{ua : Univalence} : 0 < k * theta * theta := Rmult_lt_0_compat _ _ Hm Ht.

  (** The estimators recover the parameters when the sample moments
      equal the population moments. *)
  Theorem gamma_mome_theta `{lem : ExcludedMiddle} `{ua : Univalence}
      : theta_mom (gamma_mean k theta) (gamma_var k theta) = theta.
  Proof.
    unfold theta_mom, gamma_mean, gamma_var in *. cfield_lra.
  Qed.

  Theorem gamma_mome_k `{lem : ExcludedMiddle} `{ua : Univalence}
      : k_mom (gamma_mean k theta) (gamma_var k theta) = k.
  Proof.
    unfold k_mom, gamma_mean, gamma_var in *. cfield_lra.
  Qed.
End Gamma.
