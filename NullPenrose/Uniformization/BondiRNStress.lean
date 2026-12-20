module

public import NullPenrose.Uniformization.BondiRNRicci
public import NullPenrose.Uniformization.BondiRNObservation

/-!
# The Coulomb stress measured by an arbitrary null tetrad

The oriented Coulomb flux and its magnetic counterpart recover the Einstein
component of the two null normals, even on a tilted screen.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open Horizon Horizon.Gaussian NullPenrose.Characteristic
open Collar (ell other horizontal Tan)
open Horizon.Gaussian.Normal (N)
open scoped ContDiff

namespace Ambient

variable {a : ℝ} {y : Event} {T : Tetrad}

lemma maxwell_square (θ : Voltage) (a r : ℝ) (A B : Event) :
    maxwell θ a r A B ^ 2 = q₀ θ a r ^ 2 *
      (radial θ a r A B ^ 2 - radial θ a r A A * radial θ a r B B) := by
  unfold maxwell radial
  ring

variable (θ : Voltage) (ha : 0 < a) (hr : a/2 < y.2.1)
  (ht : T.Valid (raw θ ha) y)
include hr ht

lemma projected_determinants :
    let H := radial θ a y.2.1
    H T.l T.n ^ 2 - H T.l T.l * H T.n T.n +
      (H T.u T.v ^ 2 - H T.u T.u * H T.v T.v) = -1 - 2 * H T.l T.n := by
  let H := radial θ a y.2.1
  have h := radial_trace θ ha hr ht
  have hl := radial_pair θ ha hr ht T.l T.n
  have hu := radial_pair θ ha hr ht T.u T.u
  have hv := radial_pair θ ha hr ht T.v T.v
  simp only [Tetrad.contract,radial_symm θ a y.2.1 T.n T.l,
    radial_symm θ a y.2.1 T.u T.l,radial_symm θ a y.2.1 T.v T.l,
    radial_symm θ a y.2.1 T.u T.n,radial_symm θ a y.2.1 T.v T.n,
    radial_symm θ a y.2.1 T.v T.u] at h hl hu hv
  linear_combination hl + (hu + hv) / 2 -
    ((H T.u T.u + H T.v T.v + 2 * H T.l T.n + 1) / 2) * h

theorem coulomb :
    T.einstein (raw θ ha) 0 y T.l T.n = maxwell θ a y.2.1 T.l T.n ^ 2 +
      maxwell θ a y.2.1 T.u T.v ^ 2 := by
  have h := ht.ln
  rw [split θ ha hr ht.hl] at h
  rw [einstein θ ha hr ht,maxwell_square,maxwell_square,←mul_add,projected_determinants θ ha hr ht]
  linear_combination (2 * q₀ θ a y.2.1 ^ 2) * h

omit hr in
lemma screen_decompose {B : Event} (hB : Tan y.2.2 B) (hL : (raw θ ha).g y B T.l = 0)
    (hN : (raw θ ha).g y B T.n = 0) :
    B = (raw θ ha).g y B T.u • T.u + (raw θ ha).g y B T.v • T.v := by
  simpa only [hL,hN,neg_zero,zero_smul,zero_add,show B.2.2 ⬝ᵥ y.2.2 = 0 from hB,
    sub_zero] using (ht.reconstruct B).symm

omit hr in
lemma screen_pairing {B : Event} (hL : (raw θ ha).g y B T.l = 0)
    (hN : (raw θ ha).g y B T.n = 0) (A : Event) :
    (raw θ ha).g y B A =
      (raw θ ha).g y B T.u * (raw θ ha).g y A T.u +
      (raw θ ha).g y B T.v * (raw θ ha).g y A T.v := by
  rw [←ht.contract_pair B A,Tetrad.contract,hL,hN,zero_mul,zero_mul,sub_zero,sub_zero]

omit hr in
lemma magnetic_area {A B : Event} (hA : Tan y.2.2 A) (hB : Tan y.2.2 B)
    (hAL : (raw θ ha).g y A T.l = 0) (hAN : (raw θ ha).g y A T.n = 0)
    (hBL : (raw θ ha).g y B T.l = 0) (hBN : (raw θ ha).g y B T.n = 0) :
    maxwell θ a y.2.1 A B ^ 2 =
      ((raw θ ha).g y A A * (raw θ ha).g y B B -
       (raw θ ha).g y A B * (raw θ ha).g y B A) * maxwell θ a y.2.1 T.u T.v ^ 2 := by
  rw [screen_pairing θ ha ht hAL hAN A,screen_pairing θ ha ht hBL hBN B,
    screen_pairing θ ha ht hAL hAN B,screen_pairing θ ha ht hBL hBN A]
  conv_lhs => rw [screen_decompose θ ha ht hA hAL hAN,screen_decompose θ ha ht hB hBL hBN]
  simp only [maxwell,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

omit hr ht

def Compatible (S : Complete) (Z : Test θ) (ψ : V3 → ℝ) :=
  ∀ (η : Angle) (s : ℝ), 0 < s →
    let y := sheet Z ψ s (sky η)
    ∀ T : Tetrad, T.Valid (raw θ Z.ha) y →
      T.l = generator Z η y.2.1 → T.n = normal Z ψ η s →
      T.einstein (raw θ Z.ha) 0 y T.l T.n = S.e (s,sky η)

lemma schwarzschild {ψ : V3 → ℝ} {Z : Test uncharged} (h : Schwarzschild S Z ψ) :
    Compatible uncharged S Z ψ := by
  intro η t ht z T hT _ _
  have hr : Z.a/2 < z.2.1 := (half_lt_self Z.ha).trans_le ((Z.domain η).ge ht.le)
  rw [einstein uncharged Z.ha hr hT,(h.vacuum η t ht).2.1]
  simp [q₀,charge,uncharged]

lemma reissner_nordstrom {ψ : V3 → ℝ} {A : Radiation} {Z : Test θ}
    (h : ReissnerNordstrom S A Z ψ) : Compatible θ S Z ψ := by
  intro η t ht z T hT hl hn
  have hr : Z.a/2 < z.2.1 := (half_lt_self Z.ha).trans_le ((Z.domain η).ge ht.le)
  let E := Exterior.angular Z ψ η t
  let M := raw θ Z.ha
  let J := coframe Z η z.2.1
  have te (i) : Tan z.2.2 (E i) := angular_tangent h.potential η ht.le i
  have hep (i) : M.g z (E i) T.l = 0 := by
    rw [hl,metric_eq θ Z.ha hr.le (te i),metric_symm]
    exact angular_orthogonal h.potential η ht.le i
  have hen (i) : M.g z (E i) T.n = 0 := by
    rw [hn,metric_eq θ Z.ha hr.le (te i)]
    exact angular_normal h.potential h.toSheet.rows η ht.le i
  have hg (i j) : M.g z (E i) (E j) = (Jᵀ * J) i j := by
    rw [metric_eq θ Z.ha hr.le (te i)]
    exact induced_affine h.potential η ht.le i j
  have hb := magnetic_area θ Z.ha hT (te 0) (te 1) (hep 0) (hen 0) (hep 1) (hen 1)
  rw [hg,hg,hg,hg,←det_fin_two,det_mul,det_transpose,←pow_two] at hb
  have hj : J.det ≠ 0 := (h.toSheet.rows.positive η ((Z.domain η).ge ht.le)).ne'
  rw [coulomb θ Z.ha hr hT,hl,hn,(h.electrovac η t ht).energy,
    (h.maxwell η t ht).electric,(h.maxwell η t ht).magnetic]
  congr 1
  change _ = (maxwell θ Z.a z.2.1 (E 0) (E 1) / J.det) ^ 2
  rw [div_pow,hb]
  field_simp
end Ambient

end Exterior

end NullPenrose.ShearedFit.RN
