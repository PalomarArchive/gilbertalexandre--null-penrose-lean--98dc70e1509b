module

public import NullPenrose.Characteristic.MaxwellInvariant
public import NullPenrose.Characteristic.CollarStress

/-!
# Tilted dyonic moving-cut solutions

The Maxwell form and metric are defined independently. Their equations
and the measured charges are checked directly, including both of the
closed pullbacks and both stress projections.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

open Boost NullPenrose.ChargedPenrose

namespace Model

variable (M : Model)

def coulomb (c : ℝ) (z : ℝ × V3) : ℝ :=
  c / fac M.v M.t z.2 ^ 2 / M.fields.q z

lemma coulomb_C1 (c : ℝ) : ContDiff ℝ 1 (M.coulomb c) :=
  (contDiff_const.div
    ((((fac_C2 M.v M.t).of_le (by norm_num) : ContDiff ℝ 1 _).comp contDiff_snd).pow 2)
    (fun _ => pow_ne_zero _ (fac_pos _ _ _).ne')).div M.fields.hq1
      (fun z => (M.fields.q_pos z).ne')

lemma coulomb_flux (c : ℝ) (s : ℝ) (x : V3) :
    M.fields.q (s, x) * M.coulomb c (s, x) = c / fac M.v M.t x ^ 2 := by
  rw [coulomb, mul_div_cancel₀ _ (M.fields.q_pos _).ne']

def maxwell : Maxwell where
  P := M.coulomb M.G
  B := M.coulomb M.B
  t _ := 0
  j _ := 0
  hP := M.coulomb_C1 M.G
  hB := M.coulomb_C1 M.B
  ht := contDiff_const
  hj := contDiff_const
  tt := by simp
  jt := by simp

theorem saturates {s : ℝ} (hs : 0 ≤ s) (θ φ : ℝ) :
    M.maxwell.stress M.fields s θ φ ell ell = M.fields.RicLL s θ φ ∧
    M.maxwell.stress M.fields s θ φ ell other = M.fields.EinsteinLN s θ φ + 3 * M.ν := by
  rw [M.focus hs, M.einstein hs, Maxwell.stress_null, Maxwell.stress_cross]
  simp only [maxwell, coulomb, C, zero_dotProduct, mul_zero, zero_div, true_and]
  ring

theorem sourceFree {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) :
    M.maxwell.SourceFree M.fields M.ν T where
  faraday θ φ s hs := by
    rw [M.maxwell.closure_iff M.fields hT.continuous (fun _ _ _ => rfl) hs.2]
    exact (hasDerivAt_const s (M.B / fac M.v M.t (nVec θ φ) ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => M.coulomb_flux M.B t _)
  gauss θ φ s hs := by
    rw [M.maxwell.dual.closure_iff M.fields hT.continuous
      (fun _ _ _ => by simp [Maxwell.dual, maxwell]) hs.2]
    refine (hasDerivAt_const s (-(M.G / fac M.v M.t (nVec θ φ) ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    change M.fields.q (t, nVec θ φ) * (-M.coulomb M.G (t, nVec θ φ)) = _
    rw [mul_neg, M.coulomb_flux]
  ll θ φ _ hs := (M.saturates hs.1.le θ φ).1.le
  ln θ φ _ hs := (M.saturates hs.1 θ φ).2.le

lemma density_mean (c : ℝ) :
    (∫ ω, c / fac M.v M.t (nVec ω.1 ω.2) ^ 2 ∂skyProb) = c := by
  simp_rw [show ∀ y : ℝ, c / y = c * (1 / y) from fun _ => by ring]
  rw [integral_const_mul, inverse_mean M.hv, mul_one]

lemma electric : M.maxwell.electric M.fields = M.G := by
  change (∫ ω, M.fields.q (0, nVec ω.1 ω.2) * M.coulomb M.G (0, nVec ω.1 ω.2) ∂skyProb) = _
  simp_rw [M.coulomb_flux]
  exact M.density_mean _

lemma magnetic : M.maxwell.magnetic M.fields = M.B := by
  change (∫ ω, M.fields.q (0, nVec ω.1 ω.2) * M.coulomb M.B (0, nVec ω.1 ω.2) ∂skyProb) = _
  simp_rw [M.coulomb_flux]
  exact M.density_mean _

lemma charge : M.maxwell.charge M.fields = Real.sqrt (M.G ^ 2 + M.B ^ 2) := by
  rw [Maxwell.charge, M.electric, M.magnetic]

lemma area : M.fields.areaRadius = M.a := by
  unfold Fields.areaRadius
  simp_rw [M.density, M.R_eq le_rfl, zero_add, u, cut, div_pow]
  rw [M.density_mean, Real.sqrt_sq M.ha.le]

lemma torsion (x : V3) : M.fields.W (0, x) = M.d x := by
  rw [M.connection, M.R_eq le_rfl, zero_add, div_self (M.u_pos x).ne', one_smul]

lemma restGeometry {T : V3 → ℝ} (H : M.fields.Physical M.ν T) :
    H.sheet.RestGeometry M.v M.t := by
  intro θ φ
  let x := nVec θ φ
  change fac M.v M.t x * M.fields.r (0, x) = M.fields.areaRadius ∧
    M.fields.W (0, x) - M.d x = 0
  rw [M.radius, M.R_eq le_rfl, zero_add, u, cut, mul_div_cancel₀ _ (fac_pos _ _ _).ne',
    M.area, M.torsion, sub_self]
  exact ⟨rfl, rfl⟩

lemma restCharge {T : V3 → ℝ} (H : M.fields.Physical M.ν T) :
    ((M.sourceFree H.smooth).sheet H).RestCharge M.v M.t := by
  intro θ φ
  let x := nVec θ φ
  refine ⟨M.initial _, ?_, ?_, fun s hs => ?_⟩
  · change fac M.v M.t x ^ 2 * (M.fields.q (0, x) * M.coulomb M.G (0, x)) =
      M.maxwell.electric M.fields
    rw [M.coulomb_flux, M.electric, mul_div_cancel₀ _ (pow_ne_zero _ (fac_pos _ _ _).ne')]
  · change fac M.v M.t x ^ 2 * (M.fields.q (0, x) * M.coulomb M.B (0, x)) =
      M.maxwell.magnetic M.fields
    rw [M.coulomb_flux, M.magnetic, mul_div_cancel₀ _ (pow_ne_zero _ (fac_pos _ _ _).ne')]
  · change M.fields.r (s, x) ^ 4 * M.fields.energy M.ν (s, x) =
      (M.fields.q (0, x) * M.coulomb M.G (0, x)) ^ 2 +
      (M.fields.q (0, x) * M.coulomb M.B (0, x)) ^ 2
    rw [M.coulomb_flux, M.coulomb_flux, M.fields.energy_eq, M.einstein hs.1,
      C, Fields.q]
    have hr := M.fields.r_pos (s, x)
    have hf := fac_pos M.v M.t x
    dsimp only [x] at hr hf ⊢
    field_simp

theorem reissnerNordstrom {T : V3 → ℝ} (H : M.fields.Physical M.ν T) :
    M.maxwell.ReissnerNordstrom M.fields M.ν T M.v M.t := by
  let D := M.sourceFree H.smooth
  rw [D.frame_iff H]
  exact (D.sheet H).rn_of_rest H.admissible.noNull H.momentum M.hv
    (M.restGeometry H) (M.restCharge H)

theorem equality_iff {T : V3 → ℝ} (H : M.fields.Physical M.ν T) (hν : 0 ≤ M.ν) :
    SkyMomentum.energy (M.maxwell.aspect M.fields M.ν H.smooth) =
      Real.sqrt (‖SkyMomentum.dipole (M.maxwell.aspect M.fields M.ν H.smooth)‖ ^ 2 +
        mCharged M.ν (Real.sqrt (M.G ^ 2 + M.B ^ 2)) M.a ^ 2) ↔
      ChargedPenrose.ae M.ν (Real.sqrt (M.G ^ 2 + M.B ^ 2)) ≤ M.a := by
  rw [← M.charge, ← M.area, (M.sourceFree H.smooth).rigidity H hν]
  exact and_iff_left ⟨M.v, M.t, M.hv, M.reissnerNordstrom H⟩

end Model

end Collar

end

end NullPenrose.Characteristic
