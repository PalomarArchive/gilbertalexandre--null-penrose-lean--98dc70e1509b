module

public import NullPenrose.Characteristic.Dyonic

/-!
# Explicit observed four-momentum of the tilted family

Saturation of the optimal boost determines the entire four-vector.
This gives examples with both charges, a moving graph, a nonzero
angular connection, and a nonzero spatial momentum.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

open Boost NullPenrose.ChargedPenrose SkyMomentum
open scoped InnerProductSpace

lemma boosted_value {A : ℝ → ℝ → ℝ} (hA : C2 A) {v : V3} (hv : v ⬝ᵥ v = 1)
    {t m : ℝ} (hp : pair v t A = 2 * m)
    (hi : Real.sqrt (‖dipole A‖ ^ 2 + m ^ 2) ≤ SkyMomentum.energy A) :
    SkyMomentum.energy A = cosh t * m ∧
      dipole A = (-sinh t * m) • (WithLp.toLp 2 v : FiniteInequality.E3) := by
  let a := (WithLp.toLp 2 v : FiniteInequality.E3)
  let E := SkyMomentum.energy A
  let p := inner ℝ a (dipole A)
  have hn : ‖a‖ = 1 := by
    have h : ‖a‖ ^ 2 = 1 := (norm_sq_toLp v).trans hv
    nlinarith [norm_nonneg a]
  have hc := abs_real_inner_le_norm a (dipole A)
  rw [hn, one_mul] at hc
  have hs := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hs
  change p ^ 2 ≤ _ at hs
  rw [pair_eq hA hv] at hp
  have hm : cosh t * E + sinh t * p = m := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hp
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2
  rw [Real.sq_sqrt (by positivity), ← hm] at hsq
  change _ ≤ E ^ 2 at hsq
  have he : ‖dipole A‖ ^ 2 - p ^ 2 + (sinh t * E + cosh t * p) ^ 2 ≤ 0 := by
    linear_combination hsq + (p ^ 2 - E ^ 2) * cosh_sq_sub_sinh_sq t
  have h0 : sinh t * E + cosh t * p = 0 :=
    eq_zero_of_pow_eq_zero (n := 2) (by linarith [sq_nonneg (sinh t * E + cosh t * p)])
  have h1 : p ^ 2 = ‖dipole A‖ ^ 2 := by rw [h0] at he; linarith
  have h2 : p = -sinh t * m := by
    linear_combination cosh t * h0 - sinh t * hm - p * cosh_sq_sub_sinh_sq t
  constructor
  · change E = _
    linear_combination cosh t * hm - sinh t * h0 - E * cosh_sq_sub_sinh_sq t
  · change dipole A = (-sinh t * m) • a
    rw [← h2]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, hn,
      real_inner_comm a, mul_one, sq_abs]
    change ‖dipole A‖ ^ 2 - 2 * (p * p) + p ^ 2 = 0
    nlinarith

namespace Model

variable (M : Model)

def mass : ℝ := phiQ M.ν (Real.sqrt (M.G ^ 2 + M.B ^ 2)) M.a / 2

lemma mass_pos (hν : 0 ≤ M.ν) : 0 < M.mass := by
  have ha := M.ha
  unfold mass phiQ
  positivity

theorem fourMomentum {T : V3 → ℝ} (H : M.fields.Physical M.ν T) (hν : 0 ≤ M.ν) :
    let A := M.maxwell.aspect M.fields M.ν H.smooth
    SkyMomentum.energy A = cosh M.t * M.mass ∧
    dipole A = (-sinh M.t * M.mass) • (WithLp.toLp 2 M.v : FiniteInequality.E3) := by
  let D := M.sourceFree H.smooth
  let X := D.sheet H
  have hp := (X.pair_phi_iff H.admissible.noNull H.momentum hν M.hv M.t).mpr
    ⟨M.restGeometry H, M.restCharge H⟩
  have he : phiQ X.ν X.Qc X.aC = 2 * M.mass := by
    change phiQ M.ν (M.maxwell.charge M.fields) M.fields.areaRadius = _
    rw [M.charge, M.area, mass]
    ring
  have hi := D.penrose_phi H hν
  rw [M.charge, M.area, ← D.observation H] at hi
  dsimp only
  rw [← D.observation H]
  exact boosted_value X.aspect_cont M.hv (hp.trans he) hi

theorem dipole_ne {T : V3 → ℝ} (H : M.fields.Physical M.ν T) (hν : 0 ≤ M.ν)
    (ht : M.t ≠ 0) : dipole (M.maxwell.aspect M.fields M.ν H.smooth) ≠ 0 := by
  rw [(M.fourMomentum H hν).2]
  refine smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ?_) (M.mass_pos hν).ne') ?_
  · exact Real.sinh_ne_zero.mpr ht
  · have h := (norm_sq_toLp M.v).trans M.hv
    intro hz
    simp [hz] at h

/-- Both charge components and the rapidity are nonzero. -/
def tilted : Model where
  ν := 1
  a := 1
  G := 3 / 10
  B := 2 / 5
  v := e3
  t := 1
  ha := one_pos
  hv := by simp [e3]

lemma tilted_physical : tilted.fields.Physical tilted.ν wT :=
  tilted.physical contDiff_wT fun θ φ => by linarith [wT_ge θ φ]

lemma tilted_torsion : tilted.fields.W (0, nVec (π / 2) 0) ≠ 0 := by
  rw [tilted.torsion, d, drift]
  refine smul_ne_zero (div_ne_zero (Real.sinh_ne_zero.mpr one_ne_zero)
    (fac_pos _ _ _).ne') ?_
  intro hz
  have h := congrFun hz 2
  simp [field, tproj, tilted, e3, nVec] at h

lemma tilted_threshold : ChargedPenrose.ae tilted.ν (Real.sqrt (tilted.G^2 + tilted.B^2)) ≤ tilted.a := by
  refine (ae_le (by exact zero_le_one) (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_le_iff]
  norm_num [tilted]

/-- A single explicitly normalized Lorentz metric with a moving graph,
both Maxwell charges and nonzero spatial momentum attaining equality. -/
theorem tilted_attains :
    let F := tilted.fields
    let J := tilted.maxwell
    let A := J.aspect F tilted.ν contDiff_wT
    F.Physical tilted.ν wT ∧ J.SourceFree F tilted.ν wT ∧
    wT (nVec 0 0) ≠ wT (nVec π 0) ∧
    F.W (0, nVec (π / 2) 0) ≠ 0 ∧
    J.electric F = 3 / 10 ∧ J.magnetic F = 2 / 5 ∧ dipole A ≠ 0 ∧
    SkyMomentum.energy A = Real.sqrt (‖dipole A‖ ^ 2 +
      mCharged tilted.ν (J.charge F) F.areaRadius ^ 2) := by
  dsimp only
  refine ⟨tilted_physical, tilted.sourceFree contDiff_wT, ?_, tilted_torsion,
    tilted.electric, tilted.magnetic,
    tilted.dipole_ne tilted_physical zero_le_one one_ne_zero, ?_⟩
  · norm_num [wT, nVec_two]
  · rw [tilted.charge, tilted.area]
    exact (tilted.equality_iff tilted_physical zero_le_one).mpr tilted_threshold

end Model

end Collar

end

end NullPenrose.Characteristic
