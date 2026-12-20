module

public import NullPenrose.Characteristic.WeightedAspect
public import NullPenrose.Characteristic.SkyMomentum

/-!
# The Lorentz-invariant finite inequality for shear-free generators

All terms, including the dipole and the angular fit, are recovered from
one sheet with its two specified cuts. Equality is characterized in an
actual rest frame.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

open Boost SkyMomentum

namespace SmoothBalanceSheet

variable (S : SmoothBalanceSheet)

/-- The spatial part of the measured four-vector, with precisely the same
density as the measured energy `S.toDatum.En2 / 2`. -/
def dipole : FiniteInequality.E3 := SkyMomentum.dipole S.toDatum.LHS

lemma pair_split (v : V3) (t : ℝ) :
    pair v t S.toDatum.LHS = S.geometricMean v t + pair v t S.excess := by
  have he := pair_add S.geometricAspect_cont S.C2_excess v t
  simp only [geometricAspect, sub_add_cancel] at he
  exact he

lemma pair_excess_nonneg (h : S.Admissible) (v : V3) (t : ℝ) :
    0 ≤ pair v t S.excess :=
  integral_nonneg fun _ => mul_nonneg (fac_pos _ _ _).le (S.excess_nonneg h _ _)

/-- Vanishing initial pressure and vanishing transverse energy along each
generator on the closed cylinder. -/
def VacuumTrace : Prop :=
  ∀ θ φ, S.p0 (nVec θ φ) = 0 ∧
    ∀ s ∈ Icc 0 (S.T (nVec θ φ)), S.ee s θ φ = 0

lemma pair_excess_zero (h : S.Admissible) (v : V3) (t : ℝ) :
    pair v t S.excess = 0 ↔ S.VacuumTrace := by
  constructor
  · intro he θ φ
    have hC : C2 (fun θ φ => fac v t (nVec θ φ) * S.excess θ φ) :=
      (C2_comp (fac_C2 v t).continuous).fun_mul S.C2_excess
    have hz := sky_zero hC (fun _ _ =>
      mul_nonneg (fac_pos _ _ _).le (S.excess_nonneg h _ _)) he
    obtain ⟨ω, hω, hωx⟩ := exists_skyDomain_nVec (nVec_unit θ φ)
    have hx := S.excess_zero h ω.1 ω.2
      ((mul_eq_zero.mp (hz ω hω)).resolve_left (fac_pos _ _ _).ne')
    unfold ee at hx ⊢
    rw [hωx] at hx
    exact hx
  · intro he
    have hm (θ φ : ℝ) : S.matter θ φ = 0 := by
      have h0 := intervalIntegral.integral_congr_Ioo_of_le (S.hTpos θ φ).le
        (f := fun s => S.r s θ φ ^ 2 * S.ee s θ φ)
        (g := fun _ => (0 : ℝ)) (μ := volume) (fun s hs => by
          dsimp only
          rw [(he θ φ).2 s ⟨hs.1.le, hs.2.le⟩, mul_zero])
      simpa [matter] using h0
    have hp := fun θ φ => (he θ φ).1
    simp [pair, excess, hm, hp]

lemma mass_pos (hν : 0 ≤ S.ν) : 0 < FiniteInequality.mν S.ν S.aC := by
  have h := S.aC_pos
  unfold FiniteInequality.mν
  positivity

/-- Every boosted time component satisfies the finite bound on these same
physical cuts. No family of fitted data indexed by the boosts is required. -/
theorem pair_ge (h : S.Admissible) (hν : 0 ≤ S.ν) (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    2 * FiniteInequality.mν S.ν S.aC ≤ pair v t S.toDatum.LHS := by
  rw [FiniteInequality.mν, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), S.pair_split]
  exact le_add_of_le_of_nonneg (S.geometric_ge h.noNull h.momentum hν hv t)
    (S.pair_excess_nonneg h v t)

theorem pair_eq_iff (h : S.Admissible) (hν : 0 ≤ S.ν) {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    pair v t S.toDatum.LHS = 2 * FiniteInequality.mν S.ν S.aC ↔
      S.RestGeometry v t ∧ S.VacuumTrace := by
  rw [FiniteInequality.mν, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), S.pair_split,
    ← S.geometric_eq_iff h.noNull h.momentum hν hv t, ← S.pair_excess_zero h v t]
  have hg := S.geometric_ge h.noNull h.momentum hν hv t
  have hx := S.pair_excess_nonneg h v t
  constructor
  · intro he
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂, add_zero]

/-- **Theorem 1**, invariant form on an arbitrary smooth shear-free cylinder
with zero null flux. The last cut can move with direction. -/
theorem thm_finite (h : S.Admissible) (hν : 0 ≤ S.ν) :
    Real.sqrt (‖S.dipole‖ ^ 2 + FiniteInequality.mν S.ν S.aC ^ 2) ≤ S.toDatum.En2 / 2 :=
  invariant S.toDatum.C2_LHS (S.mass_pos hν) (S.pair_ge h hν)

/-- Equality is equivalent to the existence of a rest frame with round
initial data, zero initial connection, pressure and transverse energy. -/
theorem thm_finite_eq_iff (h : S.Admissible) (hν : 0 ≤ S.ν) :
    S.toDatum.En2 / 2 = Real.sqrt (‖S.dipole‖ ^ 2 + FiniteInequality.mν S.ν S.aC ^ 2) ↔
      ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ S.RestGeometry v t ∧ S.VacuumTrace := by
  refine (invariant_eq_iff S.toDatum.C2_LHS (S.mass_pos hν) (S.pair_ge h hν)).trans ?_
  exact exists_congr fun v => exists_congr fun t => and_congr_right fun hv =>
    S.pair_eq_iff h hν hv t

end SmoothBalanceSheet

end

end NullPenrose.Characteristic
