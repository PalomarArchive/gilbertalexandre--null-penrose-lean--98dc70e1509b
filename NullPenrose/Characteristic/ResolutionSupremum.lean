module

public import NullPenrose.Characteristic.ResolutionCylinder

/-!
# The sharp supremum for prescribed angular readings

The data consist of the normal electric field and the outgoing graph value
of the second expansion on the round last cut. We impose no condition on
unobserved high modes. The strict bound applies to every no-null-flux sheet
in the charged balance class. The approaching sheets have zero initial
expansion.
-/

@[expose] public section
set_option autoImplicit false
namespace NullPenrose.Characteristic.ChargedResolution
noncomputable section
open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.Characteristic.ZonalCaps

variable {ν Q X R : ℝ} {N : ℕ} {S : ChargedSheet}

def electric (S : ChargedSheet) (ω : ℝ × ℝ) :=
  let x := nVec ω.1 ω.2
  S.P (S.T x, x)

def pressure (S : ChargedSheet) (ω : ℝ × ℝ) := S.pg ω.1 ω.2

def test (p : MvPolynomial (Fin 3) ℝ) (ω : ℝ × ℝ) := MvPolynomial.eval (nVec ω.1 ω.2) p

/-- A round observation with normal electric field and prescribed low harmonics.
The graph geometry is stated directly on the terminal section. -/
structure Readings (ν Q X R : ℝ) (N : ℕ) (S : ChargedSheet) : Prop where
  cosmo : S.ν = ν
  noNull : S.NoNullFlux
  momentum : S.Momentum
  radius : ∀ θ φ, S.R1a (nVec θ φ) = R
  curvature : ∀ θ φ, S.Kg θ φ = 1 / R ^ 2
  connection : ∀ θ φ, S.Zamb (nVec θ φ) = 0
  divergence : ∀ θ φ, divS S.Zamb θ φ = 0
  magnetic : ∀ θ φ, S.B (S.T (nVec θ φ), nVec θ φ) = 0
  moments : ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
    (∫ ω, electric S ω * test p ω ∂skyProb) = Q / R ^ 2 * (∫ ω, test p ω ∂skyProb) ∧
    (∫ ω, pressure S ω * test p ω ∂skyProb) =
      (X - R - ν * R ^ 3) / R ^ 2 * (∫ ω, test p ω ∂skyProb)

lemma cont_pressure (S : ChargedSheet) : Continuous (pressure S) := S.C2_pg

lemma cont_electric (S : ChargedSheet) : Continuous (electric S) :=
  S.hP.comp ((S.hT.continuous.comp continuous_nVec).prodMk continuous_nVec)

lemma test_cont {p : MvPolynomial (Fin 3) ℝ} (hp : p.totalDegree ≤ N) :
    Continuous (test p) :=
  (SkyDesign.Degree.of_polynomial p hp).smooth.continuous.comp continuous_nVec

namespace Readings
variable (h : Readings ν Q X R N S)
include h

lemma means : (∫ ω, electric S ω ∂skyProb) = Q / R ^ 2 ∧
    (∫ ω, pressure S ω ∂skyProb) = (X - R - ν * R ^ 3) / R ^ 2 := by
  simpa [test] using h.moments 1 (by simp)

lemma R_pos : 0 < R := (h.radius 0 0) ▸ S.R1a_pos (nVec 0 0)

lemma aspect (θ φ : ℝ) :
    S.D.LHS θ φ = R + R ^ 2 * S.pg θ φ + ν * R ^ 3 := by
  have hr : S.D.R1 θ φ = R := (S.T_add_ua _).trans (h.radius θ φ)
  have hz : S.D.divZ θ φ = 0 := h.divergence θ φ
  have hv : ‖S.D.Z θ φ‖ ^ 2 = 0 := by
    change ‖S.Zf θ φ‖ ^ 2 = 0
    rw [S.Zf_sq, h.connection, zero_dotProduct]
  simp only [BalanceDatum.LHS, hr, hz, hv, mul_zero, zero_div, add_zero]
  change R ^ 3 * S.Kg θ φ + R ^ 2 * S.pg θ φ + S.ν * R ^ 3 = _
  rw [h.curvature, h.cosmo]
  field_simp [h.R_pos.ne']

lemma energy : S.D.En2 = X := by
  change (∫ ω, S.D.LHS ω.1 ω.2 ∂skyProb) = _
  simp_rw [h.aspect]
  have hi := (int_cont (cont_pressure S)).const_mul (R ^ 2)
  have hr : Integrable (fun _ => R) skyProb := integrable_const _
  have hk : Integrable (fun _ => ν * R ^ 3) skyProb := integrable_const _
  change (∫ ω, R + R ^ 2 * pressure S ω + ν * R ^ 3 ∂skyProb) = _
  rw [integral_add (hr.fun_add hi) hk, integral_add hr hi, integral_const_sky,
    integral_const_sky, integral_const_mul, h.means.2, mul_div_cancel₀ _ (pow_ne_zero 2 h.R_pos.ne')]
  ring

lemma admissible : S.Admissible := by
  refine ⟨h.noNull, h.momentum, fun θ φ s hs => ?_, S.hp0nn⟩
  exact le_trans (add_nonneg (sq_nonneg _) (sq_nonneg _)) (S.energy θ φ s hs)

theorem strict (hν : 0 ≤ ν) (hQ : 0 < Q) :
    S.aC + ν * S.aC ^ 3 < X := by
  have hn : 0 ≤ S.ν := by rw [h.cosmo]; exact hν
  have he : S.toSmoothBalanceSheet.toDatum.En2 = X := h.energy
  have hl := S.toSmoothBalanceSheet.energy_ge h.admissible hn
  have hne : S.toSmoothBalanceSheet.toDatum.En2 / 2 ≠ FiniteInequality.mν S.ν S.aC := by
    intro heq
    have hr := S.radial_of_energy_eq h.admissible hn heq
    have hz : electric S = fun _ => 0 := by
      funext ω
      have hs : S.T (nVec ω.1 ω.2) ∈ Icc 0 (S.T (nVec ω.1 ω.2)) :=
        ⟨(S.hTpos _ _).le, le_rfl⟩
      have he' := ((hr ω.1 ω.2).2.2 _ hs).2.2
      have ht : electric S ω ^ 2 + S.B (S.T (nVec ω.1 ω.2), nVec ω.1 ω.2) ^ 2 ≤
          S.ee (S.T (nVec ω.1 ω.2)) ω.1 ω.2 := S.energy _ _ _ hs
      rw [he', h.magnetic] at ht
      nlinarith
    have hg := h.means.1
    rw [hz, integral_zero] at hg
    exact (ne_of_lt (div_pos hQ (pow_pos h.R_pos 2))) hg
  have ht := lt_of_le_of_ne hl (Ne.symm hne)
  rw [he, FiniteInequality.mν, h.cosmo] at ht
  linarith

end Readings

/-- Subtract the constant part of the aspect and undo the nonzero radius factor. -/
lemma recover {d f h : ℝ × ℝ → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hR : 0 < R) {b : ℝ} (hd : ∀ ω, d ω = b + R ^ 2 * f ω)
    (hm : (∫ ω, d ω * h ω ∂skyProb) = X * (∫ ω, h ω ∂skyProb)) :
    (∫ ω, f ω * h ω ∂skyProb) = (X - b) / R ^ 2 * (∫ ω, h ω ∂skyProb) := by
  have hi := (int_cont hh).const_mul b
  have hj := (int_cont (hf.fun_mul hh)).const_mul (R ^ 2)
  have he : ∀ ω, d ω * h ω = b * h ω + R ^ 2 * (f ω * h ω) :=
    fun ω => by rw [hd]; ring
  simp_rw [he] at hm
  rw [integral_add hi hj, integral_const_mul, integral_const_mul] at hm
  field_simp [hR.ne']
  linarith

theorem Cuts.readings (C : Cuts)
    (hobs : ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
      smean (fun x => C.G x * MvPolynomial.eval x p) =
        Q * smean (fun x => MvPolynomial.eval x p) ∧
      (∫ ω, chDensity C.ν C.R C.u C.G ω.1 ω.2 * MvPolynomial.eval (nVec ω.1 ω.2) p ∂skyProb) =
        X * smean (fun x => MvPolynomial.eval x p)) :
    Readings C.ν Q X C.R N C.sheet := by
  refine ⟨rfl, C.noNull, C.momentum, fun θ φ => congrFun C.R1 (nVec θ φ), C.graph_K,
    fun θ φ => congrFun C.Z (nVec θ φ), fun θ φ => by simp [C.Z, divS], fun _ _ => rfl,
    fun p hp => ?_⟩
  obtain ⟨hg, he⟩ := hobs p hp
  constructor
  · have h₁ : ∀ ω : ℝ × ℝ, C.G (nVec ω.1 ω.2) = 0 + C.R ^ 2 * electric C.sheet ω := by
      intro ω
      dsimp only [electric]
      rw [C.electric_end, mul_div_cancel₀ _ (pow_ne_zero 2 C.R_pos.ne'), zero_add]
    simpa only [sub_zero] using recover (X := Q) (cont_electric C.sheet) (test_cont hp) C.R_pos h₁ hg
  · have h₂ : ∀ ω : ℝ × ℝ, chDensity C.ν C.R C.u C.G ω.1 ω.2 =
        C.R + C.ν * C.R ^ 3 + C.R ^ 2 * pressure C.sheet ω := by
      intro ω
      rw [← C.readout, pressure]
      ring
    rw [sub_sub]
    exact recover (X := X) (cont_pressure C.sheet) (test_cont hp) C.R_pos h₂ he

/-- Area radii obtained with the prescribed last-cut measurements. -/
def radii (ν Q X R : ℝ) (N : ℕ) (initialZero : Bool) : Set ℝ :=
  {a | ∃ S : ChargedSheet, Readings ν Q X R N S ∧
    (initialZero = true → ∀ x, S.p0 x = 0) ∧ a = S.aC}

lemma strict_radius {aplus a : ℝ} {z : Bool} (hν : 0 ≤ ν) (hQ : 0 < Q) (ha : 0 ≤ aplus)
    (h : a ∈ radii ν Q (aplus + ν * aplus ^ 3) R N z) : a < aplus := by
  obtain ⟨_, hS, _, rfl⟩ := h
  exact ChargedPenrose.aC_lt_aplus hν ha (hS.strict hν hQ)

/-- For each prescribed resolution a single sequence has all the required
readings. The same unattained supremum holds when p₀ is fixed at zero. -/
theorem prop_chresolution_lub {a₀ : ℝ} (hν : 0 ≤ ν) (hQ : 0 < Q)
    (hQa : Q < a₀) (haR : a₀ < R) (N : ℕ) :
    let E := a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R)
    ∃ aplus ∈ Ioo a₀ R, aplus + ν * aplus ^ 3 = E ∧
      ∀ z : Bool, IsLUB (radii ν Q E R N z) aplus ∧ aplus ∉ radii ν Q E R N z := by
  dsimp only
  obtain ⟨a, ha, he, u, G, hev, ht⟩ := prop_chresolution_exact hν hQ hQa haR N
  refine ⟨a, ha, he, fun z => ?_⟩
  rw [← he]
  have ha' := (hQ.trans (hQa.trans ha.1)).le
  have hi : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Real.sqrt (smean fun x => u δ x ^ 2) ∈ radii ν Q (a + ν * a ^ 3) R N z := by
    filter_upwards [hev] with δ hδ
    obtain ⟨hu, hg, _, hpt, _, _, hm⟩ := hδ
    obtain ⟨C, hν', hr, hu', hg'⟩ := Cuts.of_smooth ν (contDiff_infty.mp hu 2) hg.continuous
      (R := R) fun x hx => ⟨(hpt x hx).1, (hpt x hx).2.1⟩
    refine ⟨C.sheet, ?_, fun _ _ => rfl, by rw [C.area, hu']⟩
    rw [← hν', ← hr]
    apply C.readings
    rwa [hu', hg', hν', hr]
  refine ⟨⟨fun b hb => (strict_radius hν hQ ha' hb).le, fun y hy => ?_⟩,
    fun h => lt_irrefl a (strict_radius hν hQ ha' h)⟩
  exact le_of_tendsto ht (hi.mono fun _ hx => hy hx)

end
end NullPenrose.Characteristic.ChargedResolution
