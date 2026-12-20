module

public import NullPenrose.Restart.CompanionCurvature
public import NullPenrose.Restart.CompanionField

/-!
# From the four scalar constraint equations to the physical constraints
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion

namespace Data
variable (D : Data)

/-- The equations for a conformal screen, with the density s multiplying
the electric scalar and both mixed components. -/
structure Laws (F : Radiation) (ν Pe tx zy : ℝ) : Prop where
  focus : D.H 1 1 = D.d 1 ^ 2 / (2*D.s) - 2 * (F.t^2 + F.z^2)
  electric : D.s * Pe + D.d 1 * F.P = tx + zy
  mixed₂ : D.s * D.X 1 + D.d 1 * D.x = D.H 1 2 - D.d 1 * D.d 2 / D.s +
    4 * (D.s * F.P * F.t + F.B * F.z)
  mixed₃ : D.s * D.Y 1 + D.d 1 * D.y = D.H 1 3 - D.d 1 * D.d 3 / D.s +
    4 * (D.s * F.P * F.z - F.B * F.t)
  cross : D.H 0 1 = (D.X 2 + D.Y 3) / 2 + (D.x^2 + D.y^2) / 4 +
    ((D.H 2 2 + D.H 3 3) / D.s - (D.d 2 ^ 2 + D.d 3 ^ 2) / D.s ^ 2) / 2 +
    D.s * F.P^2 + F.B^2 / D.s - 3*ν*D.s

lemma frame (h : D.s ≠ 0) : NullBlock 0 1 D.jet.value := by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,jet,metricTable_det,isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr (pow_ne_zero 2 h)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [jet,metricTable]
  · intro i; fin_cases i <;> simp [jet,metricTable]
  · intro i; fin_cases i <;> simp [jet,metricTable]

lemma angular (h : D.s ≠ 0) (A : Index → Index → ℝ) :
    angularTrace 0 1 D.jet.value A = (A 2 2 + A 3 3) / D.s := by
  rw [angularTrace,show screen 0 1 = {2,3} by decide]
  simp only [jet,metricTable_inv h]
  simp [dualTable]
  ring

lemma rate (h : D.s ≠ 0) (a : Index) :
    GaugeData.Leg.expansion 0 1 D.jet.value D.jet.first a = D.d a / D.s := by
  rw [GaugeData.Leg.expansion,D.angular h]
  simp [jet,block]
  ring

set_option maxHeartbeats 1300000 in
theorem constraints {g : Coord → Mat} {a : Coord → Coord} {p : Coord}
    {F : Radiation} {ν Pe tx zy : ℝ} (h : D.s ≠ 0) (hD : D.H.IsSymm)
    (hg : matrixSmooth g) (hm : metricJet g p = D.jet) (hf : exterior a p = F.form)
    (hc : pdM (exterior a) p 0 1 1 = 0)
    (hp : pdM (exterior a) p 1 0 1 = -Pe)
    (ht : pdM (exterior a) p 2 2 1 = -tx)
    (hz : pdM (exterior a) p 3 3 1 = -zy)
    (L : D.Laws F ν Pe tx zy) : Constraints 0 1 g a ν p := by
  have hg₀ : g p = D.jet.value := congrArg MetricJet.value hm
  have hu := (D.frame h).unit
  rw [← hg₀] at hu
  have hr := jet_ricci hg hu
  rw [hm] at hr
  obtain ⟨hc₁,hc₂,hc₃,hc₄⟩ := D.stress_components F h
  have h₁₂ : D.H 2 1 = D.H 1 2 := hD.apply 1 2
  have h₁₃ : D.H 3 1 = D.H 1 3 := hD.apply 1 3
  have h₀₁ : D.H 1 0 = D.H 0 1 := hD.apply 0 1
  constructor
  · rw [EinsteinResidual,hr,hg₀,hf,D.focus h,L.focus]
    rw [show D.jet.value 1 1 = 0 by simp [jet,metricTable]]
    change _ + 3*ν*0 - D.flux F 1 1 = 0
    rw [hc₁]
    field_simp
    ring
  · intro i hi
    rw [show screen 0 1 = {2,3} by decide] at hi
    simp at hi
    rw [EinsteinResidual,hr,hg₀,hf]
    rcases hi with rfl|rfl
    · change D.jet.Ricci 1 2 + 3*ν*0 - D.flux F 1 2 = 0
      rw [D.mixed2 h h₁₂,hc₂]
      field_simp
      linear_combination (norm := (field_simp; ring)) D.s * L.mixed₂
    · change D.jet.Ricci 1 3 + 3*ν*0 - D.flux F 1 3 = 0
      rw [D.mixed3 h h₁₃,hc₃]
      field_simp
      linear_combination (norm := (field_simp; ring)) D.s * L.mixed₃
  · rw [hg₀,D.angular h]
    simp only [EinsteinResidual,hr,hg₀,hf]
    change (D.jet.Ricci 2 2 + 3*ν*D.s - D.flux F 2 2 +
      (D.jet.Ricci 3 3 + 3*ν*D.s - D.flux F 3 3)) / D.s = 0
    apply div_eq_zero_iff.mpr
    left
    have tr := D.screenTrace h h₀₁
    rw [L.cross] at tr
    linear_combination 2 * tr - 2 * hc₄
  · rw [jet_current,hm,hf,D.electric F h _ hc,hp,ht,hz]
    field_simp
    linear_combination L.electric

end Data
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
