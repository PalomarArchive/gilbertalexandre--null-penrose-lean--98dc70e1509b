module

public import NullPenrose.Restart.CompanionConstraints

/-!
# Conformal round screen with affine radial generator
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

namespace LongLeg

/-- A conformal screen jet with vanishing mixed terms. Slots 0 and 1
are respectively the affine generator and transverse null directions. -/
structure Screen where
  s : ℝ
  d : Coord
  H : Mat

def radiation (P n m : ℝ) : Companion.Data.Radiation := ⟨-P,0,n,m,0,0⟩

namespace Screen
variable (D : Screen)

def model : Companion.Data := ⟨D.s,D.d,D.H,0,0,0,0⟩

set_option maxHeartbeats 1500000 in
lemma focus (h : D.s ≠ 0) :
    D.model.jet.Ricci 0 0 = -D.H 0 0 / D.s + D.d 0 ^ 2 / (2 * D.s ^ 2) := by
  simp only [MetricJet.Ricci,MetricJet.principal,MetricJet.gammaDiff,D.model.variation h,
    quadratic,RadialChart.contraction,D.model.gamma h,Matrix.add_apply,Matrix.of_apply]
  simp [Companion.Data.jet,model,metricTable_inv h,Fin.sum_univ_four,dualTable,
    Companion.Data.upper,Companion.Data.inverseD,Companion.block]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
lemma mixed2 (h : D.s ≠ 0) (he : D.H 2 0 = D.H 0 2) :
    D.model.jet.Ricci 0 2 = -(D.H 0 2 / D.s - D.d 0 * D.d 2 / D.s ^ 2) / 2 := by
  simp only [MetricJet.Ricci,MetricJet.principal,MetricJet.gammaDiff,D.model.variation h,
    quadratic,RadialChart.contraction,D.model.gamma h,Matrix.add_apply,Matrix.of_apply]
  simp [Companion.Data.jet,model,metricTable_inv h,Fin.sum_univ_four,dualTable,
    Companion.Data.upper,Companion.Data.inverseD,Companion.block,he]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
lemma mixed3 (h : D.s ≠ 0) (he : D.H 3 0 = D.H 0 3) :
    D.model.jet.Ricci 0 3 = -(D.H 0 3 / D.s - D.d 0 * D.d 3 / D.s ^ 2) / 2 := by
  simp only [MetricJet.Ricci,MetricJet.principal,MetricJet.gammaDiff,D.model.variation h,
    quadratic,RadialChart.contraction,D.model.gamma h,Matrix.add_apply,Matrix.of_apply]
  simp [Companion.Data.jet,model,metricTable_inv h,Fin.sum_univ_four,dualTable,
    Companion.Data.upper,Companion.Data.inverseD,Companion.block,he]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
lemma electric (h : D.s ≠ 0) (P n m : ℝ) (dF : Index → Mat) (hs : dF 1 0 0 = 0) :
    D.model.jet.current (radiation P n m).form dF 0 = -dF 0 1 0 + D.d 0 / D.s * P +
      (dF 2 2 0 + dF 3 3 0) / D.s := by
  simp only [MetricJet.current,D.model.gamma h]
  simp [Companion.Data.jet,model,metricTable_inv h,Fin.sum_univ_four,dualTable,
    Companion.Data.upper,Companion.Data.Radiation.form,radiation,hs]
  field_simp
  ring

set_option maxHeartbeats 1300000 in
lemma stress_components (h : D.s ≠ 0) (P n m : ℝ) :
    D.model.flux (radiation P n m) 0 0 = 0 ∧
    D.model.flux (radiation P n m) 0 2 = 0 ∧
    D.model.flux (radiation P n m) 0 3 = 0 := by
  simp only [Companion.Data.flux,stress,raised,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.mul_apply,Matrix.transpose_apply,smul_eq_mul]
  simp only [Companion.Data.jet,model,metricTable_inv h]
  simp [Fin.sum_univ_four,dualTable,metricTable,
    Companion.Data.Radiation.form,radiation]

/-- Scalar equations for an expanding round null family with no Maxwell
radiation along the generator. The other two electric components are free. -/
structure Laws (ν P Pe : ℝ) : Prop where
  focus : D.H 0 0 = D.d 0 ^ 2 / (2*D.s)
  mixed₂ : D.H 0 2 = D.d 0 * D.d 2 / D.s
  mixed₃ : D.H 0 3 = D.d 0 * D.d 3 / D.s
  cross : D.H 0 1 =
    ((D.H 2 2 + D.H 3 3) / D.s - (D.d 2 ^ 2 + D.d 3 ^ 2) / D.s ^ 2) / 2 +
    D.s * P^2 - 3*ν*D.s
  electric : D.s * Pe + D.d 0 * P = 0

lemma frame (h : D.s ≠ 0) : NullBlock 1 0 D.model.jet.value := by
  have hw := D.model.frame h
  exact ⟨by decide,hw.unit,hw.symm,hw.generator,hw.transverse⟩

lemma angular (h : D.s ≠ 0) (A : Index → Index → ℝ) :
    angularTrace 1 0 D.model.jet.value A = (A 2 2 + A 3 3) / D.s := by
  rw [angularTrace,show screen 1 0 = {2,3} by decide]
  simp only [Companion.Data.jet,model,metricTable_inv h]
  simp [dualTable]
  ring

lemma rate (h : D.s ≠ 0) (a : Index) :
    GaugeData.Leg.expansion 1 0 D.model.jet.value D.model.jet.first a = D.d a / D.s := by
  rw [GaugeData.Leg.expansion,D.angular h]
  simp [Companion.Data.jet,model,Companion.block]
  ring

set_option maxHeartbeats 1100000 in
theorem constraints {g : Coord → Mat} {a : Coord → Coord} {p : Coord}
    {ν P n m Pe : ℝ} (h : D.s ≠ 0) (hD : D.H.IsSymm)
    (hg : matrixSmooth g) (hm : metricJet g p = D.model.jet)
    (hf : exterior a p = (radiation P n m).form)
    (hc : pdM (exterior a) p 1 0 0 = 0)
    (hp : pdM (exterior a) p 0 1 0 = -Pe)
    (ht : pdM (exterior a) p 2 2 0 = 0)
    (hz : pdM (exterior a) p 3 3 0 = 0)
    (L : D.Laws ν P Pe) : Constraints 1 0 g a ν p := by
  have hg₀ : g p = D.model.jet.value := congrArg MetricJet.value hm
  have hu := (D.frame h).unit
  rw [← hg₀] at hu
  have hr := jet_ricci hg hu
  rw [hm] at hr
  obtain ⟨hc₁,hc₂,hc₃⟩ := D.stress_components h P n m
  have hc₄ := (D.model.stress_components (radiation P n m) h).2.2.2
  simp only [radiation,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,neg_sq] at hc₄
  constructor
  · rw [EinsteinResidual,hr,hg₀,hf,D.focus h,L.focus]
    change _ + 3*ν*0 - D.model.flux (radiation P n m) 0 0 = 0
    rw [hc₁]
    field_simp
    ring
  · intro i hi
    rw [show screen 1 0 = {2,3} by decide] at hi
    simp at hi
    rw [EinsteinResidual,hr,hg₀,hf]
    rcases hi with rfl|rfl
    · change D.model.jet.Ricci 0 2 + 3*ν*0 - D.model.flux (radiation P n m) 0 2 = 0
      rw [D.mixed2 h (hD.apply 0 2),hc₂,L.mixed₂]
      field_simp
      ring
    · change D.model.jet.Ricci 0 3 + 3*ν*0 - D.model.flux (radiation P n m) 0 3 = 0
      rw [D.mixed3 h (hD.apply 0 3),hc₃,L.mixed₃]
      field_simp
      ring
  · rw [hg₀,D.angular h]
    simp only [EinsteinResidual,hr,hg₀,hf]
    change (D.model.jet.Ricci 2 2 + 3*ν*D.s - D.model.flux (radiation P n m) 2 2 +
      (D.model.jet.Ricci 3 3 + 3*ν*D.s - D.model.flux (radiation P n m) 3 3)) / D.s = 0
    apply div_eq_zero_iff.mpr
    left
    have tr := D.model.screenTrace h (hD.apply 0 1)
    change (D.model.jet.Ricci 2 2 + D.model.jet.Ricci 3 3) / 2 = D.H 0 1 -
      (0+0)/2 - (0^2+0^2)/4 -
      ((D.H 2 2 + D.H 3 3) / D.s - (D.d 2 ^ 2 + D.d 3 ^ 2) / D.s ^ 2) / 2 at tr
    rw [L.cross] at tr
    change (D.model.flux (radiation P n m) 2 2 + D.model.flux (radiation P n m) 3 3) / 2 =
      D.s * P^2 at hc₄
    linear_combination 2 * tr - 2 * hc₄
  · rw [jet_current,hm,hf,D.electric h P n m _ hc,hp,ht,hz]
    field_simp
    linear_combination L.electric

end Screen
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
