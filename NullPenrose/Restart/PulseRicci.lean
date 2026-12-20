module

public import NullPenrose.Restart.PulseStress

/-!
# The Ricci tensor of the complete two-jet
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

namespace Coefficients

variable (J : Coefficients)


set_option maxHeartbeats 2200000 in
theorem ricci_eq (ha : J.a ≠ 0) : J.jet.Ricci = J.ricciTable := by
  ext i j
  simp only [MetricJet.Ricci,MetricJet.principal,MetricJet.gammaDiff,J.variation_eq ha,
    quadratic,RadialChart.contraction,J.gamma_eq ha,Matrix.add_apply,Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [jet,g,metricTable_inv ha,Fin.sum_univ_four,dualTable,upper,changeInverse,dg,
      ddg,d01,d11,d12,d13,plane,tensor,ricciTable,isotropic,anisotropic,symmetricTable] <;>
    field_simp <;> ring


theorem scalar_eq (ha : J.a ≠ 0) :
    (∑ i, ∑ j, J.g⁻¹ i j * (J.maxwellTable - (3*J.ν) • J.g) i j) = -12 * J.ν := by
  simp only [g,metricTable_inv ha,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,Fin.sum_univ_four]
  simp [metricTable,dualTable,maxwellTable,symmetricTable]
  field_simp
  ring

theorem equations (ha : J.a ≠ 0) (he : J.electricTable = 0)
    (hr : J.ricciTable = J.maxwellTable - (3*J.ν) • J.g)
    {G H : Coord → Mat} (hg : matrixSmooth G) {p : Coord}
    (hJ : metricJet G p = J.jet) (hF : H p = J.F) (hd : pdM H p = J.dF) :
    EinsteinMaxwellAt G H J.ν p := by
  have hv : G p = J.g := congrArg MetricJet.value hJ
  have hi : IsUnit (G p) := hv.symm ▸ J.invertible ha
  refine ⟨hi,hv ▸ J.symmetric,hF ▸ J.alternating,?_,?_,?_⟩
  · intro i j k
    change pdM H p i j k + pdM H p j k i + pdM H p k i j = _
    rw [hd]
    exact J.closed i j k
  · rw [jet_current,hJ,hF,hd,J.electric_eq ha,he]
  · have hR : ricci G p = J.maxwellTable - (3*J.ν) • J.g := by
      rw [jet_ricci hg hi,hJ,J.ricci_eq ha,hr]
    have hs : RadialChart.scalar G p = -12 * J.ν := by
      simp only [RadialChart.scalar,hv,hR]
      exact J.scalar_eq ha
    rw [einstein,hR,hs,hv,hF,J.stress_eq ha]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply,smul_eq_mul]
    ring

end Coefficients

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
