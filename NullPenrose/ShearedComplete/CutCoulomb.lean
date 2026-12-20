module

public import NullPenrose.ShearedComplete.CutRigidity
public import NullPenrose.Uniformization.BondiRNSheet

/-!
# The converse angular estimate on a tilted Reissner–Nordström sheet

Reading the two-form on the immersed sheet determines the physical
wave by a common radial power law in the parallel coframe.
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


namespace Radiation.Cut

variable {A : Radiation} {S : D3Smooth} {θ : Voltage} {Z : Test θ} {p : V3 → ℝ}
  (h : Exterior.ReissnerNordstrom S.toComplete A Z p) (ω : Angle)

include h

lemma visible (hs : ContDiff ℝ 2 A.star) {s : ℝ} (hu : 0 ≤ s) :
    phase (Z.angle ω) * field A S ω s =
      C₀ θ Z.a (Z.d ω) (Z.radius s (sky ω)) := by
  have hr : ContinuousOn (fun s => Z.radius s (sky ω)) (Ici 0) :=
    fun _ hu => ((Z.domain ω).diff_R hu).continuousAt.continuousWithinAt
  have hp : ContinuousOn (fun t => C₀ θ Z.a (Z.d ω) (Z.radius t (sky ω))) (Ici 0) :=
    continuousOn_const.div (hr.pow 3) (fun _ hu => pow_ne_zero _ ((Z.domain ω).pos hu).ne')
  refine everywhere (continuousOn_const.mul (field_continuous hs S ω))
    (Complex.continuous_ofReal.comp_continuousOn hp) ?_ hu
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hx := h.rows ω u (le_of_lt hu)
  have hd : 0 < (Exterior.coframe Z ω (Z.radius u (sky ω))).det :=
    h.rows.positive ω ((Z.domain ω).ge (le_of_lt hu))
  have hv := (h.maxwell ω u hu).wave
  rw [Exterior.maxwell_dual h.potential h.rows ω (le_of_lt hu),Exterior.components_eq] at hv
  change phase _ * _ = _
  rw [field,← rotate]
  rw [D3Ray.rotated_M] at hx
  rw [hx]
  exact (Maxwell.epsilon_iff hd.ne').mpr hv


lemma trial_formula (hs : ContDiff ℝ 2 A.star) :
    Sub θ Z.a (trial A S θ Z.a ω) ∧ ∀ s ≥ 0,
       field A S ω s = ((Z.a/R θ Z.a (trial A S θ Z.a ω) s)^3 : ℝ) • field A S ω 0 := by
  have hz := norm_ne_zero_iff.mp (show ‖phase (Z.angle ω)‖ ≠ 0 by rw [norm_phase]; exact one_ne_zero)
  have hv := visible h ω hs (s := 0) le_rfl
  rw [Test.radius,(Z.domain ω).R_zero] at hv
  have ha := Z.ha
  rcases θ.property.1.eq_or_lt with ht|ht
  · rw [trial,impactValue,ite_eq_left ht.symm]
    refine ⟨⟨ha,le_rfl,div_pos (pow_pos ha _) (peak_pos θ)⟩,fun s hu => ?_⟩
    apply mul_left_cancel₀ hz
    rw [visible h ω hs hu,mul_smul_comm,hv]
    simp [C₀,RN.charge,←ht]
  have he : trial A S θ Z.a ω = Z.y (sky ω) := by
    have hm := congrArg Complex.normSq hv
    rw [map_mul,Complex.normSq_eq_norm_sq (phase _),norm_phase,one_pow,one_mul,
      Complex.normSq_ofReal] at hm
    rw [trial,impactValue,ite_eq_right ht.ne',hm,C₀,RN.charge,← Z.d_sq]
    field_simp
  rw [he]
  refine ⟨Z.domain ω,fun s hu => ?_⟩
  apply mul_left_cancel₀ hz
  rw [visible h ω hs hu,mul_smul_comm,hv,Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  unfold C₀ Test.radius
  have hr := (Z.domain ω).pos hu
  field_simp


lemma current_profile (hs : ContDiff ℝ 2 A.star) : Profile A S θ Z.a where
  sub x hx := by
    obtain ⟨u,v,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    rw [show nVec u v = sky (u,v) from rfl,candidate_eq]
    exact (trial_formula h _ hs).1
  wave s hu x hx := by
    obtain ⟨u,v,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    have hv : vector A S s (sky (u,v)) =
        (Z.a/R θ Z.a (trial A S θ Z.a (u,v)) s)^3 • vector A S 0 (sky (u,v)) := by
      rw [decomposition A S (u,v) hu,(trial_formula h _ hs).2 s hu,
        decomposition A S (u,v) le_rfl]
      simp only [Complex.smul_im,Complex.smul_re,smul_eq_mul]
      module
    rw [show nVec u v = sky (u,v) from rfl,candidate_eq,
      ← project_identify (u,v) (project_pull A S (u,v) hu),hv,map_smul,
      ← tangentMap_apply,← tangentMap_apply,map_smul]

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
