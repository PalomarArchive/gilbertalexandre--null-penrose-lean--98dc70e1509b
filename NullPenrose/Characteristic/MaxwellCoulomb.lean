module

public import NullPenrose.Characteristic.MaxwellRest

/-!
# Coulomb geometry from a single spacetime sky

The equality data constrain the intrinsic metric, optical tensor,
torsion, transverse expansion, Einstein tensor and all three Maxwell
traces on the whole ruled segment. No transverse component of the
Maxwell field is prescribed.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

open EM NullPenrose.ChargedPenrose

namespace Chart

variable (C : Chart) (W : TwoForm) (ν : ℝ)

def Coulomb : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2)),
    let x := nVec ω.1 ω.2
    let z := (s,x)
    let u := C.S.aC
    let r := s + u
    let Q := C.S.charge (W.field C.S)
    let J := C.stress ν z (axes ω 0) (axes ω 1)
    skyBlock C.S.q ω s = r^2 • (1 : M2) ∧
    C.S.B ω s = (1/r) • (1 : M2) ∧
    tproj x (C.M.torsion z) = 0 ∧
    C.expansion z (axes ω 0) (axes ω 1) =
      (-s - ν*(r^3-u^3) + Q^2 * (1/u - 1/r))/r^2 ∧
    J ell = 0 ∧ (∀ i, J (horizontal (axes ω i)) = 0) ∧ J other = (Q / r^2)^2 ∧
    W.radiation z = 0 ∧ W.electric z = C.S.fluxMean W.electric / r^2 ∧
      (W.field C.S).b z = C.S.fluxMean (W.field C.S).b / r^2

lemma coulomb_iff (h : C.S.NullConvergence) :
    C.Coulomb W ν ↔ C.S.ChargedFields C.M.torsion ((C.data h).energy ν) (C.data h).p
      (W.field C.S) ν center.v center.t := by
  unfold Coulomb ScreenMetric.ChargedFields
  refine forall_congr' fun ω => forall_congr' fun s => forall_congr' fun hs => ?_
  let z := (s,nVec ω.1 ω.2)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have F : Frame (axes ω 0) (axes ω 1) z.2 := axes_frame ω
  have hm : (∀ i, C.stress ν z (axes ω 0) (axes ω 1) (horizontal (axes ω i)) = 0) ↔
      C.S.Jm C.M.torsion ω s = 0 := by
    have he (i) :
        C.stress ν z (axes ω 0) (axes ω 1) (horizontal (axes ω i)) =
          C.S.Jm C.M.torsion ω s i := by
      rw [C.stress_mixed h hz F ν (Screen.tangent F i)]
      exact (C.S.collar_ricci h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h) ω hs).2 i
    simp only [he,funext_iff,Pi.zero_apply]
  dsimp only
  rw [C.expansion_eq h hz F,C.null_stress ν ω hs,hm,C.stress_other h hz F,
    ← (C.data h).energy_eq hz F]
  simp only [EM.center,Real.cosh_zero,Real.sinh_zero,zero_mul,add_zero,div_one,
    zero_smul,smul_zero,zero_dotProduct,mul_zero,one_pow,one_mul,mul_eq_zero,
    OfNat.ofNat_ne_zero,false_or]
  rfl

end Chart

namespace Affine.Segment

variable (A : Segment) (S : Sky A.geometry) {W U : TwoForm} {ν : ℝ}
  (hs : SourceFree W U A.geometry.M A.geometry.T)
  (hm : W.ResidualEnergy A.geometry ν) (hν : 0 ≤ ν)

include hs hm hν

theorem charged_fixed :
    SkyMomentum.energy (S.charged W U ν) =
        mCharged ν (initialCharge A.geometry.M W) A.geometry.aC ↔
      ChargedPenrose.ae ν (initialCharge A.geometry.M W) ≤ A.geometry.aC ∧
        S.normalized.Coulomb (W.pull S.input.map) ν := by
  have H := A.admissible hm.energy S
  let C := S.normalized
  let h := H.dominant.convergence
  let D := C.data h
  rw [S.charged_eq hs H,← S.charge_eq W,← S.area,S.normalized.coulomb_iff _ ν h]
  exact EM.fixed_charge C.S C.M.torsion (D.energy ν) D.p
    (C.torsion_C2.of_le (by norm_num)) (D.energy_cont ν) D.p_C2.continuous H.optical.expansion
    (C.S.collar_cross h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h) ν)
    (S.field W) hν (paired_input S.input hs.paired).closedFields
    ((remaining_input S.input hm.remaining).remaining h)

end Affine.Segment

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
