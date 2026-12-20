module

public import NullPenrose.ShearedComplete.AxialDivergence
public import NullPenrose.ShearedComplete.MetricPressure

/-!
# Densities, tangential currents and area on the sharp sheets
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


namespace AffineSphere

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner

namespace Profile

variable (P : Profile)

lemma volume (ω : ℝ × ℝ) (s : ℝ) :
    P.S.rawVolume (s,nVec ω.1 ω.2) = r7 P.δ P.ε s (nVec ω.1 ω.2 2)^2 := by
  rw [ScreenMetric.rawVolume, ScreenMetric.rawDet, det_block (axes_frame ω)]
  change √((skyBlock P.family.q ω s).det) = P.family.r (s,nVec ω.1 ω.2)^2
  rw [P.family.block_q,Matrix.det_smul,det_one,mul_one,Fintype.card_fin]
  exact Real.sqrt_sq (sq_nonneg _)

def physical := P.S.induced P.W 0 (P.p 0) P.W_smooth continuous_const (P.p_cont 0)
    P.dominant (fun _ hx => (P.initial 0 hx).ge)

lemma delay : P.physical.u = P.family.u := by
  funext x
  change P.T + P.family.u x - P.T = _
  abel

lemma saturated : P.physical.Saturated := by
  intro x hx
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [P.delay]
  have h := P.S.q_volume P.family.convergence (θ,φ) (s:=0) ⟨le_rfl,P.time.le⟩
  refine h.trans ((P.volume (θ,φ) 0).trans ?_)
  rw [r7, zero_add]
  rfl

lemma gradient (x : V3) :
    tgrad P.family.u x = (2*P.δ*P.ε*(1+P.ε*x 2)) • tproj x axis := by
  have h : grad P.family.u x = (2*P.δ*P.ε*(1+P.ε*x 2)) • axis := by
    ext i
    simp [grad, P.derivative,axis,Pi.single_apply, eq_comm]
  rw [tgrad,h,CapFamily.tproj_smul]

lemma connection (s : ℝ) (hs : s ∈ Ico 0 P.T) {x : V3} (hx : x ∈ S2) :
    P.physical.fitted.H (s,x) = dlogr6 P.ε (s/P.δ) (x 2) • tproj x axis := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [P.saturated.spin (θ,φ) hs,P.delay,P.gradient,smul_smul]
  congr 1
  change (1/r7 P.δ P.ε s _) * _ = _
  have h := P.scale
  have h₁ := r6_ne_of h (P.rpos hx hs.1).ne'
  rw [r7_eq h]
  change _ = 2 * P.ε * _ / r6 P.ε (s / P.δ) _
  field_simp

lemma J (s : ℝ) (hs : s ∈ Icc 0 P.T) {x : V3} (hx : x ∈ S2) :
    P.S.rawJ P.W (s,x) = wx7 P.δ P.ε s (x 2) • tproj x axis := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [← P.S.flux_eq P.family.convergence P.W (θ,φ) hs]
  refine (P.saturated.hodge (θ,φ) hs).trans ?_
  change tproj _ (P.W _) = _
  rw [P.W_at hx hs,CapFamily.tproj_smul]

end Profile

end AffineSphere

end

end NullPenrose.ShearedFit
