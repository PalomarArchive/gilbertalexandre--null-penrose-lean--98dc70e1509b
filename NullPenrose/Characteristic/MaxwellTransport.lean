module

public import NullPenrose.Characteristic.MaxwellScreenEnd
public import NullPenrose.Characteristic.MaxwellIntegral

/-!
# Conservation of both Maxwell charges

After parametrization by the terminal sky the magnetic component
can change sign only under orientation reversal. The electric
component and the magnitude of the Maxwell charge are unchanged.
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

namespace EM

variable {W U : TwoForm} {C : Chart}

theorem magnetic_integral (hc : ∀ z ∈ tube C.S.T, W.ClosedAt (atH z)) :
    (∫ ω : ℝ × ℝ, W.graphFlux C.S.T ω.1 ω.2 ∂skyProb) = C.S.fluxMean (W.field C.S).b := by
  have he := terminal_mean (C.S.time.of_le (by norm_num)) (fun x hx => (C.S.hT x hx).le)
    W.density_C2.continuous (W.current_C2.of_le (by norm_num))
    (fun z _ => show crossProduct (W.radiation z) z.2 ⬝ᵥ z.2 = 0 by
      rw [← cross_anticomm,neg_dotProduct,cross_self_dot,neg_zero])
    (fun θ φ s hs => W.conservation s θ φ (hc _ ⟨nVec_dot_self _ _,Ioo_subset_Icc_self hs⟩))
  refine Eq.trans ?_ (he.trans ?_) <;>
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  · exact W.graphFlux_eq _ _ _
  · dsimp only [RN.sky]
    rw [C.S.rawVolume_eq ω ⟨le_rfl,(C.S.hT _ (nVec_dot_self _ _)).le⟩,W.magnetic]

theorem Paired.electric_integral (h : Paired W U C.M C.S.T) :
    (∫ ω : ℝ × ℝ, C.S.fieldTrace W.electric (C.S.rawJ W.radiation) (nVec ω.1 ω.2) ∂skyProb) =
      C.S.fluxMean W.electric := by
  let ρ := fun z => C.S.volume z * W.electric z
  let J := C.S.smoothJ W.radiation
  have ht (z : Base) (hz : z ∈ tube C.S.T) : J z ⬝ᵥ z.2 = 0 := by
    dsimp only [J]
    rw [(C.S.smoothJ_near _ hz).eq_of_nhds,ScreenMetric.rawJ,smul_dotProduct,adj_tangent hz.1,
      smul_zero]
  have hd (θ φ s : ℝ) (hs : s ∈ Ioo 0 (C.S.T (nVec θ φ))) :
      HasDerivAt (fun t => ρ (t,nVec θ φ)) (jdiv J s θ φ) s := by
    have hz : (s,nVec θ φ) ∈ tube C.S.T := ⟨nVec_dot_self _ _,Ioo_subset_Icc_self hs⟩
    dsimp only [J]
    rw [jdiv,(C.S.smoothJ_near _ hz).fderiv_eq (𝕜 := ℝ)]
    refine (h.closedFields (θ,φ) s hs).1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    dsimp only [RN.sky,ρ]
    rw [C.S.rawVolume_eq (θ,φ) (Ioo_subset_Icc_self ht)]
    rfl
  have he := terminal_mean (C.S.time.of_le (by norm_num)) (fun x hx => (C.S.hT x hx).le)
    (C.S.volume_C4.continuous.mul W.electric_C2.continuous)
    (C.S.smoothJ_C1 _ (W.radiation_C2.of_le (by norm_num))) ht hd
  refine Eq.trans ?_ (he.trans ?_) <;>
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  · have hz : (C.S.T (nVec ω.1 ω.2),nVec ω.1 ω.2) ∈ tube C.S.T :=
      ⟨nVec_dot_self _ _,(C.S.hT _ (nVec_dot_self _ _)).le,le_rfl⟩
    dsimp only [ScreenMetric.fieldTrace,terminal]
    rw [(C.S.smoothJ_near _ hz).eq_of_nhds,C.S.rawVolume_eq ω hz.2]
    rfl
  · dsimp only [RN.sky]
    rw [C.S.rawVolume_eq ω ⟨le_rfl,(C.S.hT _ (nVec_dot_self _ _)).le⟩]
    rfl

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
