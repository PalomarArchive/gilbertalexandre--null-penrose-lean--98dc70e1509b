module

public import NullPenrose.Characteristic.MaxwellDual

/-!
# The two source-free equations in affine coordinates

A common sign in the electric density and its current is harmless
even when no orientation has been chosen for the auxiliary tetrads.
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

theorem Sign.conservation {f g : Base → ℝ} {X Y : Base → V3}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y)
    {T : V3 → ℝ} (ht : Continuous T)
    (h : ∀ z ∈ tube T, (f z,X z) = (g z,Y z) ∨ (f z,X z) = -(g z,Y z))
    {s θ φ : ℝ} (hs : s ∈ Ioo 0 (T (nVec θ φ)))
    (he : HasDerivAt (fun t => f (t,nVec θ φ)) (jdiv X s θ φ) s) :
    HasDerivAt (fun t => g (t,nVec θ φ)) (jdiv Y s θ φ) s := by
  let z := (s,nVec θ φ)
  have hd := Sign.tangent (hf.prodMk hX) (hg.prodMk hY) ht h (nVec_dot_self _ _) hs
  have he' := (radial_deriv (hf.differentiable one_ne_zero z)).unique he
  refine (radial_deriv (hg.differentiable one_ne_zero z)).congr_deriv ?_
  have d₁ := ((hf.differentiable one_ne_zero z).hasFDerivAt.prodMk
    (hX.differentiable one_ne_zero z).hasFDerivAt).fderiv
  have d₂ := ((hg.differentiable one_ne_zero z).hasFDerivAt.prodMk
    (hY.differentiable one_ne_zero z).hasFDerivAt).fderiv
  dsimp only [z] at d₁ d₂
  simp only [d₁,d₂,ContinuousLinearMap.prod_apply] at hd
  rcases hd with hd|hd <;>
    have h0 := congrArg Prod.fst (hd (1,0) (zero_dotProduct _)) <;>
    have hu := congrArg Prod.snd (hd (0,eθ θ φ) (frameS θ φ).hux) <;>
    have hv := congrArg Prod.snd (hd (0,eφ θ φ) (frameS θ φ).hvx) <;>
    simp only [Prod.fst_neg,Prod.snd_neg] at h0 hu hv <;>
    rw [radial,jdiv,h0,hu,hv] at he' <;>
    (try simp only [neg_dotProduct] at he') <;>
    rw [radial,jdiv] <;> linarith only [he']

theorem Paired.closedFields {W U : TwoForm} {C : Chart}
    (h : Paired W U C.M C.S.T) : C.S.ClosedFields (W.field C.S) := by
  intro ω s hs
  let z := (s,nVec ω.1 ω.2)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,Ioo_subset_Icc_self hs⟩
  constructor
  · have hh := Sign.conservation
      (U.density_C2.of_le (by norm_num))
      ((C.S.volume_C4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).mul
        (W.electric_C2.of_le (by norm_num)))
      (U.current_C2.of_le (by norm_num))
      (C.S.smoothJ_C1 _ (W.radiation_C2.of_le (by norm_num)))
      C.S.time.continuous h.signed hs (U.conservation s ω.1 ω.2 (h z hz).gauss)
    rw [jdiv,(C.S.smoothJ_near _ hz).fderiv_eq (𝕜 := ℝ)] at hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    rw [RN.sky,C.S.rawVolume_eq ω (Ioo_subset_Icc_self ht)]
    rfl
  · refine (W.conservation s ω.1 ω.2 (h z hz).faraday).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    rw [RN.sky,C.S.rawVolume_eq ω (Ioo_subset_Icc_self ht)]
    exact W.magnetic _ _

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
