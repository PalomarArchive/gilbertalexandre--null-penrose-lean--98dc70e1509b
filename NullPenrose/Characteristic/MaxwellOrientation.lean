module

public import NullPenrose.Characteristic.MaxwellTerminal

/-!
# Orientation of a general sky on the initial sphere

The signed Jacobian can reverse the magnetic charge. Connectedness
gives a single sign for the whole cut, including the polar axes.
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

namespace Affine

namespace Sky

variable {G : Geometry} (S : Sky G)

open NullPenrose.Uniformization.Bondi.AngularMeasure (triple_square)

def signed (ω : ℝ × ℝ) :=
  triple (S.φ (nVec ω.1 ω.2)) (S.pushed ω 0) (S.pushed ω 1)

lemma signed_cont : Continuous S.signed := by
  have h : Continuous (fun ω : ℝ × ℝ => S.angular (nVec ω.1 ω.2)) :=
    S.angular_C5.continuous.comp continuous_nVec
  have hu : Continuous (fun ω => S.pushed ω 0) := h.clm_apply continuous_eθ
  have hv : Continuous (fun ω => S.pushed ω 1) := h.clm_apply continuous_eφ
  exact (S.smooth.continuous.comp continuous_nVec).dotProduct
    (crossBL.isBoundedBilinearMap.continuous.comp (hu.prodMk hv))

lemma initial_volume (ω : ℝ × ℝ) :
    S.normalized.S.volume (0,nVec ω.1 ω.2) =
      S.jac (skyPt ω) * G.density (S.homeo (skyPt ω)) := by
  have hs : (0:ℝ) ∈ Icc 0 (S.normalized.S.T (nVec ω.1 ω.2)) :=
    ⟨le_rfl,(S.normalized.S.hT _ (nVec_dot_self _ _)).le⟩
  rw [← S.initial_density,← S.normalized.S.volume_sq ω hs,
    Real.sqrt_sq (S.normalized.S.volume_pos _).le]

lemma jac_pos (ω : ℝ × ℝ) : 0 < S.jac (skyPt ω) := by
  have h := (S.normalized.S.volume_pos _).trans_eq (S.initial_volume ω)
  exact pos_of_mul_pos_left h (G.density_pos _).le

lemma signed_sq (ω : ℝ × ℝ) : S.signed ω ^ 2 = S.jac (skyPt ω)^2 := by
  rw [signed,triple,triple_product_permutation]
  exact (triple_square (pt_dot_self _) ((dotProduct_comm ..).trans (S.pushed_tan ω 0))
    ((dotProduct_comm ..).trans (S.pushed_tan ω 1))).trans (S.jac_sq (skyPt ω) (axes_frame ω))

lemma orientation :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ ω, S.signed ω = σ * S.jac (skyPt ω) := by
  have h (ω) := sq_eq_sq_iff_eq_or_eq_neg.mp (S.signed_sq ω)
  have hn : (0:ℝ) ∉ range S.signed := by
    rintro ⟨ω,he⟩
    have ha := S.signed_sq ω
    rw [he] at ha
    exact (sq_pos_of_pos (S.jac_pos ω)).ne' (by simpa using ha.symm)
  rcases h 0 with hp|hp
  · refine ⟨1,one_pow _,fun ω => ?_⟩
    rw [one_mul]
    refine (h ω).resolve_right fun hh => hn (intermediate_value_univ ω 0 S.signed_cont ?_)
    exact ⟨hh.trans_le (neg_nonpos.mpr (S.jac_pos ω).le),hp.symm ▸ (S.jac_pos _).le⟩
  · refine ⟨-1,by norm_num,fun ω => ?_⟩
    rw [neg_one_mul]
    refine (h ω).resolve_left fun hh => hn (intermediate_value_univ 0 ω S.signed_cont ?_)
    exact ⟨hp.trans_le (neg_nonpos.mpr (S.jac_pos _).le),hh.symm ▸ (S.jac_pos _).le⟩

lemma signed_area (ω : ℝ × ℝ) (w : V3) :
    w ⬝ᵥ crossProduct (S.pushed ω 0) (S.pushed ω 1) =
      S.signed ω * (w ⬝ᵥ pt (S.homeo (skyPt ω))) := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at (pt_dot_self (S.homeo (skyPt ω)))
  change triple w _ _ =
    triple (pt (S.homeo (skyPt ω))) (S.pushed ω 0) (S.pushed ω 1) * _
  rw [F.triple_eq,F.triple_eq,S.pushed_tan,S.pushed_tan,F.hxx]
  ring

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
