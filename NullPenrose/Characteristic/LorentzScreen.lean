module

public import NullPenrose.Characteristic.LorentzOpen

/-!
# Positive angular screens and standard null tetrads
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

namespace Raw

variable (M : Raw)

def Positive (y : Event) : Prop :=
  ∀ v : V3, v ⬝ᵥ y.2.2 = 0 → v ≠ 0 → 0 < M.g y (horizontal v) (horizontal v)

structure ScreenPair (y : Event) (u v : V3) : Prop where
  hu : u ⬝ᵥ y.2.2 = 0
  hv : v ⬝ᵥ y.2.2 = 0
  huu : M.g y (horizontal u) (horizontal u) = 1
  huv : M.g y (horizontal u) (horizontal v) = 0
  hvv : M.g y (horizontal v) (horizontal v) = 1

variable {M} {y : Event}

lemma Positive.unit (h : M.Positive y) {a : V3} (ha : a ⬝ᵥ y.2.2 = 0) (hn : a ≠ 0) :
    ∃ r : ℝ, M.g y (horizontal (r • a)) (horizontal (r • a)) = 1 := by
  have hp := h a ha hn
  refine ⟨(Real.sqrt (M.g y (horizontal a) (horizontal a)))⁻¹,?_⟩
  simp only [horizontal_smul,map_smul,smul_apply,smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr hp).ne']
  rw [Real.sq_sqrt hp.le]

lemma Positive.pair (h : M.Positive y) (hy : y.2.2 ∈ S2) :
    ∃ u v : V3, M.ScreenPair y u v := by
  obtain ⟨a,b,F⟩ := NullPenrose.Uniformization.CK.frame_at hy
  obtain ⟨r,hr⟩ := h.unit F.hux (by intro he; simpa [he] using F.hu)
  let u := r • a
  have hu : u ⬝ᵥ y.2.2 = 0 := by rw [smul_dotProduct,F.hux,smul_zero]
  let c := M.g y (horizontal u) (horizontal b)
  let w := b - c • u
  have hw : w ⬝ᵥ y.2.2 = 0 := by rw [sub_dotProduct,smul_dotProduct,F.hvx,hu,smul_zero,sub_zero]
  have hn : w ≠ 0 := by
    have hd : w ⬝ᵥ b = 1 := by
      rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,F.huv,F.hv,smul_zero,smul_zero,sub_zero]
    intro he
    simp [he] at hd
  obtain ⟨s,hs⟩ := h.unit hw hn
  have hv : s • w ⬝ᵥ y.2.2 = 0 := by rw [smul_dotProduct,hw,smul_zero]
  refine ⟨u,s • w,hu,hv,hr,?_,hs⟩
  have hl : horizontal w = horizontal b - c • horizontal u := by
    simp [horizontal,w]
  rw [horizontal_smul w s,hl,map_smul,map_sub,map_smul,
    show M.g y (horizontal u) (horizontal u) = 1 from hr]
  change s • (c - c • (1:ℝ)) = _
  simp

lemma ScreenPair.valid {u v : V3} (h : M.ScreenPair y u v) (hs : M.Split y) :
    (Tetrad.standard (horizontal u) (horizontal v)).Valid M y :=
  ⟨hs.hx,ell_tan _,other_tan _,h.hu,h.hv,(hs.hl ell).trans neg_zero,hs.hl other,
    (hs.hl (horizontal _)).trans neg_zero,(hs.hl (horizontal _)).trans neg_zero,
    (hs.hn other).trans neg_zero,(hs.hn (horizontal _)).trans neg_zero,
    (hs.hn (horizontal _)).trans neg_zero,h.huu,h.huv,h.hvv⟩

end Raw

namespace Affine.Geometry

variable (G : Geometry)

theorem standard {z : Base} (hz : z ∈ tube G.T) :
    ∃ u v : V3, (Tetrad.standard (horizontal u) (horizontal v)).Valid G.M (atH z) := by
  have hp : G.M.Positive (atH z) := G.spacelike z hz
  obtain ⟨u,v,h⟩ := hp.pair hz.1
  exact ⟨u,v,h.valid (G.frame.basis z hz)⟩

theorem mem_domain {z : Base} (hz : z ∈ tube G.T) : atH z ∈ G.M.domain := by
  obtain ⟨u,v,h⟩ := G.standard hz
  exact h.mem_domain

end Affine.Geometry

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
