module

public import NullPenrose.Characteristic.SpacetimeOptimal

/-!
# A local Lorentz frame from a single null tetrad

Perform signed Gram–Schmidt near a point where a null tetrad exists.
Each pivot has the required sign in some neighborhood. Tangency is
imposed at the end by projecting along the radial kernel.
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

namespace Gram

variable {M : Raw} {y : Event} {u v w : Event → Event} {s : ℝ}

def Good (M : Raw) (y : Event) (u : Event → Event) (s : ℝ) : Prop :=
  ContinuousAt u y ∧ ∀ᶠ z in 𝓝 y, M.g z (u z) (u z) = s

def Orth (M : Raw) (y : Event) (u v : Event → Event) : Prop :=
  ∀ᶠ z in 𝓝 y, M.g z (u z) (v z) = 0

def along (a : Event) (u : Event → Event) (y : Event) : Prop := ∃ c : ℝ, u y = c • a

lemma inner_cont (M : Raw) (hu : ContinuousAt u y) (hv : ContinuousAt v y) :
    ContinuousAt (fun z => M.g z (u z) (v z)) y :=
  (M.smooth.continuous.continuousAt.clm_apply hu).clm_apply hv

def scale (M : Raw) (s : ℝ) (u : Event → Event) (z : Event) :=
  (Real.sqrt (s * M.g z (u z) (u z)))⁻¹ • u z

lemma normalized (hu : ContinuousAt u y) (hs : s * s = 1)
    (hp : 0 < s * M.g y (u y) (u y)) : Good M y (scale M s u) s := by
  have hh : ContinuousAt (fun z => s * M.g z (u z) (u z)) y :=
    continuousAt_const.mul (inner_cont M hu hu)
  refine ⟨(hh.sqrt.inv₀ (Real.sqrt_pos.mpr hp).ne').smul hu,?_⟩
  filter_upwards [hh.eventually (lt_mem_nhds hp)] with z hz
  change 0 < s * M.g z (u z) (u z) at hz
  simp only [scale,map_smul,smul_apply,smul_eq_mul]
  have hh' := Real.sq_sqrt hz.le
  field_simp [(Real.sqrt_pos.mpr hz).ne']
  rw [hh']
  linear_combination -M.g z (u z) (u z) * hs

lemma Orth.symm (h : Orth M y u v) : Orth M y v u :=
  h.mono fun _ he => (M.symm ..).trans he

lemma Orth.scale (h : Orth M y u v) (t : ℝ) : Orth M y u (Gram.scale M t v) := by
  filter_upwards [h] with z he
  simp only [Gram.scale,map_smul,he,smul_zero]

def reject (M : Raw) (s : ℝ) (u v : Event → Event) (z : Event) :=
  v z - (s * M.g z (u z) (v z)) • u z

lemma Good.reject_cont (h : Good M y u s) (hv : ContinuousAt v y) :
    ContinuousAt (reject M s u v) y :=
  hv.sub ((continuousAt_const.mul (inner_cont M h.1 hv)).smul h.1)

lemma Good.reject_orth (h : Good M y u s) (hs : s * s = 1) (v : Event → Event) :
    Orth M y u (reject M s u v) := by
  filter_upwards [h.2] with z he
  rw [reject,map_sub,map_smul,smul_eq_mul,he]
  linear_combination -M.g z (u z) (v z) * hs

lemma Orth.reject (h : Orth M y w u) (h' : Orth M y w v) (t : ℝ) :
    Orth M y w (Gram.reject M t u v) := by
  filter_upwards [h,h'] with z he he'
  simp only [Gram.reject,map_sub,map_smul,he,he',smul_zero,sub_zero]

lemma along.reject {a : Event} (h : along a u y) (s : ℝ) (hv : M.g y a (v y) = 0) :
    Gram.reject M s u v y = v y := by
  obtain ⟨c,he⟩ := h
  rw [Gram.reject,he,map_smul,smul_apply,hv,smul_zero,mul_zero,zero_smul,sub_zero]

lemma along_scale (M : Raw) (t : ℝ) (u : Event → Event) {a : Event} (h : u y = a) :
    along a (scale M t u) y := ⟨_,congrArg (fun w => _ • w) h⟩

end Gram

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
