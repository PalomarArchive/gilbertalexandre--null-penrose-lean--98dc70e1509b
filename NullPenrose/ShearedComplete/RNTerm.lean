module

public import NullPenrose.ShearedComplete.RNKernel
public import NullPenrose.Restart.Crossing

/-!
# Smooth dependence of truncated moments on the charged data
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

/-- A homogeneous summand in a normalized angular moment. Its weight is
evaluated at the squared impact, but the amplitude can depend on direction.
The two crossing conditions keep the extension twice differentiable when
the translated graph passes through the new origin. -/
structure Term (θ : Voltage) where
  T : V3 → ℝ
  A : Arg → ℝ → ℝ
  W : ℝ → ℝ → ℝ → ℝ
  n : ℕ
  hT : ContDiff ℝ 2 T
  hA : ContDiff ℝ 2 A.uncurry
  hW : ∀ {a y s}, Sub θ a y → 0 ≤ s →
    ContDiffAt ℝ 2 (fun z : Triple => W z.1 z.2.1 z.2.2) (a,y,s)
  degree : ∀ d p s, A (dilate d p) s = d^n * A p s
  cross : ∀ {a y} (p : Arg), Sub θ a y → T p.1 = 0 →
    W a y 0 = 0 ∧ (A p 0 = 0 ∨ HasDerivAt (W a y) 0 0)
  bounded : ∀ l : ℝ, 0 < l → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a y s}, l ≤ a → Sub θ a y → 0 ≤ s → |W a y s| * (Real.sqrt y)^n ≤ C

namespace Term

variable {θ : Voltage} (P : Term θ) {a s : ℝ} {p q : Arg}

def dens (a : ℝ) (p : Arg) (s : ℝ) := P.W a (impact p) s * P.A p s
def endTime (p : Arg) := P.T p.1
def corr (a : ℝ) (p : Arg) :=
  ∫ s in (0:ℝ)..max 0 (P.endTime p), P.dens a p s

lemma smooth_dens (h : Sub θ a (impact p)) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun z : (ℝ × Arg) × ℝ => P.dens z.1.1 z.1.2 z.2) ((a,p),s) := by
  have hw := (P.hW h hs).comp ((a,p),s)
    (show ContDiffAt ℝ 2 (fun z : (ℝ × Arg) × ℝ => (z.1.1,impact z.1.2,z.2)) ((a,p),s) from
      contDiffAt_fst.fst.prodMk ((smooth_impact.comp
        (contDiff_snd.comp contDiff_fst)).contDiffAt.prodMk contDiffAt_snd))
  exact hw.mul (P.hA.contDiffAt.comp _ (contDiffAt_fst.snd.prodMk contDiffAt_snd))

lemma subnear (h : Sub θ a (impact p)) :
    ∀ᶠ r : ℝ × Arg in 𝓝 (a,p), Sub θ r.1 (impact r.2) := by
  have hv : Continuous (fun r : ℝ × Arg => limit2 θ r.1) := (continuous_fst.pow 2).div_const _
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h.ha),
    (smooth_impact.continuous.comp continuous_snd).continuousAt.eventually_lt hv.continuousAt h.lt]
    with r hr he
  exact ⟨hr,dot_self_nonneg' _,he⟩

lemma flat_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ → ℝ} {x : E} (hf : ContDiffAt ℝ 2 F.uncurry (x,0))
    (hh : ∀ᶠ y in 𝓝 x, F y 0 = 0) (hv : HasDerivAt (F x) 0 0) :
    fderiv ℝ F.uncurry (x,0) = 0 := by
  have hd := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hg : HasFDerivAt (fun y => F y 0) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x (𝕜 := ℝ)).congr_of_eventuallyEq hh
  have hu' := hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0:ℝ))
  have hu := hu'.unique hg
  have ht := (hd.comp (0:ℝ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x 0)).unique hv.hasFDerivAt
  apply ContinuousLinearMap.ext
  rintro ⟨v,t⟩
  have h₁ : fderiv ℝ F.uncurry (x,0) (v,0) = 0 :=
    congrArg (fun L : E →L[ℝ] ℝ => L v) hu
  have h₂ : fderiv ℝ F.uncurry (x,0) (0,t) = 0 := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ => L t) ht
  rw [show (v,t) = (v,(0:ℝ)) + (0,t) by simp, map_add, h₁, h₂, zero_add]
  rfl

lemma edge (h : Sub θ a (impact p)) (he : P.T p.1 = 0) :
    P.dens a p 0 = 0 ∧ HasDerivAt (P.dens a p) 0 0 := by
  obtain ⟨hw,ha⟩ := P.cross p h he
  have hd : ContDiffAt ℝ 2 (P.A p) 0 := by
    have hv := P.hA.contDiffAt.comp (0:ℝ)
      (show ContDiffAt ℝ 2 (fun t : ℝ => (p,t)) 0 by fun_prop)
    exact hv
  have hh : ContDiffAt ℝ 2 (P.W a (impact p)) 0 := by
    have hv := (P.hW h le_rfl).comp (0:ℝ)
      (show ContDiffAt ℝ 2 (fun t : ℝ => (a,impact p,t)) 0 by fun_prop)
    exact hv
  refine ⟨by simp [dens,hw], ?_⟩
  refine (((hh.differentiableAt (by norm_num)).hasDerivAt).mul
    ((hd.differentiableAt (by norm_num)).hasDerivAt)).congr_deriv ?_
  rcases ha with ha|ha
  · simp [hw,ha]
  · simp [hw,ha.deriv]

lemma smooth_corr (h : Sub θ a (impact p)) :
    ContDiffAt ℝ 2 P.corr.uncurry (a,p) := by
  apply Restart.smooth_clipped (T := fun z : ℝ × Arg => P.T z.2.1)
    (f := fun z t => P.dens z.1 z.2 t)
    (P.hT.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  · exact fun _ ht => P.smooth_dens h ht.1
  filter_upwards [subnear h] with r hr he
  have hh := P.edge hr he
  refine ⟨hh.1,flat_at_zero (P.smooth_dens hr le_rfl) ?_ hh.2⟩
  filter_upwards [subnear hr] with z hz
  simp only [dens,(P.cross r.2 hz he).1,zero_mul]

lemma smooth_slice (h : Sub θ a (impact p)) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (P.dens a).uncurry (p,s) := by
  have hf := (P.smooth_dens h hs).comp (p,s)
    (show ContDiffAt ℝ 2 (fun z : Arg × ℝ => ((a,z.1),z.2)) (p,s) by fun_prop)
  exact hf

lemma subnear_fixed (h : Sub θ a (impact p)) :
    ∀ᶠ z in 𝓝 p, Sub θ a (impact z) :=
  (continuousAt_const.prodMk continuousAt_id).eventually (subnear h)

lemma derivative (h : Sub θ a (impact p)) (q : Arg) :
    fderiv ℝ (P.corr a) p q =
      (∫ s in (0:ℝ)..max 0 (P.endTime p), fderiv ℝ (fun z => P.dens a z s) p q) +
      if 0 < P.endTime p then P.dens a p (P.endTime p) * fderiv ℝ P.endTime p q else 0 := by
  apply Restart.derivative_clipped_full (f := P.dens a) (P.hT.comp contDiff_fst).contDiffAt
  · exact fun _ ht => P.smooth_slice h ht.1
  filter_upwards [subnear_fixed h] with r hr he
  have hh := P.edge hr he
  refine ⟨hh.1,flat_at_zero (P.smooth_slice hr le_rfl) ?_ hh.2⟩
  filter_upwards [subnear_fixed hr] with z hz
  simp only [dens,(P.cross r hz he).1,zero_mul]

lemma diff_dens (h : Sub θ a (impact p)) (hs : 0 ≤ s) (ho : p.2 ⬝ᵥ q.2 = 0) :
    fderiv ℝ (fun z => P.dens a z s) p q =
      P.W a (impact p) s * fderiv ℝ (fun z => P.A z s) p q := by
  have hw := (P.hW h hs).comp (impact p)
    (show ContDiffAt ℝ 2 (fun v => (a,v,s)) (impact p) by fun_prop)
  have hx := (hw.differentiableAt (by norm_num)).hasFDerivAt.comp p
    (smooth_impact.differentiable (by norm_num) p).hasFDerivAt
  have hd := hx.mul (diff_fixed P.hA p s).differentiableAt.hasFDerivAt
  have he := congrArg (fun L : Arg →L[ℝ] ℝ => L q) hd.fderiv
  refine he.trans ?_
  simp [impact_angular ho]

end Term

end RN


end

end NullPenrose.ShearedFit
