module

public import NullPenrose.Restart.CornerActualLegBlock
public import NullPenrose.Restart.GaugeSmooth

/-!
# The reversed graph and its normalized transverse normal in the original coordinates
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

/-- `b` is the old generator parameter on the upper cut.
`κ` is the positive ratio of the two affine normalizations. -/
def height (b κ : Plane → ℝ) (z : Parameters) : ℝ := b z.2 - z.1 * κ z.2

def point (b κ : Plane → ℝ) (z : Parameters) : Spacetime := toChart (0,height b κ z,z.2)

def slope (b κ : Plane → ℝ) (z : Parameters) : Plane →L[ℝ] ℝ :=
  (fderiv ℝ (height b κ) z).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

def leg (g : Spacetime → Mat) (b κ : Plane → ℝ) : LegJet Spacetime where
  point := point b κ
  normal z := normal (g (point b κ z)) (slope b κ z) (κ z.2)

variable {g : Spacetime → Mat} {b κ : Plane → ℝ} {z : Parameters} {x : Plane}
    (hb : ContDiffAt ℝ ∞ b z.2) (hk : ContDiffAt ℝ ∞ κ z.2)

include hb hk

theorem height_smooth : ContDiffAt ℝ ∞ (height b κ) z :=
  (hb.comp z contDiffAt_snd).sub (contDiffAt_fst.mul (hk.comp z contDiffAt_snd))

theorem point_smooth : ContDiffAt ℝ ∞ (point b κ) z :=
  toChart.contDiff.contDiffAt.comp z
    (contDiffAt_const.prodMk ((height_smooth hb hk).prodMk contDiffAt_snd))

theorem slope_smooth : ContDiffAt ℝ ∞ (slope b κ) z :=
  ((height_smooth hb hk).fderiv_right (by simp)).clm_comp contDiffAt_const

theorem slope_eq (w : Plane) :
    slope b κ z w = fderiv ℝ b z.2 w - z.1 * fderiv ℝ κ z.2 w := by
  have h := (hb.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have k := (hk.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hd := h.sub ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).mul k)
  change fderiv ℝ (b ∘ Prod.snd - Prod.fst * (κ ∘ Prod.snd)) z (0,w) = _
  rw [hd.fderiv]
  simp

theorem derivative (s : ℝ) (w : Plane) :
    fderiv ℝ (point b κ) z (s,w) = toChart (0,fderiv ℝ (height b κ) z (s,w),w) := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) z).prodMk
    (((height_smooth hb hk).differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
  have hp := toChart.hasFDerivAt.comp z hd
  rw [show fderiv ℝ (point b κ) z = _ from hp.fderiv]
  rfl

omit hb hk in
theorem tangent_of_diff (hd : DifferentiableAt ℝ (point b κ) z) :
    (leg g b κ).tangent z = (-κ z.2) • e 0 := by
  have ht : HasDerivAt (fun t => point b κ (t,z.2))
      (fderiv ℝ (point b κ) z (1,0)) z.1 :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,z.2)) z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
  have h₁ : HasDerivAt (fun t => point b κ (t,z.2)) (toChart (0,-κ z.2,0)) z.1 := by
    have h₂ : HasDerivAt (fun t : ℝ => b z.2 - t * κ z.2) (-κ z.2) z.1 := by
      simpa using (((hasDerivAt_id' z.1).mul_const (κ z.2)).const_sub (b z.2))
    exact toChart.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_const _ (0:ℝ)).prodMk (h₂.prodMk (hasDerivAt_const _ z.2)))
  change fderiv ℝ (point b κ) z (1,0) = _
  rw [ht.unique h₁]
  funext i
  fin_cases i <;> simp [toChart,e]

theorem tangent : (leg g b κ).tangent z = (-κ z.2) • e 0 :=
  tangent_of_diff ((point_smooth hb hk).differentiableAt (by simp))

theorem angular (w : Plane) :
    (leg g b κ).angular z w = graphTangent (slope b κ z) w := by
  change fderiv ℝ (point b κ) z (0,w) = _
  rw [derivative hb hk]
  change toChart (0,slope b κ z w,w) = _
  funext i
  fin_cases i <;> simp [toChart,e,graphTangent,embed]

theorem smooth (hc : 0 < κ z.2) (hg : Gauge.SmoothAt g (point b κ z))
    (hG : IsUnit (g (point b κ z))) : (leg g b κ).Smooth z := by
  have hp := point_smooth hb hk
  have hs := slope_smooth hb hk
  have hq : ContDiffAt ℝ ∞ (fun u => sharp (g (point b κ u)) (slope b κ u)) z := by
    have hα : ContDiffAt ℝ ∞ (fun u => (![0,0,slope b κ u ![1,0],slope b κ u ![0,1]]
        : Spacetime)) z := by
      refine contDiffAt_pi.mpr fun i => ?_
      fin_cases i <;> first | exact contDiffAt_const | exact hs.clm_apply contDiffAt_const
    refine contDiffAt_pi.mpr fun i => ?_
    simp only [sharp,mulVec,dotProduct]
    refine ContDiffAt.sum fun j _ => ?_
    exact ((Gauge.inv_smooth hg hG i j).comp z hp).mul (contDiffAt_pi.mp hα j)
  have hl : ContDiffAt ℝ ∞ (fun u => pair (g (point b κ u))
      (sharp (g (point b κ u)) (slope b κ u)) (sharp (g (point b κ u)) (slope b κ u))) z := by
    simp only [RadialChart.pair,mulVec,dotProduct]
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hq i).mul
        (ContDiffAt.sum fun j _ => ((hg i j).comp z hp).mul (contDiffAt_pi.mp hq j))
  exact ⟨hp,((hk.comp z contDiffAt_snd).inv hc.ne').neg.smul
    ((contDiffAt_const.add hq).add ((hl.div_const 2).smul contDiffAt_const))⟩

theorem adapted (hc : 0 < κ z.2) (hG : NullBlock 1 0 (g (point b κ z))) :
    (leg g b κ).Adapted g z := by
  have ha (w : Plane) : screenMap (leg g b κ).point z w = graphTangent (slope b κ z) w :=
    angular (g := g) hb hk w
  refine ⟨hG.symm,hG.unit,?_,fun w => ?_,?_,?_⟩
  · rw [tangent hb hk]
    exact tangent_null hG _
  · rw [tangent hb hk,angular hb hk]
    exact tangent_angular hG _ _ _
  · rw [tangent hb hk]
    exact isOpposite hG _ hc ha
  · intro u v he
    exact immersion _ ((ha u).symm.trans (he.trans (ha v)))

omit hb hk in
theorem normal_negative (hc : 0 < κ z.2) (hG : NullBlock 1 0 (g (point b κ z))) :
    (leg g b κ).normal z 1 < 0 := by
  change normal _ _ _ 1 < 0
  rw [normalized_component hG]
  exact neg_neg_of_pos (inv_pos.mpr hc)

theorem potential_zero {a : Spacetime → Spacetime} (ha : a (point b κ z) 0 = 0) :
    a ((leg g b κ).point z) ⬝ᵥ (leg g b κ).tangent z = 0 := by
  rw [tangent hb hk]
  change a (point b κ z) ⬝ᵥ _ = 0
  simp [dotProduct_smul,e,ha]


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
