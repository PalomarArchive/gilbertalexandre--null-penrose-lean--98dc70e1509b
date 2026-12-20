module

public import NullPenrose.Uniformization.BondiIntrinsicProjection

/-!
# Normalizing the angular area on a collar

At every physical point twice the determinant of the projected
two-metric is two. Compactness keeps it above one in a collar
where a smooth scalar restores the luminosity area form.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Fields.GaugeExtension

open GeometricPullback
open NullPenrose.Characteristic NullPenrose.ShearedFit

def density (G : Tensor) : Coeff where
  val z := det2 (G.atRadius z.1) z.2
  smooth := ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((G i i).smooth.mul (G j j).smooth).sub ((G i j).smooth.mul (G i j).smooth)

lemma density_eq (G : Tensor) (r : ℝ) (x : Sph) :
    (density G).atPoint r x = ∑ i, ∑ j, ((G i i).atPoint r x * (G j j).atPoint r x -
      (G i j).atPoint r x * (G i j).atPoint r x) := rfl

lemma density_congr {G H : Tensor} {r t : ℝ} {x : Sph}
    (h : ∀ i j, (G i j).atPoint r x = (H i j).atPoint t x) :
    (density G).atPoint r x = (density H).atPoint t x := by
  simp only [density_eq,h]

lemma density_physical {X : Fields} {r : ℝ} {x : Sph} (h : X.InGauge r x) :
    (density (screen X.g)).atPoint r x = 2 :=
  (density_congr (screen_fix h)).trans h.2.2.1

def multiplier (G : Tensor) : Coeff where
  val z := Real.sqrt (2 / Fid ((density G).val z))
  smooth := (contDiff_const.div (smooth_Fid.comp (density G).smooth)
    (fun _ => (Fid_pos _).ne')).sqrt fun _ => (div_pos two_pos (Fid_pos _)).ne'

lemma multiplier_sq {G : Tensor} {r : ℝ} {x : Sph} (h : 1 < (density G).atPoint r x) :
    (multiplier G).atPoint r x ^ 2 * (density G).atPoint r x = 2 := by
  generalize he : (density G).atPoint r x = d at h ⊢
  change Real.sqrt (2 / Fid ((density G).atPoint r x)) ^ 2 * d = 2
  rw [he,Fid_eq (by linarith),Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by linarith)]

lemma multiplier_fix {X : Fields} {r : ℝ} {x : Sph} (h : X.InGauge r x) :
    (multiplier (screen X.g)).atPoint r x = 1 := by
  change Real.sqrt (2 / Fid ((density (screen X.g)).atPoint r x)) = _
  rw [density_physical h,Fid_eq (by norm_num),div_self two_ne_zero,Real.sqrt_one]

theorem collar {X : Fields} {C : Cut} (h : X.LuminosityAbove C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r (x : Sph), C.radius (pt x) - ε < r →
      1 < (density (screen X.g)).atPoint r x := by
  let f : ℝ × Sph → Base3 := fun z => (C.radius (pt z.2) + z.1,pt z.2)
  have hf : Continuous f :=
    ((C.smooth.continuous.comp (continuous_pt.comp continuous_snd)).add continuous_fst).prodMk
      (continuous_pt.comp continuous_snd)
  let d := density (screen X.g)
  have hu : IsOpen {z | 1 < d.val z} := isOpen_lt continuous_const d.smooth.continuous
  have hv : ({0} : Set ℝ) ×ˢ (univ : Set Sph) ⊆ f ⁻¹' {z | 1 < d.val z} := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    change 1 < d.atPoint (C.radius (pt x) + t) x
    rw [ht,add_zero,show d.atPoint _ _ = 2 from density_physical (h _ x le_rfl)]
    norm_num
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hu.preimage hf) hv
  obtain ⟨ε,hε,hb⟩ := _root_.Metric.mem_nhds_iff.mp
    (hU.mem_nhds (h0 (mem_singleton (0:ℝ))))
  refine ⟨ε,hε,fun r x hr => ?_⟩
  by_cases hx : C.radius (pt x) ≤ r
  · rw [density_physical (h _ _ hx)]
    norm_num
  have ht : r - C.radius (pt x) ∈ U := by
    apply hb
    rw [_root_.Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith
  have he := hUV (show (r - C.radius (pt x),x) ∈ U ×ˢ V from ⟨ht,hV (mem_univ x)⟩)
  change 1 < d.atPoint (C.radius (pt x) + (r - C.radius (pt x))) x at he
  rwa [add_sub_cancel] at he

end Luminosity.Fields.GaugeExtension

end NullPenrose.Uniformization.Bondi
end
