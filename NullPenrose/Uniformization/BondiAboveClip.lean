module

public import NullPenrose.Uniformization.BondiAboveMetric

/-!
# A smooth radial retraction into the regular collar

The compact initial graph has a uniform collar thickness. Smooth
separation of two closed sets gives a clipping function that is the
identity near the entire physical sheet, including for all ambient
angular coordinates at sufficiently large radius.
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

namespace Luminosity.Sachs.Metric

open GeometricPullback

def RegularAt (M : Metric) (y : Event) : Prop :=
  ∀ᶠ z in 𝓝 y, z.2.2 ⬝ᵥ z.2.2 = 1 → M.Valid z

theorem RegularAbove.thickness {M : Metric} {C : Cut} (h : M.RegularAbove C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r (x : Sph), C.radius (pt x) - ε < r → M.RegularAt (point r x) := by
  let f : ℝ × Sph → Event := fun z => point (C.radius (pt z.2) + z.1) z.2
  have hf : Continuous f :=
    ((C.smooth.continuous.comp (continuous_pt.comp continuous_snd)).add continuous_fst).prodMk
      (continuous_const.prodMk (continuous_pt.comp continuous_snd))
  have hu : IsOpen {z | M.RegularAt z} := isOpen_setOfPred_eventually_nhds
  have hv : ({0} : Set ℝ) ×ˢ (univ : Set Sph) ⊆ f ⁻¹' {z | M.RegularAt z} := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    change M.RegularAt (point (C.radius (pt x) + t) x)
    rw [ht,add_zero]
    exact h.collar _ x le_rfl
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hu.preimage hf) hv
  obtain ⟨ε,hε,hb⟩ := _root_.Metric.mem_nhds_iff.mp
    (hU.mem_nhds (h0 (mem_singleton (0:ℝ))))
  refine ⟨ε,hε,fun r x hr => ?_⟩
  by_cases hx : C.radius (pt x) ≤ r
  · exact h.collar r x hx
  have ht : r - C.radius (pt x) ∈ U := by
    apply hb
    rw [_root_.Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith
  have he := hUV (show (r - C.radius (pt x),x) ∈ U ×ˢ V from ⟨ht,hV (mem_univ x)⟩)
  change M.RegularAt (point (C.radius (pt x) + (r - C.radius (pt x))) x) at he
  rwa [add_sub_cancel] at he

structure Clip (C : Cut) (ε : ℝ) where
  f : ℝ × V3 → ℝ
  smooth : ContDiff ℝ ∞ f
  lands : ∀ r (x : Sph), C.radius (pt x) - ε < f (r,pt x)
  fix : ∀ r (x : Sph), C.radius (pt x) ≤ r → f =ᶠ[𝓝 (r,pt x)] Prod.fst
  far : ∃ b : ℝ, ∀ r ≥ b, ∀ y : V3, f (r,y) = r

theorem Clip.exists (C : Cut) {ε : ℝ} (hε : 0 < ε) : Nonempty (Clip C ε) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set Sph).Nonempty from ⟨north,mem_univ _⟩)
    (C.smooth.continuous.comp continuous_pt).continuousOn
  let b := C.radius (pt x)
  have hb (y : Sph) : C.radius (pt y) ≤ b := hx (mem_univ y)
  let L : ℝ × V3 → ℝ := fun z => min (C.radius z.2) b
  have hl (y : Sph) (t : ℝ) : L (t,pt y) = C.radius (pt y) := min_eq_left (hb y)
  have hc : Continuous L := (C.smooth.continuous.comp continuous_snd).min continuous_const
  have hU : IsClosed {z : ℝ × V3 | z.1 ≤ L z - ε} :=
    isClosed_le continuous_fst (hc.sub continuous_const)
  have hV : IsClosed {z : ℝ × V3 | L z - ε/2 ≤ z.1} :=
    isClosed_le (hc.sub continuous_const) continuous_fst
  have hd : Disjoint {z : ℝ × V3 | z.1 ≤ L z - ε} {z | L z - ε/2 ≤ z.1} := by
    rw [Set.disjoint_left]
    intro z h₁ h₂
    simp only [mem_ofPred_eq] at h₁ h₂
    linarith
  obtain ⟨χ,hs,hr,h₀,h₁⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤) hU hV hd
  let f : ℝ × V3 → ℝ := fun z => χ z * z.1 + (1 - χ z) * b
  have hf (z : ℝ × V3) (hz : L z - ε/2 ≤ z.1) : f z = z.1 := by
    simp [f,(h₁ z).mp hz]
  refine ⟨⟨f,(hs.mul contDiff_fst).add ((contDiff_const.sub hs).mul contDiff_const),
    ?_,?_,b,?_⟩⟩
  · intro r y
    have hh := hb y
    by_cases ht : r ≤ C.radius (pt y) - ε
    · have hz := (h₀ (r,pt y)).mp (by rw [mem_ofPred_eq,hl]; exact ht)
      simp only [f,hz,zero_mul,sub_zero,one_mul,zero_add]
      linarith
    have he : χ (r,pt y) ∈ Icc (0:ℝ) 1 := hr (mem_range_self _)
    dsimp only [f]
    rcases le_total r b with h | h
    · linarith only [not_le.mp ht,mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr h)]
    linarith only [hh,hε,mul_nonneg he.1 (sub_nonneg.mpr h)]
  · intro r y hy
    have hL : L (r,pt y) - ε/2 < (r,pt y).1 := by
      rw [hl]
      dsimp only
      linarith
    filter_upwards [(hc.sub continuous_const).continuousAt.eventually_lt
      continuousAt_fst hL] with z hz
    exact hf z hz.le
  intro r hr' y
  apply hf
  exact (sub_le_self _ (by positivity)).trans ((min_le_right _ _).trans hr')

end Luminosity.Sachs.Metric

end NullPenrose.Uniformization.Bondi
end
