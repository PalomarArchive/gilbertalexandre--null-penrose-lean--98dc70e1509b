module

public import NullPenrose.Characteristic.QuasilinearDomains

/-!
# Flatness on the legs of the future quadrant

Periodicity moves the negative spatial side to the wrapped exterior.
Left time limits then identify each jet on the closed null boundary.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : Point → F} {p : Point} {a b L : ℝ}

theorem zero_jets_of_past (hs : ContDiffAt ℝ ∞ u p)
    (h : ∀ᶠ s in 𝓝[<] p.1, u =ᶠ[𝓝 (s,p.2)] fun _ => 0) :
    ∀ k, iteratedFDeriv ℝ k u p = 0 := by
  intro k
  have ht : Tendsto (fun s => (s,p.2)) (𝓝[<] p.1) (𝓝 p) :=
    (continuousAt_id.prodMk_nhds continuousAt_const).mono_left nhdsWithin_le_nhds
  have hi := (hs.continuousAt_iteratedFDeriv (show (k : WithTop ℕ∞) ≤ ∞ by simp)).tendsto.comp ht
  apply tendsto_nhds_unique hi
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with s hs'
  rw [Function.comp_apply, (hs'.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero]
  rfl

def wrap (p : Point) := translate p (Pi.single 0 1)

theorem wrap_cont : Continuous wrap := by unfold wrap translate; fun_prop

theorem exterior_open (L : ℝ) : IsOpen {p : Point | exterior L p} :=
  (isOpen_lt continuous_fst (by fun_prop)).inter
    (isOpen_lt continuous_fst (by fun_prop))

theorem exterior_wrap (hL : 0 < L)
    (hz : p.2 0 ∈ Icc (-(1/2) : ℝ) (1/2)) (ht : p.1 < L * |p.2 0|) :
    exterior L p ∨ exterior L (wrap p) := by
  rcases le_total 0 (p.2 0) with hp | hp
  · rw [abs_of_nonneg hp] at ht
    exact Or.inl ⟨ht,ht.trans_le (mul_le_mul_of_nonneg_left (by linarith [hz.2]) hL.le)⟩
  · rw [abs_of_nonpos hp] at ht
    right
    simp only [exterior,wrap,translate,Pi.single_eq_same,Int.cast_one]
    exact ⟨ht.trans_le (mul_le_mul_of_nonneg_left (by linarith [hz.1]) hL.le),
      by linarith⟩

omit [NormedSpace ℝ F] in
theorem eventually_exterior (hper : ∀ q z, u (translate q z) = u q)
    (h : ∀ q : Point, q.1 ∈ Icc 0 b → exterior L q → u q = 0)
    (ht : p.1 ∈ Ioo 0 b) (he : exterior L p ∨ exterior L (wrap p)) :
    u =ᶠ[𝓝 p] fun _ => 0 := by
  have h₁ : ∀ᶠ q : Point in 𝓝 p, q.1 ∈ Ioo 0 b :=
    continuous_fst.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  rcases he with he | he
  · filter_upwards [h₁,(exterior_open L).eventually_mem he] with q hq hp
    exact h q (Ioo_subset_Icc_self hq) hp
  · have h₂ : ∀ᶠ q in 𝓝 p, exterior L (wrap q) :=
      wrap_cont.continuousAt ((exterior_open L).mem_nhds he)
    filter_upwards [h₁,h₂] with q hq hp
    exact (hper q (Pi.single 0 1)).symm.trans (h _ (Ioo_subset_Icc_self hq) hp)

/-- The full jets of the perturbation vanish on both legs. Approaching
in the time direction also covers the corner shared by the two legs. -/
theorem exterior_flat (hL : 0 < L) (ha : a < 0)
    (hper : ∀ q z, u (translate q z) = u q)
    (hinit : ∀ q : Point, q.1 ∈ Ioo a 0 → u q = 0)
    (hout : ∀ q : Point, q.1 ∈ Icc 0 b → exterior L q → u q = 0)
    (hs : ContDiffAt ℝ ∞ u p)
    (ht : p.1 ∈ Icc 0 b) (hz : p.2 0 ∈ Icc (-(1/2) : ℝ) (1/2))
    (he : p.1 ≤ L * |p.2 0|) :
    ∀ k, iteratedFDeriv ℝ k u p = 0 := by
  apply zero_jets_of_past hs
  rcases ht.1.eq_or_lt with hzero | hp
  · filter_upwards [Ioo_mem_nhdsLT (ha.trans_eq hzero)] with s h₁
    have h₂ : ∀ᶠ q : Point in 𝓝 (s,p.2), q.1 ∈ Ioo a 0 :=
      continuous_fst.continuousAt (Ioo_mem_nhds h₁.1 (h₁.2.trans_eq hzero.symm))
    exact h₂.mono hinit
  · filter_upwards [Ioo_mem_nhdsLT hp] with s h₁
    exact eventually_exterior hper hout ⟨h₁.1,h₁.2.trans_le ht.2⟩
      (exterior_wrap (p := (s,p.2)) hL hz (h₁.2.trans_le he))

end Propagation

end NullPenrose.Characteristic.Quasilinear
