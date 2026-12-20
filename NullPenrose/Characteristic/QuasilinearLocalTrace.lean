module

public import NullPenrose.Characteristic.QuasilinearLocalWeight

/-!
# Null boundary traces on a finite angular chart

Differentiating the leg values suffices. At the outer angular faces
the multiplier vanishes before any trace calculation is needed.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Propagation Goursat Goursat.Chart

namespace Rect

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : Point → F} {B : Point → Space} {C : Point → Coeff}
  {p : Point} {ε V r b t : ℝ} {x : Plane}

variable {k : ℝ}

theorem tangential (h : LocalProblem B C w ε V x r)
    (hp : p ∈ region ε V x r) (ha : ang p ∈ ball x r) (hz : U p = 0 ∨ Vcoord p = 0)
    (i : Axis) (hi : i ≠ 0) : (firstJet w p).2.2 i = 0 := by
  let γ := fun s : ℝ => p + s • step i
  have he : γ 0 = p := by simp [γ]
  have hd : HasDerivAt γ (step i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (step i)).const_add p
  have hc : ContinuousAt (ang ∘ γ) 0 := ang.continuous.continuousAt.comp hd.continuousAt
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), ang (γ s) ∈ ball x r :=
    hc (isOpen_ball.mem_nhds (by simpa only [Function.comp_apply,he] using ha))
  have hw : w ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hn] with s hs
    have hu : U (γ s) = U p := by simp [U,γ,step,Ne.symm hi]
    have hv : Vcoord (γ s) = Vcoord p := by simp [Vcoord,γ,step,Ne.symm hi]
    apply zero h
    · rw [mem_region,hu,hv]
      exact ⟨(mem_region.mp hp).1,(mem_region.mp hp).2.1,ball_subset_closedBall hs⟩
    rwa [hu,hv]
  have hd' : DifferentiableAt ℝ w (γ 0) := by
    rw [he]
    exact (smooth h hp).differentiableAt (by simp)
  have h₀ := hd'.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [he] at h₀
  exact (h₀.congr_of_eventuallyEq hw.symm).unique (hasDerivAt_const _ _)

def length (ε V k : ℝ) := if k = -1 then V else ε

theorem leg_time (hp : p ∈ region ε V x r) (hk : k = -1 ∨ k = 1)
    (he : p.1 + k * p.2 0 = 0) : p.1 ∈ Icc 0 (length ε V k) := by
  obtain ⟨hu,hv,_⟩ := mem_region.mp hp
  unfold U at hu
  unfold Vcoord at hv
  rcases hk with rfl | rfl
  · rw [length,ite_eq_left rfl]
    constructor <;> linarith [hv.1,hv.2]
  rw [length,ite_eq_right (by norm_num : (1:ℝ) ≠ -1)]
  constructor <;> linarith [hu.1,hu.2]

theorem longitudinal (h : LocalProblem B C w ε V x r) (hV : 0 < V)
    (hp : p ∈ region ε V x r) (hk : k = -1 ∨ k = 1)
    (he : p.1 + k * p.2 0 = 0) :
    (firstJet w p).2.2 0 = k • (firstJet w p).2.1 := by
  have hl : 0 < length ε V k := by unfold length; split; exact hV; exact h.width
  have hw := (smooth h hp).differentiableAt (by simp)
  have ha := (mem_region.mp hp).2.2
  have hx := along_segment hw hl (leg_time hp hk he) (Wave.time - k • step 0) (by
    intro s hs
    let q := p + (s - p.1) • (Wave.time - k • step 0)
    have hang : ang q = ang p := by ext i; simp [q,Wave.time,step]
    have ht : q.1 = s := by simp [q,Wave.time,step]
    have hz : q.2 0 = -k * s := by
      simp [q,Wave.time,step]
      rcases hk with rfl | rfl <;> linarith
    have hlen : U q ∈ Icc 0 ε ∧ Vcoord q ∈ Icc 0 V ∧ (U q = 0 ∨ Vcoord q = 0) := by
      unfold U Vcoord
      rw [hz,ht]
      rcases hk with rfl | rfl
      · rw [length,ite_eq_left rfl] at hs
        refine ⟨⟨by linarith,by linarith [h.width]⟩,⟨by linarith [hs.1],by linarith [hs.2]⟩,
          Or.inl (by linarith)⟩
      · rw [length,ite_eq_right (by norm_num : (1:ℝ) ≠ -1)] at hs
        exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,⟨by linarith,by linarith⟩,
          Or.inr (by linarith)⟩
    exact zero h (mem_region.mpr ⟨hlen.1,hlen.2.1,hang.symm ▸ ha⟩) hlen.2.2)
  rw [map_sub,map_smul] at hx
  have h₁ := congrArg (fun x : F => k • x) (sub_eq_zero.mp hx)
  simp only [smul_smul,show k*k=1 by rcases hk with rfl | rfl <;> norm_num,one_smul] at h₁
  exact h₁.symm

variable [FiniteDimensional ℝ F]

def density (C : Point → Coeff) (w : Point → F) :=
  Propagation.quadratic (energyAt F C) (firstJet w)

def currents (B : Point → Space) (C : Point → Coeff) (w : Point → F) :=
  spatialFlux (energyAt F C) (matrixAt F B C) (firstJet w)

theorem local_trace (h : LocalProblem B C w ε V x r) (hV : 0 < V)
    (hp : p ∈ region ε V x r) (ha : ang p ∈ ball x r)
    (hk : k = -1 ∨ k = 1) (he : p.1 + k * p.2 0 = 0) :
    density C w p - k * currents B C w 0 p = 0 := by
  have hn : NullCovector (B p) (C p) k ∧ (U p = 0 ∨ Vcoord p = 0) := by
    rcases hk with rfl | rfl
    · have hu : U p = 0 := by unfold U; linarith
      exact ⟨(null_u h hp hu).1,Or.inl hu⟩
    · have hv : Vcoord p = 0 := by unfold Vcoord; linarith
      exact ⟨null_v h hp hv,Or.inr hv⟩
  simp only [density,currents,spatialFlux,Propagation.quadratic,
    Propagation.flux,energyAt,matrixAt,ContinuousLinearMap.comp_apply]
  exact characteristic_flux hn.1 (firstJet w p) (zero h hp hn.2)
    (longitudinal h hV hp hk he) (tangential h hp ha hn.2)

/-- The tapered current is tangent to both null faces. Even at the outer
angular boundary this requires only the prescribed Dirichlet traces. -/
theorem weighted_trace {K ρ : ℝ} (h : LocalProblem B C w ε V x r)
    (hc : Control B C ε V x r K) (hs : SmallAmplitude K ε ρ) (hV : 0 < V)
    (hp : p ∈ sector V x r) (hk : k = -1 ∨ k = 1) (he : p.1 + k * p.2 0 = 0) :
    (taper x r ρ K * density C w) p -
      k * multiply (taper x r ρ K) (currents B C w) 0 p = 0 := by
  rw [Pi.mul_apply,multiply,Pi.mul_apply]
  rcases (taper_nonneg x r ρ K p).eq_or_lt with hz | ht
  · rw [← hz]; ring
  have hm := sector_region hp (shape_narrow hc hs hp (taper_pos.mp ht).le).le
  have ha := taper_interior h.radius hp ht
  linear_combination taper x r ρ K p * local_trace h hV hm ha hk he

end Rect

end Wave

end NullPenrose.Characteristic.Quasilinear
