module

public import NullPenrose.Restart.CornerFace
public import NullPenrose.Characteristic.QuasilinearCrossInitial

/-!
# Agreement of the mixed corner jets for two separate characteristic targets
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Mixed

open Crossing (correct correct_known correct_short correct_smooth affineV affineV_smooth
  resetV readV resetV_apply)

def center : Plane →L[ℝ] Slice :=
  Face.u.includeLeg.comp (ContinuousLinearMap.inr ℝ ℝ Plane)

theorem center_apply (x : Plane) : center x = (0,0,x) := rfl

theorem center_axis (i : Fin 2) : center (planeAxis i) = axis i.succ.succ :=
  Face.u.include_angular i

variable {f g : Slice → F} {x : Plane} {p : Slice}

theorem direction_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    D v f =ᶠ[𝓝 x] D v g := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  rw [D,D,hz.fderiv_eq]

theorem first_angular (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f ∘ center =ᶠ[𝓝 x] g ∘ center) (i : Fin 2) :
    first f (center x) i.succ.succ = first g (center x) i.succ.succ := by
  have he := (direction_congr h (planeAxis i)).eq_of_nhds
  rw [first_comp _ (hf.differentiable (by simp) _),
    first_comp _ (hg.differentiable (by simp) _),center_axis] at he
  exact he

theorem second_angular (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f ∘ center =ᶠ[𝓝 x] g ∘ center) (i j : Fin 2) :
    second f (center x) i.succ.succ j.succ.succ =
      second g (center x) i.succ.succ j.succ.succ := by
  have he := (direction_congr (direction_congr h (planeAxis j)) (planeAxis i)).eq_of_nhds
  rw [second_comp _ hf.contDiffAt,second_comp _ hg.contDiffAt,center_axis,center_axis] at he
  exact he

theorem first_equal (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f ∘ center =ᶠ[𝓝 x] g ∘ center)
    (h₀ : first f (center x) 0 = first g (center x) 0)
    (h₁ : first f (center x) 1 = first g (center x) 1) :
    first f (center x) = first g (center x) := by
  funext i
  by_cases he : i = 1
  · exact he ▸ h₁
  by_cases he' : i = 0
  · exact he' ▸ h₀
  obtain ⟨j,rfl⟩ := Face.u.angular_index he he'
  exact first_angular hf hg h j

theorem mixed (P : Formula F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f ∘ center =ᶠ[𝓝 x] g ∘ center)
    (hd : first f (center x) = first g (center x))
    (hc : Canonical (P.metric (center x,g (center x))))
    (hu : P.op f (center x) = 0) (hv : P.op g (center x) = 0) :
    second f (center x) 1 0 = second g (center x) 1 0 := by
  have he : f (center x) = g (center x) := h.eq_of_nhds
  rw [Formula.op,he,hd,Face.principal hf hc] at hu
  rw [Formula.op,Face.principal hg hc] at hv
  simp only [second_angular hf hg h] at hu
  have hh := add_right_cancel ((sub_eq_zero.mp hu).trans (sub_eq_zero.mp hv).symm)
  exact smul_right_injective F (by norm_num : (-2:ℝ) ≠ 0) hh

theorem D_affine (hf : ContDiff ℝ ∞ f) (p : Slice) :
    D (axis 1) (affineV f) p =
      D (axis 1) f (resetV p) + p.2.1 • second f (resetV p) 1 0 := by
  let H := D (axis 0) f ∘ resetV
  have hH : ContDiff ℝ ∞ H := (D_smooth hf _).comp (resetV (E := Plane)).contDiff
  have hV : ContDiff ℝ ∞ (fun q : Slice => readV q • H q) :=
    (readV (E := Plane)).contDiff.smul hH
  change first (f ∘ resetV + fun q => readV q • H q) p 1 = _
  rw [Face.first_add (hf.comp (resetV (E := Plane)).contDiff) hV,first,first,
    first_comp _ (hf.differentiable (by simp) _)]
  have hv : resetV (axis 1) = axis 1 := by rw [resetV_apply];rfl
  rw [hv,D,D,
    fderiv_fun_smul (readV (E := Plane)).differentiableAt (hH.differentiable (by simp) _),
    (readV (E := Plane)).fderiv,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  have h₀ : readV (axis 1) = 0 := rfl
  rw [h₀,zero_smul,add_zero]
  have he : fderiv ℝ H p (axis 1) = second f (resetV p) 1 0 := by
    change D (axis 1) (D (axis 0) f ∘ resetV) p = _
    rw [first_comp _ ((D_smooth hf _).differentiable (by simp) _),hv]
    rfl
  rw [he]
  rfl

theorem D_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : Slice) :
    D v (f-g) = D v f - D v g := by
  funext p
  rw [D,fderiv_sub (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  rfl

theorem normal (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : ℝ)
    (h : first f (center x) 1 = first g (center x) 1)
    (he : second f (center x) 1 0 = second g (center x) 1 0) :
    first (correct f g) (0,v,x) 1 = first f (0,v,x) 1 := by
  have hd : ContDiff ℝ ∞ (g-f) := hg.sub hf
  rw [correct,Face.first_add hf (affineV_smooth hd),add_eq_left,first,D_affine hd,
    resetV_apply]
  change D (axis 1) (g-f) (center x) + v • D (axis 1) (D (axis 0) (g-f)) (center x) = 0
  rw [D_sub hg hf,D_sub hg hf,D_sub (D_smooth hg _) (D_smooth hf _)]
  change (first g (center x) 1 - first f (center x) 1) +
    v • (second g (center x) 1 0 - second f (center x) 1 0) = 0
  rw [h,he,sub_self,sub_self,smul_zero,add_zero]

structure Compatible (P : Formula F) (f g : Slice → F) (x : Plane) : Prop where
  value : f (center x) = g (center x)
  along : first f (center x) 0 = first g (center x) 0
  transverse : first f (center x) 1 = first g (center x) 1
  canonical : Canonical (P.metric (center x,g (center x)))
  horizontal : P.op f (center x) = 0
  vertical : P.op g (center x) = 0

theorem preserved {P : Formula F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ᶠ y in 𝓝 x, Compatible P f g y) (v : ℝ) :
    correct f g (0,v,x) = f (0,v,x) ∧
    first (correct f g) (0,v,x) 1 = first f (0,v,x) 1 := by
  have hc := h.self_of_nhds
  constructor
  · apply correct_known hf hg
    · rw [resetV_apply];exact hc.value
    rw [resetV_apply];exact hc.along
  have he : f ∘ center =ᶠ[𝓝 x] g ∘ center := h.mono fun _ hy => hy.value
  have hd := first_equal hf hg he hc.along hc.transverse
  exact normal hf hg v hc.transverse
    (mixed P hf hg he hd hc.canonical hc.horizontal hc.vertical)

theorem restriction {P : Formula F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ᶠ y in 𝓝 x, Compatible P f g y) (v : ℝ) :
    correct f g ∘ Face.u.includeLeg =ᶠ[𝓝 (v,x)] f ∘ Face.u.includeLeg ∧
    (fun z => first (correct f g) (Face.u.includeLeg z) 1)
      =ᶠ[𝓝 (v,x)] (fun z => first f (Face.u.includeLeg z) 1) := by
  have hm : ∀ᶠ q : ℝ × Plane in 𝓝 (v,x), ∀ᶠ y in 𝓝 q.2, Compatible P f g y :=
    (continuous_snd.tendsto (v,x)).eventually h.eventually_nhds
  exact ⟨hm.mono (fun q hq => (preserved hf hg hq q.1).1),
    hm.mono (fun q hq => (preserved hf hg hq q.1).2)⟩

variable {s : Face} {z : Leg.Parameters}

theorem first_restrict (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f ∘ s.includeLeg =ᶠ[𝓝 z] g ∘ s.includeLeg)
    (hn : first f (s.includeLeg z) s.n = first g (s.includeLeg z) s.n) :
    first f (s.includeLeg z) = first g (s.includeLeg z) := by
  funext i
  have hx (w : Leg.Parameters) : D (s.includeLeg w) f (s.includeLeg z) =
      D (s.includeLeg w) g (s.includeLeg z) := by
    have he := (direction_congr h w).eq_of_nhds
    rw [first_comp _ (hf.differentiable (by simp) _),
      first_comp _ (hg.differentiable (by simp) _)] at he
    exact he
  by_cases hi : i = s.n
  · exact hi ▸ hn
  by_cases he : i = s.t
  · rw [he,first,first,← s.include_tangent]
    exact hx _
  obtain ⟨j,rfl⟩ := s.angular_index hi he
  rw [first,first,← s.include_angular]
  exact hx _

theorem second_restrict (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f ∘ s.includeLeg =ᶠ[𝓝 z] g ∘ s.includeLeg)
    (i j : Fin 2) :
    second f (s.includeLeg z) i.succ.succ j.succ.succ =
      second g (s.includeLeg z) i.succ.succ j.succ.succ := by
  have he := (direction_congr (direction_congr h (0,planeAxis j)) (0,planeAxis i)).eq_of_nhds
  rw [second_comp _ hf.contDiffAt,second_comp _ hg.contDiffAt,
    s.include_angular,s.include_angular] at he
  exact he

theorem second_restrict_mixed (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : (fun y => first f (s.includeLeg y) s.n)
      =ᶠ[𝓝 z] (fun y => first g (s.includeLeg y) s.n)) :
    second f (s.includeLeg z) 1 0 = second g (s.includeLeg z) 1 0 := by
  have he (u : Slice → F) (hu : ContDiff ℝ ∞ u) :
      second u (s.includeLeg z) 1 0 = second u (s.includeLeg z) s.t s.n := by
    cases s
    · exact congrFun (D_comm hu (axis 1) (axis 0)) _
    rfl
  have hh : D (axis s.n) f ∘ s.includeLeg =ᶠ[𝓝 z] D (axis s.n) g ∘ s.includeLeg := h
  have hm := (direction_congr hh (1,0)).eq_of_nhds
  rw [first_comp _ ((D_smooth hf _).differentiable (by simp) _),
    first_comp _ ((D_smooth hg _).differentiable (by simp) _),s.include_tangent] at hm
  rw [he f hf,he g hg]
  exact hm

structure Preserved (P : Formula F) (g f : Slice → F) (p : Slice) : Prop where
  value : g p = f p
  derivative : first g p = first f p
  equation : P.op g p = P.op f p

theorem preserved_at (P : Formula F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f ∘ s.includeLeg =ᶠ[𝓝 z] g ∘ s.includeLeg)
    (hn : (fun y => first f (s.includeLeg y) s.n)
      =ᶠ[𝓝 z] (fun y => first g (s.includeLeg y) s.n))
    (hc : Canonical (P.metric (s.includeLeg z,g (s.includeLeg z)))) :
    Preserved P f g (s.includeLeg z) := by
  have hv : f (s.includeLeg z) = g (s.includeLeg z) := h.eq_of_nhds
  have hd := first_restrict hf hg h hn.eq_of_nhds
  refine ⟨hv,hd,?_⟩
  rw [Formula.op,Formula.op,hv,hd,Face.principal hf hc,Face.principal hg hc,
    second_restrict_mixed hf hg hn]
  simp only [second_restrict hf hg h]

/-- Replacing the vertical first jet leaves both reduced equations
unchanged, given only agreement of the corner data. -/
theorem correct_preserved {P : Formula F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ᶠ y in 𝓝 x, Compatible P f g y) (s : Face) (t : ℝ)
    (hc : Canonical (P.metric (s.includeLeg (t,x),
      (match s with | .u => f | .v => g) (s.includeLeg (t,x))))) :
    Preserved P (correct f g) (match s with | .u => f | .v => g) (s.includeLeg (t,x)) := by
  have hd := correct_smooth hf hg
  cases s
  · obtain ⟨hv,hn⟩ := restriction hf hg h t
    exact preserved_at P hd hf hv hn hc
  have hv (y : Leg.Parameters) := correct_short (p := Face.v.includeLeg y) hf hg rfl
  refine preserved_at (s := .v) (z := (t,x)) P hd hg
    (Eventually.of_forall fun y => (hv y).1) ?_ hc
  exact Eventually.of_forall fun y => DFunLike.congr_fun (hv y).2 _

end Mixed

end Chart

end

end NullPenrose.Characteristic.Goursat
