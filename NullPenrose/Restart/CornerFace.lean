module

public import NullPenrose.Restart.CornerLegTransport

/-!
# Two presentations of the same first characteristic jet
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

open Leg (Parameters generator)

/-- Choice of normal coordinate. -/
inductive Face
| u
| v
deriving DecidableEq

namespace Face

def opposite : Face → Face
  | u => v
  | v => u

def n : Face → Slot
  | u => 1
  | v => 0

def t (s : Face) := s.opposite.n

def includeLeg : Face → Parameters →L[ℝ] Slice
  | u => ContinuousLinearMap.inr ℝ ℝ Parameters
  | v => swapL.comp (ContinuousLinearMap.inr ℝ ℝ Parameters)

def forget : Face → Slice →L[ℝ] Parameters
  | u => ContinuousLinearMap.snd ℝ ℝ Parameters
  | v => (ContinuousLinearMap.snd ℝ ℝ Parameters).comp swapL

def coordinate : Face → Slice →L[ℝ] ℝ
  | u => ContinuousLinearMap.fst ℝ ℝ Parameters
  | v => (ContinuousLinearMap.fst ℝ ℝ Parameters).comp swapL

variable (s : Face)

theorem opposite_opposite : s.opposite.opposite = s := by cases s <;> rfl

theorem distinct : s.n ≠ s.t := by cases s <;> decide

theorem forget_include (z : Parameters) : s.forget (s.includeLeg z) = z := by cases s <;> rfl

theorem coordinate_include (z : Parameters) : s.coordinate (s.includeLeg z) = 0 := by cases s <;> rfl

theorem coordinate_other (z : Parameters) : s.opposite.coordinate (s.includeLeg z) = z.1 := by
  cases s <;> rfl

theorem forget_other (z : Parameters) : s.opposite.forget (s.includeLeg z) = (0,z.2) := by
  cases s <;> rfl

theorem coordinate_normal : s.coordinate (axis s.n) = 1 := by cases s <;> rfl

theorem forget_normal : s.forget (axis s.n) = 0 := by cases s <;> rfl

theorem coordinate_other_normal : s.opposite.coordinate (axis s.n) = 0 := by cases s <;> rfl

theorem forget_other_normal : s.opposite.forget (axis s.n) = (1,0) := by cases s <;> rfl

theorem include_tangent : s.includeLeg (1,0) = axis s.t := by cases s <;> rfl

theorem include_angular (i : Fin 2) :
    s.includeLeg (0,planeAxis i) = axis i.succ.succ := by
  rw [axisX]
  cases s <;> rfl

theorem angular_index {i : Slot} (hn : i ≠ s.n) (ht : i ≠ s.t) :
    ∃ j : Fin 2, i = j.succ.succ := by
  cases s <;> fin_cases i
  all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact (hn rfl).elim | exact (ht rfl).elim

def attach (Y : Parameters → F) (p : Slice) := s.coordinate p • Y (s.forget p)

def trim (Y : Parameters → F) (D : Plane → F) (z : Parameters) :=
  Y z - z.1 • D z.2

/-- Add the two prescribed normal jets, counting the mixed term only once. -/
def combine (f : Slice → F) (Y Z : Parameters → F) (D : Plane → F) :=
  f + s.attach Y + s.opposite.attach (trim Z D)

theorem flip (f : Slice → F) (Y Z : Parameters → F) (D : Plane → F) :
    s.combine f Y Z D = s.opposite.combine f Z Y D := by
  funext p
  rw [combine,combine,s.opposite_opposite]
  have h₁ : (s.forget p).1 = s.opposite.coordinate p := by cases s <;> rfl
  have h₂ : (s.opposite.forget p).1 = s.coordinate p := by cases s <;> rfl
  have h₃ : (s.opposite.forget p).2 = (s.forget p).2 := by cases s <;> rfl
  simp only [Pi.add_apply,attach,trim,smul_sub,h₁,h₂,h₃,smul_smul,
    mul_comm (s.opposite.coordinate p) (s.coordinate p)]
  abel

variable {Y Z : Parameters → F} {f g : Slice → F} {T : Plane → F}

theorem attach_smooth (h : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (s.attach Y) :=
  s.coordinate.contDiff.smul (h.comp s.forget.contDiff)

theorem trim_smooth (h : ContDiff ℝ ∞ Y) (hd : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (trim Y T) :=
  h.sub (contDiff_fst.smul (hd.comp contDiff_snd))

theorem combine_smooth (hf : ContDiff ℝ ∞ f) (hy : ContDiff ℝ ∞ Y)
    (hz : ContDiff ℝ ∞ Z) (ht : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (s.combine f Y Z T) :=
  (hf.add (s.attach_smooth hy)).add (s.opposite.attach_smooth (trim_smooth hz ht))

theorem combine_restrict (f : Slice → F) (Y : Parameters → F)
    (h₀ : ∀ x, Z (0,x) = 0) (T : Plane → F) :
    s.combine f Y Z T ∘ s.includeLeg = f ∘ s.includeLeg := by
  funext z
  simp [combine,attach,trim,coordinate_include,forget_other,h₀]

theorem generator_trim (hy : ContDiff ℝ ∞ Y) (T : Plane → F) (z : Parameters) :
    generator (trim Y T) z = generator Y z - T z.2 := by
  have hd := ((Leg.generator_spec hy z).fun_sub ((hasDerivAt_id' z.1).smul_const (T z.2))).deriv
  rw [one_smul] at hd
  exact hd

theorem D_attach (hy : ContDiff ℝ ∞ Y) (p v : Slice) :
    D v (s.attach Y) p = s.coordinate p • D (s.forget v) Y (s.forget p) +
      s.coordinate v • Y (s.forget p) := by
  have hh := ((hy.comp s.forget.contDiff).differentiable (by simp) p)
  change fderiv ℝ ((s.coordinate : Slice → ℝ) • (Y ∘ s.forget)) p v = _
  rw [fderiv_smul s.coordinate.differentiableAt hh,s.coordinate.fderiv,
    fderiv_comp p (hy.differentiable (by simp) _) s.forget.differentiableAt,s.forget.fderiv]
  rfl

theorem first_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Slice) (i : Slot) :
    first (f+g) p i = first f p i + first g p i := by
  rw [first,D,fderiv_add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  rfl

theorem combine_normal (hf : ContDiff ℝ ∞ f) (hy : ContDiff ℝ ∞ Y)
    (hz : ContDiff ℝ ∞ Z) (ht : ContDiff ℝ ∞ T)
    (z : Parameters) (h : generator Z (0,z.2) = T z.2) :
    first (s.combine f Y Z T) (s.includeLeg z) s.n =
      first f (s.includeLeg z) s.n + Y z := by
  have ha := s.attach_smooth hy
  have hb := trim_smooth hz ht
  rw [combine,first_add (f := f+s.attach Y) (hf.add ha) (s.opposite.attach_smooth hb),
    first_add hf ha]
  simp only [first]
  rw [D_attach _ hy,D_attach _ hb,coordinate_include,coordinate_normal,forget_include,
    coordinate_other_normal,forget_other_normal,forget_other,← Leg.generator_eq hb,
    generator_trim hz,h]
  simp

theorem first_restrict (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f ∘ s.includeLeg = g ∘ s.includeLeg) (z : Parameters) {i : Slot} (hi : i ≠ s.n) :
    first f (s.includeLeg z) i = first g (s.includeLeg z) i := by
  have hh (w : Parameters) : D (s.includeLeg w) f (s.includeLeg z) =
      D (s.includeLeg w) g (s.includeLeg z) := by
    rw [← first_comp _ (hf.differentiable (by simp) _),h,
      first_comp _ (hg.differentiable (by simp) _)]
  by_cases he : i = s.t
  · rw [he,first,first,← s.include_tangent]
    exact hh _
  obtain ⟨j,rfl⟩ := s.angular_index hi he
  rw [first,first,← s.include_angular]
  exact hh _

theorem second_angular (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f ∘ s.includeLeg = g ∘ s.includeLeg) (z : Parameters) (i j : Fin 2) :
    second f (s.includeLeg z) i.succ.succ j.succ.succ =
      second g (s.includeLeg z) i.succ.succ j.succ.succ := by
  rw [second,second,← s.include_angular i,← s.include_angular j,
    ← second_comp _ hf.contDiffAt,h,second_comp _ hg.contDiffAt]

theorem second_normal (hf : ContDiff ℝ ∞ f) (z : Parameters) :
    second f (s.includeLeg z) s.t s.n =
      generator (fun q => first f (s.includeLeg q) s.n) z := by
  have hd := D_smooth hf (axis s.n)
  rw [Leg.generator_eq (show ContDiff ℝ ∞ (fun q => first f (s.includeLeg q) s.n) from
    hd.comp s.includeLeg.contDiff)]
  change D (axis s.t) _ _ = D _ ((D (axis s.n) f) ∘ s.includeLeg) _
  rw [first_comp _ (hd.differentiable (by simp) _),s.include_tangent]

theorem second_mixed (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hy : ContDiff ℝ ∞ Y) (z : Parameters)
    (h : ∀ t, first f (s.includeLeg (t,z.2)) s.n =
      first g (s.includeLeg (t,z.2)) s.n + Y (t,z.2)) :
    second f (s.includeLeg z) 1 0 =
      second g (s.includeLeg z) 1 0 + generator Y z := by
  have he (u : Slice → F) (hu : ContDiff ℝ ∞ u) :
      second u (s.includeLeg z) 1 0 = second u (s.includeLeg z) s.t s.n := by
    cases s
    · exact congrFun (D_comm hu (axis 1) (axis 0)) _
    rfl
  rw [he f hf,he g hg,second_normal _ hf,second_normal _ hg]
  let G := fun q => first g (s.includeLeg q) s.n
  have hG : ContDiff ℝ ∞ G := (D_smooth hg _).comp s.includeLeg.contDiff
  rw [← Leg.generator_add hG hy,generator,generator,funext h]
  rfl

theorem principal (hf : ContDiff ℝ ∞ f) {A : Symbol} (h : Canonical A) (p : Slice) :
    contract A (second f p) = (-2:ℝ) • second f p 1 0 +
      ∑ i, ∑ j, block A i j • second f p i.succ.succ j.succ.succ := by
  rw [split A (second f p) (fun i j => congrFun (D_comm hf (axis i) (axis j)) p)]
  simp [h.uu,h.vv,h.uv,h.xu,h.xv]

theorem principal_change (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hy : ContDiff ℝ ∞ Y) {A : Symbol} (ha : Canonical A) (z : Parameters)
    (h : f ∘ s.includeLeg = g ∘ s.includeLeg)
    (hn : ∀ t, first f (s.includeLeg (t,z.2)) s.n =
      first g (s.includeLeg (t,z.2)) s.n + Y (t,z.2)) :
    contract A (second f (s.includeLeg z)) =
      contract A (second g (s.includeLeg z)) + (-2:ℝ) • generator Y z := by
  rw [principal hf ha,principal hg ha,s.second_mixed hf hg hy z hn]
  simp only [s.second_angular hf hg h,smul_add]
  abel

end Face

end Chart

end

end NullPenrose.Characteristic.Goursat
