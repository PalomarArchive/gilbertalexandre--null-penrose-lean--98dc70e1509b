module

public import NullPenrose.Characteristic.QuasilinearProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth divided difference on a periodic grid
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

open MeasureTheory

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {N : ℕ}

def secantMap (g : F → G) (p : F × F) : F →L[ℝ] G :=
  ∫ s in Ioc (0:ℝ) 1, fderiv ℝ g (p.1 + s • (p.2 - p.1))

theorem secantMap_smooth {g : F → G} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (secantMap g) := by
  let f (p : F × F) (s : ℝ) := fderiv ℝ g (p.1 + s • (p.2 - p.1))
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    (h.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp
      (contDiff_fst.fst.add (contDiff_snd.smul (contDiff_fst.snd.sub contDiff_fst.fst)))
  exact ContDiff.parametric_integral (f := f) (μ := volume) isCompact_Icc Ioc_subset_Icc_self
    (measure_Ioc_lt_top.ne) hf

theorem secantMap_apply [CompleteSpace G] {g : F → G} (h : ContDiff ℝ ∞ g) (x y : F) :
    secantMap g (x,y) (y-x) = g y - g x := by
  let l := fun s : ℝ => x + s • (y-x)
  have hl (s : ℝ) : HasDerivAt l (y-x) s := by
    simpa [l] using (((hasDerivAt_id' s).smul_const (y-x)).const_add x)
  have hc : Continuous (fun s => fderiv ℝ g (l s)) :=
    (h.continuous_fderiv (by simp)).comp (continuous_iff_continuousAt.mpr fun s =>
      (hl s).continuousAt)
  have hg : ∀ s, HasDerivAt (g ∘ l) (fderiv ℝ g (l s) (y-x)) s := fun s =>
    ((h.differentiable (by simp)) (l s)).hasFDerivAt.comp_hasDerivAt s (hl s)
  rw [secantMap, ContinuousLinearMap.integral_apply
    (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (y-x),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
      ((hc.clm_apply continuous_const).intervalIntegrable _ _)]
  simp [l]

theorem secantMap_period {g : F → G} (z : F) (h : ∀ x, g (x+z) = g x) (x y : F) :
    secantMap g (x+z,y+z) = secantMap g (x,y) := by
  have hd (x) : fderiv ℝ g (x+z) = fderiv ℝ g x := by
    rw [← fderiv_comp_add_right,show (fun t => g (t+z)) = g from funext h]
  simp only [secantMap,add_sub_add_right_eq_sub,add_right_comm x z,hd]

def step (j : Axis) : Point := (0,Pi.single j 1)

@[simp] theorem norm_step (j : Axis) : ‖step j‖ = 1 := by
  simp [step,Prod.norm_def,Pi.norm_single]

variable [NeZero N]

theorem mesh_pos (N : ℕ) [NeZero N] : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)

theorem gridPoint_norm (i : Grid N) : ‖gridPoint i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rw [gridPoint,Real.norm_of_nonneg (by positivity),div_le_one (mesh_pos N)]
  exact_mod_cast (ZMod.val_lt (i j)).le

theorem gridPoint_shift (t : ℝ) (i : Grid N) (j : Axis) :
    ∃ z, (t,gridPoint (i+Pi.single j 1)) =
      translate ((t,gridPoint i) + (N:ℝ)⁻¹ • step j) z := by
  have hz : ((↑(i j+1).val - ↑(i j).val - 1 : ℤ) : ZMod N) = 0 := by
    simp
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  refine ⟨Pi.single j k,Prod.ext (by simp [translate,step]) ?_⟩
  funext a
  by_cases ha : a = j
  · subst a
    simp only [translate,step,Prod.snd_add,Prod.smul_snd,gridPoint,Pi.single_eq_same,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one]
    have hm := mesh_pos N
    have h' : ((i j+1).val:ℝ) - (i j).val - 1 = (N:ℝ) * (k:ℝ) := by exact_mod_cast hk
    field_simp
    linarith
  simp [translate,step,gridPoint,Pi.single_eq_of_ne ha]

structure PeriodicField (g : Point × F → G) : Prop where
  smooth : ContDiff ℝ ∞ g
  periodic : ∀ p z y, g (translate p z,y) = g (p,y)

def sample (g : Point × F → G) (t : ℝ) (u : Grid N → F) (i : Grid N) :=
  g ((t,gridPoint i),u i)

def adjacent (u : Grid N → F) (j : Axis) (i : Grid N) : ℝ × F × F :=
  ((N:ℝ)⁻¹,u i,shift (Pi.single j 1) u i)

def increment (u : Grid N → F) (j : Axis) (i : Grid N) : Point × F :=
  (step j,diff j u i)

def divided (g : Point × F → G) (j : Axis) :
    Point × ℝ × F × F → Point × F →L[ℝ] G :=
  fun p => secantMap g ((p.1,p.2.2.1),(p.1 + p.2.1 • step j,p.2.2.2))

def periodVector (z : Axis → ℤ) : Point := (0,fun j => (z j : ℝ))

theorem translate_eq (p : Point) (z : Axis → ℤ) : translate p z = p + periodVector z := by
  exact Prod.ext (add_zero _).symm rfl

variable {g : Point × F → G}

theorem PeriodicField.period (h : PeriodicField g) (z : Axis → ℤ) (x : Point × F) :
    g (x + (periodVector z, 0)) = g x := by
  obtain ⟨p,y⟩ := x
  simpa [translate_eq] using h.periodic p z y

theorem PeriodicField.divided (h : PeriodicField g) (j : Axis) : PeriodicField (divided g j) := by
  refine ⟨(secantMap_smooth h.smooth).comp ?_,?_⟩
  · fun_prop
  intro p z y
  simp only [Quasilinear.divided,translate_eq]
  convert secantMap_period _ (h.period z) (p,y.2.1) (p + y.1 • step j,y.2.2) using 2
  simp [add_right_comm p (periodVector z)]

theorem PeriodicField.diff_sample [CompleteSpace G] (h : PeriodicField g) (t : ℝ) (u : Grid N → F) (j : Axis) :
    diff j (sample g t u) =
      act (sample (Quasilinear.divided g j) t (adjacent u j)) (increment u j) := by
  funext i
  obtain ⟨z,hz⟩ := gridPoint_shift t i j
  let x : Point × F := ((t,gridPoint i),u i)
  let y : Point × F := ((t,gridPoint i) + (N:ℝ)⁻¹ • step j,u (i + Pi.single j 1))
  have he : increment u j i = (N:ℝ) • (y-x) := by
    ext <;> simp [increment,diff,x,y,smul_inv_smul₀ (mesh_pos N).ne']
  change (N:ℝ) • (g ((t,gridPoint (i+Pi.single j 1)),_) - g x) =
    secantMap g (x,y) (increment u j i)
  rw [he,map_smul,secantMap_apply h.smooth,hz,h.periodic]

def factor (g : Point × F → G) (x : Point × F) : F →L[ℝ] G :=
  (secantMap g ((x.1,0),x)).comp (ContinuousLinearMap.inr ℝ Point F)

theorem PeriodicField.factor (h : PeriodicField g) : PeriodicField (factor g) := by
  refine ⟨((secantMap_smooth h.smooth).comp ?_).clm_comp contDiff_const,?_⟩
  · fun_prop
  intro p z y
  unfold Quasilinear.factor
  rw [translate_eq]
  have he := secantMap_period _ (h.period z) (p,0) (p,y)
  simp only [Prod.mk_add_mk,add_zero] at he
  rw [he]

theorem PeriodicField.factor_apply [CompleteSpace G] (h : PeriodicField g)
    (p : Point) (y : F) (h₀ : g (p,0) = 0) : Quasilinear.factor g (p,y) y = g (p,y) := by
  simpa [Quasilinear.factor,h₀] using secantMap_apply h.smooth (p,0) (p,y)

end NullPenrose.Characteristic.Quasilinear
