module

public import NullPenrose.Characteristic.GaussianFrame

/-!
# The longitudinal metric Hessian

The constrained first and second jets follow by differentiation along
the null sheet. These formulas precede the energy condition and do not
use the optical transport equations.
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

lemma atH_foot {a : Event} (ha : a.2.1 = 0) : atH (foot a) = a := by simp [atH, foot, ← ha]
lemma ell_zero : ell.2.1 = 0 := rfl
lemma ell_tan (x : V3) : Tan x ell := zero_dotProduct _
lemma other_tan (x : V3) : Tan x other := zero_dotProduct _

namespace Raw

variable (M : Raw)

def probe (b c e : Event) (z : Base) := M.d (atH z) (field b z) c e

lemma probe_C1 (b c e : Event) : ContDiff ℝ 1 (M.probe b c e) :=
  (((M.smooth_d.comp atH_smooth).clm_apply (field_C1 b)).clm_apply
    contDiff_const).clm_apply contDiff_const

lemma probe_diff (z : Base) (a : Event) {b : Event} (hb : Tan z.2 b)
    (ha : a.2.1 = 0) (c e : Event) :
    fderiv ℝ (M.probe b c e) z (foot a) = M.G (atH z) a b c e := by
  have hd := along (M.smooth_d.comp atH_smooth) z (foot a)
  rw [horizon_diff M.smooth_d, atH_foot ha] at hd
  have hh := (((hd.clm_apply (along (field_C1 b) z (foot a))).clm_apply
    (hasDerivAt_const (0:ℝ) c)).clm_apply (hasDerivAt_const (0:ℝ) e))
  apply along_unique (M.probe_C1 b c e)
  refine hh.congr_deriv ?_
  simp only [axis_zero, field_eq hb, field_normal hb, Function.comp_apply,
    foot, dotProduct_comm b.2.2 a.2.2, map_smul, add_apply, smul_apply, map_zero,
    add_zero, smul_eq_mul, G, inner, dd, d, atH]
  ring

end Raw

namespace Chart

variable (C : Chart)

lemma d_null {z : Base} (hz : z ∈ tube C.S.T) {a : Event}
    (ha : Tan z.2 a) (ha₀ : a.2.1 = 0) (b : Event) :
    C.M.d (atH z) a ell b = 0 := by
  have h₁ := (C.M.component_C2 ell b).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have hd := tube_diff (h₁.comp atH_smooth) (contDiff_const (c := -b.2.1))
    C.S.time.continuous C.S.hT (fun _ h => (C.null_product h b).1) hz (a := foot a) ha
  rw [horizon_diff h₁, atH_foot ha₀, fderiv_const_apply] at hd
  exact (C.M.d_eq ..).trans hd

lemma d_pair {z : Base} (hz : z ∈ tube C.S.T) {a : Event} (ha : Tan z.2 a) :
    C.M.d (atH z) a ell ell = 0 := by
  have hd := C.d_null hz (a := atH (foot a)) ha rfl ell
  have ht := C.affine _ hz
  have he : a = atH (foot a) + a.2.1 • other := by simp [atH,foot,other]
  rw [he,Raw.d,map_add,map_smul,add_apply,smul_apply,add_apply,smul_apply]
  change C.M.d _ _ _ _ + _ • C.M.d _ _ _ _ = _
  rw [hd, ht, smul_zero, add_zero]

lemma G_null {z : Base} (hz : z ∈ tube C.S.T) {a b : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (ha₀ : a.2.1 = 0) (hb₀ : b.2.1 = 0) (c : Event) :
    C.M.G (atH z) a b ell c = 0 := by
  have hd := tube_diff (C.M.probe_C1 b ell c) (contDiff_const (c := (0:ℝ)))
    C.S.time.continuous C.S.hT (fun _ h => C.d_null h (a := field b _)
      (Collar.proj_tan h.1 _) hb₀ _) hz (a := foot a) ha
  rwa [C.M.probe_diff _ _ hb ha₀, fderiv_const_apply] at hd

lemma K_null {z : Base} (hz : z ∈ tube C.S.T) {a : Event} (ha : Tan z.2 a) :
    C.M.K (atH z) ell ell a = 0 := by
  rw [Raw.K, C.d_pair hz ha, C.d_null hz (ell_tan _) rfl, add_zero, sub_zero, zero_div]

lemma K_pair {z : Base} (hz : z ∈ tube C.S.T) {a : Event} (ha : Tan z.2 a) :
    C.M.K (atH z) a ell ell = 0 := by
  rw [Raw.K, C.d_pair hz ha]
  ring

lemma K_axis {z : Base} (hz : z ∈ tube C.S.T) {a b : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (ha₀ : a.2.1 = 0) (hb₀ : b.2.1 = 0) :
    C.M.K (atH z) a ell b = C.M.d (atH z) ell a b / 2 := by
  rw [Raw.K, C.d_null hz ha ha₀, C.M.d_symm _ b a ell, C.d_null hz hb hb₀,
    zero_add, sub_zero]

lemma metric_rate {f : Base → ℝ} (hf : ContDiff ℝ 1 f)
    {A : Base → Endo} (hA : ContDiff ℝ 1 A) {u v : V3} {r : ℝ}
    (he : ∀ z ∈ tube C.S.T, f z = r + tangentPart z.2 (A z) v ⬝ᵥ u)
    {z : Base} (hz : z ∈ tube C.S.T) :
    fderiv ℝ f z (1,0) = tangentPart z.2 (radial A z) v ⬝ᵥ u := by
  let g (z : Base) := r + A z (tproj z.2 v) ⬝ᵥ tproj z.2 u
  have hg : ContDiff ℝ 1 g := contDiff_const.add (contDiff_dot
    (hA.clm_apply (contDiff_tproj contDiff_snd contDiff_const))
    (contDiff_tproj contDiff_snd contDiff_const))
  have hp (A : Endo) (x : V3) : tangentPart x A v ⬝ᵥ u = A (tproj x v) ⬝ᵥ tproj x u := by
    simp only [tangentPart_apply, tproj, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm x u]
    ring
  have hd := tube_diff hf hg C.S.time.continuous C.S.hT
    (fun z hz => (he z hz).trans (congrArg (r + ·) (hp _ _))) hz
    (a := (1,0)) (zero_dotProduct _)
  rw [hd, hp]
  rcases z with ⟨s,x⟩
  have h := (hasDerivAt_dot ((radial_deriv (hA.differentiable one_ne_zero (s,x))).clm_apply
    (hasDerivAt_const s (tproj x v))) (hasDerivAt_const s (tproj x u))).const_add r
  exact (radial_deriv (hg.differentiable one_ne_zero (s,x))).unique
    (h.congr_deriv (by simp))

lemma longitudinal {z : Base} (hz : z ∈ tube C.S.T) (a b : Event) :
    C.M.d (atH z) ell a b = tangentPart z.2 (radial C.S.q z) b.2.2 ⬝ᵥ a.2.2 := by
  have h₁ := (C.M.component_C2 a b).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have hd := C.metric_rate (h₁.comp atH_smooth) (C.S.smooth.of_le (by norm_num))
    (u := a.2.2) (v := b.2.2) (r := -(a.1 * b.2.1 + a.2.1 * b.1))
    (fun z h => C.origin z h a b) hz
  rw [horizon_diff h₁] at hd
  exact (C.M.d_eq ..).trans hd

lemma longitudinal_second {z : Base} (hz : z ∈ tube C.S.T) (a b : Event) :
    C.M.G (atH z) ell ell a b =
      tangentPart z.2 (radial (radial C.S.q) z) b.2.2 ⬝ᵥ a.2.2 := by
  have hd := C.metric_rate (C.M.probe_C1 ell a b)
    (radial_C1 (C.S.smooth.of_le (by norm_num))) (u := a.2.2) (v := b.2.2) (r := 0)
    (fun z h => by rw [Raw.probe, field_eq (ell_tan _), C.longitudinal h, zero_add]) hz
  exact (C.M.probe_diff z ell (ell_tan _) rfl a b).symm.trans hd

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
