module

public import NullPenrose.ShearedComplete.RNImpact
public import NullPenrose.ShearedComplete.RNCharge

/-!
# The electric test on each charged comparison sky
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

variable {θ : Voltage} {a y s : ℝ}

lemma Sub.tendsto_R (h : Sub θ a y) : Tendsto (R θ a y) atTop atTop := by
  apply tendsto_atTop.mpr
  intro u
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (travel θ a y (max a u))]
    with t ht ht'
  have hm : max a u ≤ R θ a y t := by
    apply (h.range.mono.le_iff_le (h.range.left.le.trans (le_max_left _ _))
      (h.above ht).le).mp
    rwa [(h.spec ht).2]
  exact (le_max_right _ _).trans hm

namespace Test

variable (Z : Test θ) {x : V3} (ω : Angle)

lemma sub_at (hx : x ∈ S2) : Sub θ Z.a (Z.y x) := by
  obtain ⟨u,v,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  exact Z.domain (u,v)

lemma radius_pos (hs : 0 ≤ s) (hx : x ∈ S2) : 0 < Z.radius s x :=
  (Z.sub_at hx).pos hs

lemma horizon (hs : 0 < s) (hx : x ∈ S2) : Z.a < Z.radius s x :=
  (Z.sub_at hx).gt hs

lemma f_pos (hs : 0 < s) (hx : x ∈ S2) : 0 < f θ Z.a (Z.radius s x) :=
  RN.f_pos θ Z.ha (Z.horizon hs hx)

lemma D_sq (hs : 0 ≤ s) (hx : x ∈ S2) :
    D θ Z.a (Z.y x) (Z.radius s x)^2 =
      1 - Z.y x * f θ Z.a (Z.radius s x) / Z.radius s x^2 :=
  (Z.sub_at hx).D_sq hs

lemma φ_zero (hx : x ∈ S2) : Z.φ 0 x = -θ.val := by
  unfold φ radius charge
  rw [(Z.sub_at hx).R_zero]
  field_simp [Z.ha.ne']

lemma φ₁_nonneg (hs : 0 ≤ s) (hx : x ∈ S2) : 0 ≤ Z.φ₁ s x :=
  mul_nonneg (div_nonneg (mul_nonneg θ.property.1 Z.ha.le) (sq_nonneg _))
    ((Z.sub_at hx).D_pos hs).le

lemma φ_deriv (hs : 0 ≤ s) (hx : x ∈ S2) :
    HasDerivAt (fun t => Z.φ t x) (Z.φ₁ s x) s := by
  refine (((hasDerivAt_const s (-(charge θ Z.a))).div
    ((Z.sub_at hx).diff_R hs) (Z.radius_pos hs hx).ne')).congr_deriv ?_
  simp only [φ₁,q₀,radius]
  ring

lemma φ_tendsto (hx : x ∈ S2) : Tendsto (fun t => Z.φ t x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Z.sub_at hx).tendsto_R

lemma smooth_y : ContDiff ℝ 2 Z.y := (contDiff_dot_self (k := 2)).comp Z.hb

lemma smooth_radius (hs : 0 ≤ s) (hx : x ∈ S2) :
    ContDiffAt ℝ 2 (fun z : Screen.Base => Z.radius z.1 z.2) (s,x) := by
  have h := ((Z.sub_at hx).smooth_R hs).comp (s,x)
    (show ContDiffAt ℝ 2 (fun z : Screen.Base => (Z.a,Z.y z.2,z.1)) (s,x) from
      contDiffAt_const.prodMk ((Z.smooth_y.comp contDiff_snd).contDiffAt.prodMk contDiffAt_fst))
  exact h

lemma φ_smooth (hs : 0 ≤ s) (hx : x ∈ S2) :
    ContDiffAt ℝ 2 (fun z : Screen.Base => Z.φ z.1 z.2) (s,x) :=
  contDiffAt_const.div (Z.smooth_radius hs hx) (Z.radius_pos hs hx).ne'

lemma y_deriv (i : Fin 2) :
    fderiv ℝ Z.y (sky ω) (Z.basis ω i) = 2 * Z.d ω * Z.H ω 0 i := by
  let x := sky ω
  let v := Z.basis ω i
  have hd := (Z.hb.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_deriv x v) (by simp)
  have he := ((Z.smooth_y.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_deriv x v) (by simp)).unique (hasDerivAt_dot hd hd)
  rw [he]
  simp only [zero_smul,add_zero,x,v,H,Hadapt_apply,sky,basis,
    b_eq_adapted Z.htan,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm (ehat Z.b ω.1 ω.2 0)]
  change _ = 2 * Real.sqrt (sqS Z.b ω.1 ω.2) * _
  ring

lemma φ_grad (hs : 0 ≤ s) :
    project (Z.basis ω) (tgrad (Z.φ s) (sky ω)) =
      electricGradient (Z.H ω) (C₀ θ Z.a (Z.d ω) (Z.radius s (sky ω)))
        (g θ Z.a (Z.y (sky ω)) (Z.radius s (sky ω)))
        (lker θ Z.a (Z.y (sky ω)) (Z.radius s (sky ω))) := by
  let x := sky ω
  have h := Z.domain ω
  have hr := h.pos hs
  have hu := ((hasDerivAt_const (Z.y x) (-(charge θ Z.a))).div (h.diff_y hs) hr.ne')
  have hd := (hu.comp_hasFDerivAt x (Z.smooth_y.differentiable
    (by norm_num) x).hasFDerivAt).fderiv
  change fderiv ℝ (Z.φ s) x = _ at hd
  ext i
  have hv : Z.basis ω i ⬝ᵥ sky ω = 0 := ehat_tan _ _ _ _
  rw [project,tgrad_dot_tan hv,hd,_root_.smul_apply,
    smul_eq_mul,Z.y_deriv]
  simp only [C₀,g,radius,electricGradient,x]
  field_simp
  ring

end Test

end RN


end

end NullPenrose.ShearedFit
