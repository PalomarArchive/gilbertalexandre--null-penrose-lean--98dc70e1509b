module

public import NullPenrose.ShearedComplete.RNSkyTerm
public import NullPenrose.ShearedComplete.MaxwellVoltage
public import NullPenrose.ShearedComplete.PolarLaw
public import NullPenrose.Restart.ClippedStokes

/-!
# The charged angular pairing on the translated cone

The affine part is a spherical divergence after taking the two radial moments.
The coframe correction has zero trace on the graph and uses clipped Stokes.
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


open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD integral_divD_skyProb)

namespace Test

variable {θ : Voltage} (Z : Test θ) (S : Physical) (τ : ℝ) (ω : Angle)

lemma b_dot (i : Fin 2) :
    Z.b (sky ω) ⬝ᵥ Z.basis ω i = if i = 0 then Z.d ω else 0 := by
  rw [sky,b_eq_adapted Z.htan,basis,smul_dotProduct,ehat_dot,smul_eq_mul]
  fin_cases i <;> simp [d,y,sky,sqS]

lemma scalar_component {w : V3 → ℝ} (h : DifferentiableAt ℝ w (sky ω)) (i j : Fin 2) :
    fderiv ℝ (fun x => w x • Z.b x) (sky ω) (Z.basis ω j) ⬝ᵥ Z.basis ω i =
      w (sky ω) * Z.H ω i j +
        fderiv ℝ w (sky ω) (Z.basis ω j) * (if i = 0 then Z.d ω else 0) := by
  rw [fderiv_fun_smul h (Z.hb.differentiable (by norm_num) _),_root_.add_apply,
    _root_.smul_apply,ContinuousLinearMap.smulRight_apply,add_dotProduct,smul_dotProduct,
    smul_dotProduct,Z.b_dot,H,Hadapt_apply]
  rfl

def scale (x : V3) := baseX θ Z.a (Z.y x) (S.u x + τ)

lemma scale_smooth {x : V3} (hx : x ∈ S2) : ContDiffAt ℝ 2 (Z.scale S τ) x := by
  have h := Z.sub_at hx
  have hc := h.smooth_c.comp x (contDiffAt_const.prodMk Z.smooth_y.contDiffAt)
  exact contDiffAt_const.sub (((((contDiffAt_const.add hc).sub
    (contDiffAt_const.mul (S.delay.contDiffAt.add contDiffAt_const)))).mul
      (h.smooth_chi.comp x Z.smooth_y.contDiffAt)).div_const 2)

lemma scale_deriv (i : Fin 2) :
    fderiv ℝ (Z.scale S τ) (sky ω) (Z.basis ω i) =
      deriv (fun v => baseX θ Z.a v (S.u (sky ω) + τ)) (Z.y (sky ω)) *
        (2 * Z.d ω * Z.H ω 0 i) + chi θ Z.a (Z.y (sky ω)) *
        project (Z.basis ω) (tgrad S.u (sky ω)) i := by
  let x := sky ω
  have h := Z.domain ω
  have hy := (Z.smooth_y.differentiable (by norm_num) x).hasFDerivAt
  have hu := ((S.delay.differentiable (by norm_num) x).hasFDerivAt.sub_const (S.u x)).mul
    (h.chi_diff.comp_hasFDerivAt x hy)
  have he : Z.scale S τ = fun z =>
      baseX θ Z.a (Z.y z) (S.u x + τ) + (S.u z - S.u x) * chi θ Z.a (Z.y z) := by
    funext z
    unfold scale baseX
    ring
  have hd := ((h.baseX_diff (S.u x + τ)).comp_hasFDerivAt x hy).add hu
  have ht : Z.basis ω i ⬝ᵥ sky ω = 0 := ehat_tan _ _ _ _
  rw [he,project,tgrad_dot_tan ht]
  change fderiv ℝ _ x _ = _
  erw [hd.fderiv]
  simp only [Function.comp_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    x,Z.y_deriv,sub_self,zero_mul,zero_add]

def baseline : ℝ :=
  let y := Z.y (sky ω)
  let u := S.u (sky ω) + τ
  Z.d ω * chi θ Z.a y * project (Z.basis ω) (tgrad S.u (sky ω)) 0 +
    baseX θ Z.a y u * Z.H ω 1 1 + baseY θ Z.a y u * Z.H ω 0 0


lemma baseline_div :
    let F := fun x => Z.scale S τ x • Z.b x
    divD (fun t p => fderiv ℝ F (nVec t p)) ω.1 ω.2 = Z.baseline S τ ω := by
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  have h := (Z.scale_smooth S τ hx).differentiableAt (by norm_num)
  dsimp only [divD]
  rw [trace_hat _ Z.b]
  change fderiv ℝ _ (sky ω) (Z.basis ω 0) ⬝ᵥ Z.basis ω 0 +
    fderiv ℝ _ (sky ω) (Z.basis ω 1) ⬝ᵥ Z.basis ω 1 = _
  rw [Z.scalar_component ω h,Z.scalar_component ω h,Z.scale_deriv]
  have hs : Z.d ω ^ 2 = Z.y (sky ω) := Real.sq_sqrt (Z.domain ω).hy
  simp only [scale,baseline,↓reduceIte,one_ne_zero,mul_zero,add_zero]
  rw [← (Z.domain ω).baseX_jacobian]
  linear_combination
    2 * Z.H ω 0 0 * deriv (fun v => baseX θ Z.a v (S.u (sky ω) + τ)) (Z.y (sky ω)) * hs

theorem baseline_zero :
    Integrable (Z.baseline S τ) skyProb ∧ (∫ ω, Z.baseline S τ ω ∂skyProb) = 0 := by
  let F := fun x => Z.scale S τ x • Z.b x
  let H := fun t p => fderiv ℝ F (nVec t p)
  have hs (ω : Angle) : ContDiffAt ℝ 2 F (sky ω) :=
    (Z.scale_smooth S τ (show sky ω ∈ S2 from nVec_dot_self _ _)).smul Z.hb.contDiffAt
  have hc : Continuous fun ω : Angle => H ω.1 ω.2 :=
    continuous_iff_continuousAt.mpr fun ω =>
      ((hs ω).continuousAt_fderiv (by norm_num)).comp continuous_nVec.continuousAt
  have ht := hc.clm_apply continuous_eθ
  have hp := hc.clm_apply continuous_eφ
  have he : Z.baseline S τ = fun ω => divD H ω.1 ω.2 :=
    funext fun ω => (Z.baseline_div S τ ω).symm
  rw [he]
  refine ⟨integrable_skyProb (((ht.dotProduct continuous_eθ).add
    (hp.dotProduct continuous_eφ)).continuousOn), integral_divD_skyProb
      (fun t p => ((hs (t,p)).differentiableAt (by norm_num)).hasFDerivAt) ht hp ?_⟩
  intro t p
  rw [show F (nVec t p) = _ from rfl,smul_dotProduct,Z.htan _ (nVec_dot_self t p),smul_zero]


variable {s : ℝ}

lemma field_regular : Regular (Maxwell.domain Z) (fun s => Z.field (max s 0)) := by
  refine Maxwell.regular_of_smooth (ψ := Z.field) (continuous_id'.max continuous_const) ?_
  intro s x hx
  have h : Sub θ Z.a (Z.y x) := ⟨Z.ha,dot_self_nonneg' _,hx⟩
  have hk := (h.smooth_kY (le_max_right s 0)).comp (max s 0,x)
    (show ContDiffAt ℝ 2 (fun z : Base => (Z.a,Z.y z.2,z.1)) (max s 0,x) from
      contDiffAt_const.prodMk ((Z.smooth_y.comp contDiff_snd).contDiffAt.prodMk contDiffAt_fst))
  exact hk.smul (Z.hb.comp contDiff_snd).contDiffAt

lemma field_diff (hs : 0 ≤ s) :
    DifferentiableAt ℝ (Z.field s) (sky ω) := by
  simpa only [max_eq_left hs] using Z.field_regular.diff s (sky ω) (Z.domain ω).lt

lemma field_at (s : ℝ) :
    Z.field s (sky ω) = (Z.d ω * kY θ Z.a (Z.y (sky ω)) s) • Z.basis ω 0 := by
  rw [field,sky,b_eq_adapted Z.htan,smul_smul,mul_comm]
  rfl

lemma field_component (hs : 0 ≤ s) (i j : Fin 2) :
    fderiv ℝ (Z.field s) (sky ω) (Z.basis ω j) ⬝ᵥ Z.basis ω i =
      (if i = 0 then KY θ Z.a (Z.y (sky ω)) s else kY θ Z.a (Z.y (sky ω)) s) *
        Z.H ω i j := by
  have hk := ((Z.domain ω).k_diff_y hs).comp_hasFDerivAt (sky ω)
    (Z.smooth_y.differentiable (by norm_num) _).hasFDerivAt
  rw [show Z.field s = fun x => ((fun v => kY θ Z.a v s) ∘ Z.y) x • Z.b x from rfl,
    Z.scalar_component ω hk.differentiableAt,hk.fderiv,_root_.smul_apply,smul_eq_mul,Z.y_deriv]
  have hs' : Z.d ω ^ 2 = Z.y (sky ω) := Real.sq_sqrt (Z.domain ω).hy
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,one_ne_zero,↓reduceIte,mul_zero,
    add_zero,Function.comp_apply,KY]
  linear_combination hY θ Z.a (Z.y (sky ω)) s * Z.H ω 0 j * hs'

lemma trace_component {C : V3 → Endo} {M : M2}
    (hs : 0 ≤ s) (hc : DifferentiableAt ℝ C (sky ω))
    (he : Represents (Z.basis ω) (sky ω) (C (sky ω)) M) (i : Fin 2) :
    fderiv ℝ (fun x => C x (Z.field s x)) (sky ω) (Z.basis ω i) ⬝ᵥ Z.basis ω i =
      (adj M i 0 * (KY θ Z.a (Z.y (sky ω)) s * Z.H ω 0 i) +
       adj M i 1 * (kY θ Z.a (Z.y (sky ω)) s * Z.H ω 1 i)) +
      Z.d ω * kY θ Z.a (Z.y (sky ω)) s *
      block (Z.basis ω) (fderiv ℝ C (sky ω) (Z.basis ω i)) i 0 := by
  rw [fderiv_clm_apply hc (Z.field_diff ω hs)]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    add_dotProduct]
  rw [he.components (hat_frame Z.b _ _), Z.field_component ω hs,Z.field_component ω hs,
    Z.field_at ω,map_smul,smul_dotProduct]
  simp [block]

lemma div_linear {C : V3 → Endo} {M : M2}
    (hs : 0 ≤ s) (hc : DifferentiableAt ℝ C (sky ω))
    (he : Represents (Z.basis ω) (sky ω) (C (sky ω)) M) :
    divS (fun x => C x (Z.field s x)) ω.1 ω.2 =
      linear M (Z.H ω) (Z.d ω) (kY θ Z.a (Z.y (sky ω)) s) (KY θ Z.a (Z.y (sky ω)) s)
        (L (Momentum.jet (Z.basis ω) (sky ω) C) 0) := by
  rw [divS,trace_hat _ Z.b]
  change fderiv ℝ _ (sky ω) (Z.basis ω 0) ⬝ᵥ Z.basis ω 0 +
    fderiv ℝ _ (sky ω) (Z.basis ω 1) ⬝ᵥ Z.basis ω 1 = _
  rw [Z.trace_component ω hs hc he,Z.trace_component ω hs hc he]
  simp only [linear,L,Momentum.jet,adj,RN.wedge,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  ring


lemma outer_diff (s : ℝ) :
    HasFDerivAt (outerMap S.u s)
      ((fderiv ℝ S.u (sky ω)).smulRight (ContinuousLinearMap.id ℝ V3)) (sky ω) :=
  ((S.delay.differentiable (by norm_num) _).hasFDerivAt.const_add s).smul_const _

lemma outer_col (s : ℝ) :
    L (Momentum.jet (Z.basis ω) (sky ω) (outerMap S.u s)) 0 =
      project (Z.basis ω) (tgrad S.u (sky ω)) 0 := by
  rw [project,tgrad_dot_tan (show Z.basis ω 0 ⬝ᵥ sky ω = 0 from ehat_tan _ _ _ _)]
  simp only [L,Momentum.jet, (outer_diff S ω s).fderiv,ContinuousLinearMap.smulRight_apply,
    block_smul,basis,block_id]
  simp [adj]

lemma outer_rep (s : ℝ) :
    Represents (Z.basis ω) (sky ω) (outerMap S.u (τ+s) (sky ω))
      ((s + (S.u (sky ω) + τ)) • (1 : M2)) := by
  rw [show s + (S.u (sky ω) + τ) = τ+s + S.u (sky ω) by ring]
  constructor
  · rw [outerMap,block_smul,basis,block_id]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj]
  · intro i
    simp only [outerMap,_root_.smul_apply,ContinuousLinearMap.id_apply,smul_dotProduct,
      dotProduct_comm (nVec ω.1 ω.2),sky,basis,ehat_tan,smul_zero]
  · intro i
    simp only [outerMap,_root_.smul_apply,ContinuousLinearMap.id_apply,smul_dotProduct,
      sky,basis,ehat_tan,smul_zero]

lemma inner_rep (hs : τ + s ∈ Icc 0 (S.X ω).T) :
    Represents (Z.basis ω) (sky ω) (innerMap S.u S.T S.D (τ+s) (sky ω))
      (Current.active S τ ω Z s) :=
  Turn.represents (Z.angle ω) (S.realize ω (τ+s) hs)

def adjusted (s : ℝ) (x : V3) :=
  (S.T x - τ - s) • S.D (τ+s) x (Z.field (max s 0) x)

lemma adjusted_regular : Regular (Maxwell.domain Z) (Z.adjusted S τ) := by
  have hD : Regular (Maxwell.domain Z) (fun s => S.D (τ+s)) :=
    Maxwell.regular_of_smooth (ψ := S.D) (continuous_const.add continuous_id')
      (fun _ _ _ => S.smooth.contDiffAt)
  exact (hD.apply Z.field_regular).weight ((S.time.of_le (by norm_num)).sub contDiff_const)

lemma split_field (hs : 0 ≤ s) :
    (fun x => innerMap S.u S.T S.D (τ+s) x (Z.field s x)) =
      (fun x => outerMap S.u (τ+s) x (Z.field s x)) + Z.adjusted S τ s := by
  funext x
  simp only [innerMap,outerMap,adjusted,Pi.add_apply,_root_.add_apply,
    _root_.smul_apply,max_eq_left hs,sub_add_eq_sub_sub]

lemma adjusted_tan (hs : 0 ≤ s) (hm : τ+s ∈ Icc 0 (S.X ω).T) :
    Z.adjusted S τ s (sky ω) ⬝ᵥ sky ω = 0 := by
  have he := congrArg (fun v => v ⬝ᵥ sky ω) (congrFun (Z.split_field S τ hs) (sky ω))
  simp only [Pi.add_apply,Z.field_at,map_smul,add_dotProduct,smul_dotProduct,
    (Z.inner_rep S τ ω hm).tangent, (Z.outer_rep S τ ω s).tangent,smul_zero,zero_add] at he
  exact he.symm


lemma change_div (hs : 0 ≤ s) (hm : τ+s ∈ Icc 0 (S.X ω).T) :
    Z.change S τ ω s = divZS (Z.adjusted S τ) s ω := by
  have hd : DifferentiableAt ℝ (innerMap S.u S.T S.D (τ+s)) (sky ω) :=
    (S.toPolar.C_C2.differentiable (by norm_num) (τ+s, sky ω)).comp (sky ω)
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hi := Z.div_linear ω hs hd (Z.inner_rep S τ ω hm)
  have ho := Z.div_linear ω hs (outer_diff S ω (τ+s)).differentiableAt (Z.outer_rep S τ ω s)
  have ht : L (Momentum.jet (Z.basis ω) (sky ω) (innerMap S.u S.T S.D (τ+s))) =
      Turn.vec (Z.angle ω) (L (S.d ω (τ+s))) := S.toPolar.jet_turn _ ω _
  rw [ht,Z.split_field S τ hs] at hi
  rw [Z.outer_col] at ho
  have d₁ := (outer_diff S ω (τ+s)).differentiableAt.clm_apply (Z.field_diff ω hs)
  have d₂ := (Z.adjusted_regular S τ).diff s (sky ω) (Z.domain ω).lt
  dsimp only [change]
  rw [← hi,← ho]
  change divS _ ω.1 ω.2 - divS _ ω.1 ω.2 = divS _ ω.1 ω.2
  unfold sky at d₁ d₂
  simp only [divS,fderiv_add d₁ d₂,_root_.add_apply,add_dotProduct]
  ring

lemma change_zero (hτ : 0 ≤ τ) :
    let W := fun ω => ∫ s in (0:ℝ)..max 0 (S.T (sky ω) - τ), Z.change S τ ω s
    Integrable W skyProb ∧ (∫ ω, W ω ∂skyProb) = 0 := by
  have hu (t p : ℝ) : Maxwell.domain Z ∈ 𝓝 (nVec t p) :=
    Z.smooth_y.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds (Z.domain (t,p)).lt)
  have ht : ContDiff ℝ 1 (fun x => S.T x - τ) :=
    (S.time.of_le (by norm_num)).sub contDiff_const
  have hm (ω : Angle) {s : ℝ} (hs : 0 ≤ s) (he : s ≤ S.T (sky ω) - τ) :
      τ + s ∈ Icc 0 (S.X ω).T := by
    rw [S.graph]
    exact ⟨add_nonneg hτ hs, by unfold sky at he; linarith⟩
  have h := clipped_stokes hu (Z.adjusted_regular S τ) ht (by simp [adjusted])
    (fun _ hs t p he => Z.adjusted_tan S τ (t,p) hs (hm (t,p) hs he))
  have he (ω : Angle) :
      (∫ s in (0:ℝ)..max 0 (S.T (sky ω) - τ), Z.change S τ ω s) =
        ∫ s in (0:ℝ)..max 0 (S.T (sky ω) - τ), divZS (Z.adjusted S τ) s ω := by
    rw [intervalIntegral.integral_of_le (le_max_left _ _),
      intervalIntegral.integral_of_le (le_max_left _ _)]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs =>
      Z.change_div S τ ω hs.1.le (hm ω hs.1.le ((le_max_iff.mp hs.2).resolve_left hs.1.not_ge))
  dsimp only
  simp_rw [he]
  exact h

/-- Cancellation of both linear angular terms, including when the translated
break intersects the new starting cut. -/
theorem sky_cancellation (hτ : 0 ≤ τ) :
    Integrable (Z.skyTerm S τ) skyProb ∧ (∫ ω, Z.skyTerm S τ ω ∂skyProb) = 0 := by
  obtain ⟨i₀,h₀⟩ := Z.baseline_zero S τ
  obtain ⟨i₁,h₁⟩ := Z.change_zero S τ hτ
  exact ⟨i₀.add i₁, (integral_add i₀ i₁).trans (by rw [h₀,h₁,zero_add])⟩

end Test

end RN


end

end NullPenrose.ShearedFit
