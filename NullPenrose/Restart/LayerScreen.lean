module

public import NullPenrose.Restart.LayerSequence
public import NullPenrose.ShearedComplete.MaxwellMetricFlux

/-!
# The smooth layer as a raw metric on the original finite sheet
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Layer

/-- Round metric in ambient sky coordinates. -/
def roundTensor (f : ℝ → ℝ) (z : Base) := f z.1 • ContinuousLinearMap.id ℝ V3

theorem round_block (f : ℝ → ℝ) (η : Angle) (s : ℝ) :
    skyBlock (roundTensor f) η s = f s • (1 : M2) := by
  rw [skyBlock,roundTensor,block_smul,block_identity (axes_frame η)]

theorem round_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (roundTensor f) :=
  (hf.comp contDiff_fst).smul contDiff_const

theorem round_velocity {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    radial (roundTensor f) = roundTensor (deriv f) := by
  funext z
  rcases z with ⟨s,x⟩
  have hd := ((hf.differentiable (by simp) s).hasDerivAt).smul_const
    (ContinuousLinearMap.id ℝ V3)
  exact (radial_deriv ((round_smooth hf).differentiable (by simp) (s,x))).unique hd

theorem round_jet {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (η : Angle) (s : ℝ) :
    angularJet (roundTensor f) η s = 0 := by
  have hx : Angular.Split (sky η) (roundTensor f (s,sky η)) := by
    constructor
    · intro v hv
      simp [roundTensor,smul_dotProduct,dotProduct_comm (sky η) v,hv]
    · intro v hv
      simp [roundTensor,smul_dotProduct,hv]
  funext i
  rw [Angular.jet_raw ((round_smooth hf).of_le (by norm_num)) η s hx]
  ext j k
  simp [roundTensor,block]

namespace Parameters

variable (L : Parameters)

def size (s : ℝ) := L.positive s ^ 2

theorem size_pos (s : ℝ) : 0 < L.size s := sq_pos_of_pos (L.positive_pos s)

theorem size_smooth : ContDiff ℝ ∞ L.size := L.positive_smooth.pow 2

theorem size_deriv (s : ℝ) :
    deriv L.size s = 2 * L.positive s * deriv L.positive s := by
  unfold size
  simpa using (((L.positive_smooth.differentiable (by simp) s).hasDerivAt.fun_pow 2).deriv)

theorem size_second (s : ℝ) :
    deriv (deriv L.size) s =
      2 * (deriv L.positive s)^2 + 2 * L.positive s * deriv (deriv L.positive) s := by
  have hv := contDiff_infty_iff_deriv.mp L.positive_smooth
  have he := (((hv.1 s).hasDerivAt.const_mul 2).fun_mul
    (hv.2.differentiable (by simp) s).hasDerivAt).deriv
  rw [show deriv L.size = fun t => 2 * L.positive t * deriv L.positive t from
    funext L.size_deriv,he]
  ring

variable {T : ℝ}

def screen (ht : L.δ ≤ T) : ScreenMetric where
  T _ := T
  R _ := T + L.b
  q := roundTensor L.size
  time := contDiff_const
  size := contDiff_const
  smooth := (round_smooth L.size_smooth).of_le (by norm_num)
  hT _ _ := L.hδ.trans_le ht
  hR _ _ := add_pos (L.hδ.trans_le ht) (L.ha.trans_le L.hab)
  symmetric η s _ := by rw [round_block]; simp
  det_pos η s _ := by rw [round_block]; simpa using sq_pos_of_pos (L.size_pos s)
  tr_pos η s _ := by
    rw [round_block]
    simpa [Matrix.trace] using add_pos (L.size_pos s) (L.size_pos s)
  graph η := by rw [round_block,Parameters.size,L.positive_eq (L.hδ.le.trans ht),L.radius_outer ht]
  normalized η := by
    have hs := L.hδ.le.trans ht
    rw [round_velocity L.size_smooth,round_block,L.size_deriv,(L.positive_derivative hs).deriv,
      L.speed_outer ht,L.positive_eq hs,L.radius_outer ht]
    simp [Matrix.trace]
    ring


variable (ht : L.δ ≤ T)

theorem screen_block (η : Angle) (s : ℝ) :
    skyBlock (L.screen ht).q η s = L.size s • (1:M2) := round_block _ _ _

theorem screen_j (η : Angle) {s : ℝ} (hs : 0 ≤ s) :
    (L.screen ht).j η s = L.density s := by
  let f := L.size
  have hd := (contDiff_infty_iff_deriv.mp L.size_smooth).2
  have hp := L.positive_pos s
  rw [ScreenMetric.j,L.screen_block]
  change metricFocus _ (skyBlock (radial (roundTensor L.size)) η s)
    (skyBlock (radial (radial (roundTensor L.size))) η s) = _
  rw [round_velocity L.size_smooth,round_velocity hd,round_block,round_block,metricFocus,
    metricShape,metricShape,inverse_scalar _ (L.size_pos s).ne',L.size_deriv,L.size_second,
    L.positive_second hs]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_one,Fintype.card_fin,density,size]
  field_simp
  ring

theorem screen_jet (η : Angle) (s : ℝ) :
    angularJet (L.screen ht).q η s = 0 ∧ angularJet (radial (L.screen ht).q) η s = 0 := by
  refine ⟨round_jet L.size_smooth η s,?_⟩
  change angularJet (radial (roundTensor L.size)) η s = 0
  rw [round_velocity L.size_smooth]
  exact round_jet (contDiff_infty_iff_deriv.mp L.size_smooth).2 η s

theorem screen_mixed (η : Angle) (s : ℝ) :
    (L.screen ht).Jm 0 η s = 0 := by
  obtain ⟨hq,hv⟩ := L.screen_jet ht η s
  ext i
  simp [ScreenMetric.Jm,ScreenMetric.beta,ScreenMetric.dB,ScreenMetric.Γ,codazzi,
    covariantShape,shapeJet,leviCivita,hq,hv,radial,project,Matrix.mul_apply]


theorem screen_volume (s : ℝ) (η : Angle) :
    (L.screen ht).rawVolume (s,sky η) = L.size s := by
  rw [ScreenMetric.rawVolume,ScreenMetric.rawDet]
  change Real.sqrt (Screen.det (nVec η.1 η.2) (tangentPart (nVec η.1 η.2) _)) = _
  rw [det_block (axes_frame η)]
  change Real.sqrt (skyBlock (L.screen ht).q η s).det = _
  rw [L.screen_block]
  simpa using Real.sqrt_sq (L.size_pos s).le

theorem screen_root {s : ℝ} (hs : s ∈ Icc 0 T) (η : Angle) :
    skyBlock (L.screen ht).root η s = L.positive s • (1:M2) := by
  rw [ScreenMetric.root_block]
  exact root_affine (L.positive_pos s) (L.screen_block ht η s)
    ((L.screen ht).volume_sq η hs) ((L.screen ht).scale_sq η hs)
    ((L.screen ht).volume_pos _) ((L.screen ht).scale_pos _)

theorem root_flux_zero {s : ℝ} (hs : s ∈ Icc 0 T) (η : Angle) :
    (L.screen ht).rootFlux (s,sky η) = 0 := by
  let S := L.screen ht
  have hj := Angular.congr_cap (T := fun _ => s+1) («ω» := η)
    (S.root_C4.of_le (by norm_num)) ((round_smooth L.positive_smooth).of_le (by norm_num))
    continuous_const (fun q _ => (L.screen_root ht hs q).trans (round_block _ q s).symm)
    (lt_add_one s)
  rw [round_jet L.positive_smooth] at hj
  change S.rootFlux (s,nVec η.1 η.2) = _
  refine Angular.project_ext (axes_frame η) (Screen.flux_tan (nVec_dot_self _ _) _ _ _)
    (zero_dotProduct _) ?_
  rw [ScreenMetric.rootFlux,Angular.project_flux S.rootAdj_C2 η s,S.root_jet,hj]
  ext i
  fin_cases i <;> simp [project,Momentum.L,dotProduct]


theorem screen_gauss (s θ φ : ℝ) (hs : s ∈ Ioo 0 T) :
    (L.screen ht).intrinsicGauss s θ φ = 1 / L.size s := by
  let S := L.screen ht
  have hh := S.rawFlux_near (z := (s,nVec θ φ)) ⟨nVec_dot_self _ _,Ioo_subset_Icc_self hs⟩
  have hd : jdiv S.rootFlux s θ φ = 0 :=
    jdiv_zero_cap (T := fun _ => T) continuous_const S.rootFlux_C1 hs.2
      (fun u v _ => L.root_flux_zero ht (Ioo_subset_Icc_self hs) (u,v))
  have he : jdiv S.rawFlux s θ φ = jdiv S.rootFlux s θ φ := by
    rw [jdiv,jdiv,hh.fderiv_eq]
  rw [ScreenMetric.intrinsicGauss,he,hd,sub_zero]
  exact congrArg (fun t => 1/t) (L.screen_volume ht s (θ,φ))

def energy (Q : ℝ) (z : Base) := L.coulomb Q z.1 ^ 2

def trace (Q ν : ℝ) (z : Base) := -L.total Q ν z.1 / L.size z.1

theorem energy_smooth (Q : ℝ) : ContDiff ℝ ∞ (L.energy Q) :=
  ((L.coulomb_smooth Q).comp contDiff_fst).pow 2

theorem trace_smooth (Q ν : ℝ) : ContDiff ℝ ∞ (L.trace Q ν) :=
  ((L.total_smooth Q ν).neg.div L.size_smooth fun s => (L.size_pos s).ne').comp contDiff_fst

theorem initial_trace (Q ν : ℝ) (x : V3) : L.trace Q ν (0,x) = 0 := by
  simp [trace,total]


variable (Q ν : ℝ)

theorem screen_dom : (L.screen ht).Dominant 0 (L.energy Q) := by
  intro η s hs
  simp only [L.screen_mixed ht,L.screen_j ht η hs.1,Matrix.mulVec_zero,zero_dotProduct]
  exact ⟨L.density_nonneg hs.1,sq_nonneg _,mul_nonneg
    (mul_nonneg (by norm_num) (L.density_nonneg hs.1)) (sq_nonneg _)⟩

theorem zero_flux : (L.screen ht).rawJ 0 = 0 := by
  funext z
  simp [ScreenMetric.rawJ]

theorem screen_remaining (η : Angle) (s : ℝ) (hs : 0 ≤ s) :
    (L.screen ht).remaining 0 (L.energy Q) (L.field Q) η s := by
  have hz : project (axes η) 0 = 0 := by ext i; simp [project]
  simp only [ScreenMetric.remaining,L.screen_j ht η hs,L.screen_mixed ht,hz,
    Matrix.mulVec_zero,
    zero_dotProduct,smul_zero,sub_zero,energy,field]
  simp [L.density_nonneg hs]

theorem screen_closed : (L.screen ht).ClosedFields (L.field Q) := by
  intro η s _
  have hj : (L.screen ht).rawJ (L.field Q).t = 0 := L.zero_flux ht
  have hm : ScreenMetric.fieldFlux (L.field Q) = 0 := by
    funext z
    simp [ScreenMetric.fieldFlux,field]
  rw [hj,hm]
  simp only [jdiv,fderiv_zero,Pi.zero_apply,zero_apply,zero_dotProduct,zero_add]
  constructor
  · apply (hasDerivAt_const s Q).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [L.screen_volume]
      exact mul_div_cancel₀ _ (L.size_pos t).ne'
  · simpa [field] using hasDerivAt_const s (0:ℝ)

theorem screen_cross :
    (L.screen ht).Cross (L.screen ht).intrinsicGauss 0 (L.energy Q) (L.trace Q ν) ν := by
  intro s θ φ hs
  have hp := L.positive_pos s
  have h₁ (t : ℝ) :
      (L.screen ht).rawVolume (t,nVec θ φ) * L.trace Q ν (t,nVec θ φ) =
        -L.total Q ν t := by
    change (L.screen ht).rawVolume (t,sky (θ,φ)) * (-L.total Q ν t / L.size t) = _
    rw [L.screen_volume,mul_div_cancel₀ _ (L.size_pos t).ne']
  simp_rw [h₁]
  apply (L.total_derivative Q ν s).neg.congr_deriv
  rw [ScreenMetric.rawCross,L.screen_gauss ht s θ φ hs,L.zero_flux]
  have hv := L.screen_volume ht s (θ,φ)
  unfold sky at hv
  simp only [hv,jdiv,fderiv_zero,zero_apply,zero_dotProduct,
    zero_add,Pi.zero_apply,energy,coulomb,size,source]
  field_simp
  ring


theorem screen_charge (hq : 0 ≤ Q) : (L.screen ht).charge (L.field Q) = Q := by
  have hz : (L.screen ht).fluxMean (L.field Q).p = Q := by
    rw [ScreenMetric.fluxMean]
    simp_rw [L.screen_volume]
    have hh : ∀ η, L.size 0 * (L.field Q).p (0,sky η) = Q :=
      fun _ => mul_div_cancel₀ _ (L.size_pos 0).ne'
    simp [hh]
  have hm : (L.screen ht).fluxMean (L.field Q).b = 0 := by
    simp [ScreenMetric.fluxMean,field]
  rw [ScreenMetric.charge,hz,hm,zero_pow (by norm_num),add_zero,Real.sqrt_sq hq]

theorem screen_area : (L.screen ht).aC = L.a := by
  have hh : ∀ η, Real.sqrt (skyBlock (L.screen ht).q η 0).det = L.a ^ 2 := by
    intro η
    rw [L.screen_block]
    have ht' : L.size 0 = L.a^2 := by rw [size,L.positive_eq le_rfl,L.radius_zero]
    simp [ht',Real.sqrt_sq (sq_nonneg L.a)]
  simp [ScreenMetric.aC,hh,Real.sqrt_sq L.ha.le]

theorem screen_potential (θ φ : ℝ) :
    (L.screen ht).potential (L.field Q) (nVec θ φ) = Q ^ 2 / (T + L.b) := by
  let x := nVec θ φ
  have hh : (L.screen ht).rawVolume (T,x) = L.size T := L.screen_volume ht T (θ,φ)
  have he : (L.screen ht).fieldTrace (L.field Q).p ((L.screen ht).rawJ (L.field Q).t) x = Q := by
    rw [ScreenMetric.fieldTrace]
    change (L.screen ht).rawVolume (T,x) * (Q/L.size T) +
      fderiv ℝ (fun _ : V3 => T) x _ = _
    rw [hh,fderiv_const_apply,zero_apply,add_zero,mul_div_cancel₀ _ (L.size_pos T).ne']
  have hm : (L.screen ht).fieldTrace (L.field Q).b (ScreenMetric.fieldFlux (L.field Q)) x = 0 := by
    rw [ScreenMetric.fieldTrace]
    simp [field,screen]
  rw [ScreenMetric.potential,he,hm,zero_pow (by norm_num),add_zero]
  rfl


lemma laplace_constant (c θ φ : ℝ) : lapS (fun _ => c) θ φ = 0 := by
  have hg : grad (fun _ => c) = (0 : V3 → V3) := by ext x i; simp [grad]
  rw [lapS,hg]
  simp [divS]

lemma tgrad_constant (c : ℝ) (x : V3) : tgrad (fun _ => c) x = 0 := by
  have hg : grad (fun _ => c) = (0 : V3 → V3) := by ext y i; simp [grad]
  rw [tgrad,hg]
  simp [tproj]

theorem screen_Z : (L.screen ht).rawZ 0 = 0 := by
  funext x
  simp [ScreenMetric.rawZ,screen,tgrad_constant,tproj]

theorem screen_aspect (θ φ : ℝ) :
    (L.screen ht).chargedAspect 0 (L.trace Q ν) (L.field Q) ν θ φ = L.cutAspect Q ν T θ φ := by
  have hp := add_pos (L.hδ.trans_le ht) (L.ha.trans_le L.hab)
  rw [ScreenMetric.chargedAspect,L.screen_potential,L.cut_constant Q ν ht,
    ScreenMetric.rawMeasured,L.screen_Z]
  simp [ScreenMetric.rawKg,ScreenMetric.rawPg,screen,laplace_constant,tgrad_constant,divS,
    trace,L.beyond Q ν ht,size,L.positive_eq (L.hδ.le.trans ht),L.radius_outer ht]
  field_simp
  ring

end Parameters

end Layer

end RN


end

end NullPenrose.ShearedFit
