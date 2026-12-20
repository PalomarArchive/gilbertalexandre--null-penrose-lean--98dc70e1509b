module

public import NullPenrose.Characteristic.ExactResolution
public import NullPenrose.Characteristic.RoundAspect

/-!
# Realizing the angular resolution on a charged cylinder

The first cut is the graph of u, the last section has constant area radius.
The shifted parameter is affine and zero on the first cut. A smooth positive
extension below that cut defines the ambient functions used to take derivatives.
-/

@[expose] public section
set_option autoImplicit false
namespace NullPenrose.Characteristic.ChargedResolution
noncomputable section
open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.Characteristic.ZonalCaps


structure Cuts where
  ν : ℝ
  R : ℝ
  u : V3 → ℝ
  G : V3 → ℝ
  hu : ContDiff ℝ 2 u
  hG : Continuous G
  ρ : ℝ
  hρ : 0 < ρ
  inside : ∀ θ φ, ρ / 2 < u (nVec θ φ) ∧ u (nVec θ φ) < R

namespace Cuts
variable (C : Cuts)

lemma u_pos (θ φ : ℝ) : 0 < C.u (nVec θ φ) :=
  (half_pos C.hρ).trans (C.inside θ φ).1

lemma below : C.ρ / 2 < C.R := (C.inside 0 0).1.trans (C.inside 0 0).2

lemma R_pos : 0 < C.R := (half_pos C.hρ).trans C.below

def L (p : ℝ × V3) := Real.log (C.ρ * Fid ((p.1 + C.u p.2) / C.ρ))

lemma smooth_L : ContDiff ℝ 2 C.L :=
  (contDiff_const.mul
    (contDiff_Fid.comp ((contDiff_fst.add (C.hu.comp contDiff_snd)).div_const C.ρ))).log
    (fun _ => (mul_pos C.hρ (Fid_pos _)).ne')

lemma L_eq {t : ℝ} {x : V3} (h : C.ρ / 2 < t + C.u x) :
    C.L (t, x) = Real.log (t + C.u x) := by
  rw [L, Fid_eq ((le_div_iff₀ C.hρ).mpr (by dsimp only; linarith)), mul_div_cancel₀ _ C.hρ.ne']

lemma rad_eq {t : ℝ} {x : V3} (h : C.ρ / 2 < t + C.u x) :
    exp (C.L (t, x)) = t + C.u x := by
  rw [C.L_eq h, exp_log ((half_pos C.hρ).trans h)]

lemma rdot {t : ℝ} {x : V3} (h : C.ρ / 2 < t + C.u x) :
    exp (C.L (t, x)) * ds C.L (t, x) = 1 := by
  have hp := ((half_pos C.hρ).trans h).ne'
  have he : (fun s => C.L (s, x)) =ᶠ[𝓝 t] fun s => Real.log (s + C.u x) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
      (lt_mem_nhds h)] with s hs
    exact C.L_eq hs
  have hd := hasDerivAt_ds (C.smooth_L.differentiable (by norm_num)) t x
  have ht := ((hasDerivAt_id' t).add_const (C.u x)).log hp
  rw [C.rad_eq h, hd.unique (ht.congr_of_eventuallyEq he)]
  field_simp

def W (p : ℝ × V3) : V3 :=
  exp (-2 * C.L p) • ((-(p.1 + C.u p.2)) • tgrad C.u p.2)

lemma smooth_W : ContDiff ℝ 1 C.W :=
  (contDiff_exp.comp (contDiff_const.mul (C.smooth_L.of_le (by norm_num)))).smul
    ((contDiff_fst.add ((C.hu.of_le (by norm_num)).comp contDiff_snd)).neg.smul
      ((contDiff_tgrad C.hu).comp contDiff_snd))

def P (p : ℝ × V3) : ℝ := C.G p.2 / exp (C.L p) ^ 2

lemma cont_P : Continuous C.P :=
  (C.hG.comp continuous_snd).div ((continuous_exp.comp C.smooth_L.continuous).pow 2)
    (fun _ => pow_ne_zero _ (exp_pos _).ne')

lemma P_flux (p : ℝ × V3) : exp (C.L p) ^ 2 * C.P p = C.G p.2 :=
  mul_div_cancel₀ _ (pow_ne_zero _ (exp_pos _).ne')

def sheet : ChargedSheet where
  ν := C.ν
  T x := C.R - C.u x
  hT := contDiff_const.sub C.hu
  hTpos θ φ := sub_pos.mpr (C.inside θ φ).2
  ℓ := C.L
  hℓ := C.smooth_L
  W := C.W
  hW := C.smooth_W
  hWtan s θ φ := by
    simp only [W, smul_dotProduct, tgrad, tproj_tangent (nVec_unit θ φ), smul_zero]
  e p := C.P p ^ 2
  he := C.cont_P.pow 2
  j _ := 0
  hj _ _ _ := le_rfl
  p0 _ := 0
  hp0 := continuous_const
  focus θ φ s hs := by
    have hconst : (fun s => exp (C.L (s, nVec θ φ)) * ds C.L (s, nVec θ φ)) =ᶠ[𝓝 s]
        fun _ => (1 : ℝ) := by
      filter_upwards [eventually_gt_nhds hs.1] with t ht
      exact C.rdot (by linarith [(C.inside θ φ).1])
    simpa using (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hconst
  slope θ φ := C.rdot (by rw [sub_add_cancel]; exact C.below)
  P := C.P
  B _ := 0
  hP := C.cont_P
  hB := continuous_const
  gaussE θ φ s _ := by
    simp_rw [C.P_flux]
    exact hasDerivAt_const _ _
  gaussB _ _ _ _ := by simp; exact hasDerivAt_const _ _
  energy _ _ _ _ := by simp
  hp0nn _ _ := le_rfl

lemma noNull : C.sheet.NoNullFlux := fun _ _ _ _ => rfl

lemma rad_end (x : V3) : exp (C.L (C.R - C.u x, x)) = C.R := by
  rw [C.rad_eq (by rw [sub_add_cancel]; exact C.below), sub_add_cancel]

lemma R1 : C.sheet.R1a = fun _ => C.R := funext C.rad_end

lemma ua : C.sheet.ua = C.u := by
  funext x
  change exp (C.L (C.R - C.u x, x)) - (C.R - C.u x) = C.u x
  rw [C.rad_end, sub_sub_cancel]

lemma flux (t : ℝ) (x : V3) :
    C.sheet.flux t x = (-(t + C.u x)) • tgrad C.u x := by
  change exp (C.L (t, x)) ^ 2 • C.W (t, x) = _
  rw [W, smul_smul, sq, ← Real.exp_add, ← Real.exp_add,
    show C.L (t, x) + C.L (t, x) + -2 * C.L (t, x) = 0 by ring, Real.exp_zero, one_smul]

lemma momentum : C.sheet.Momentum := by
  intro θ φ s hs
  refine ⟨0, zero_dotProduct _, ?_, ?_⟩
  · change (0 : V3) ⬝ᵥ 0 ≤ 4 * 0 * _ * _
    simp
  · rw [add_zero, C.sheet.grad_rate C.noNull θ φ hs, C.ua]
    simp_rw [C.flux]
    simpa using (((hasDerivAt_id' s).add_const (C.u (nVec θ φ))).neg.smul_const
      (tgrad C.u (nVec θ φ)))

lemma Z : C.sheet.Zamb = fun _ => 0 := by
  funext x
  rw [SmoothBalanceSheet.Zamb, C.R1, C.ua]
  change C.W (C.R - C.u x, x) + (1 / C.R) • tgrad C.u x = 0
  have h := C.flux (C.R - C.u x) x
  change exp (C.L (C.R - C.u x, x)) ^ 2 • C.W (C.R - C.u x, x) = _ at h
  rw [C.rad_end, sub_add_cancel] at h
  apply (smul_right_injective _ (pow_ne_zero 2 C.R_pos.ne'))
  dsimp only
  rw [smul_add, h, smul_smul, smul_zero, ← add_smul]
  rw [show -C.R + C.R ^ 2 * (1 / C.R) = 0 by field_simp [C.R_pos.ne']; ring, zero_smul]

lemma transported : C.sheet.transported = fun _ => 0 := by
  funext x
  rw [SmoothBalanceSheet.transported, C.Z, smul_zero]

lemma electric_end (x : V3) : C.sheet.P (C.sheet.T x, x) = C.G x / C.R ^ 2 := by
  change C.G x / exp (C.L (C.R - C.u x, x)) ^ 2 = _
  rw [C.rad_end]

lemma area : C.sheet.aC = Real.sqrt (smean fun x => C.u x ^ 2) := by
  rw [← C.sheet.aCirc_eq C.noNull, Theorem12Fit.RoundDatum.aCirc]
  simp only [SmoothBalanceSheet.roundData, C.ua, smean]

lemma matter (θ φ : ℝ) :
    C.sheet.matter θ φ = C.G (nVec θ φ) ^ 2 * (1 / C.u (nVec θ φ) - 1 / C.R) := by
  let x := nVec θ φ
  have hi := (((C.sheet.C3_r.slice θ φ).pow 2).mul (C.sheet.C3_ee.slice θ φ)).intervalIntegrable
    (μ := volume) 0 (C.sheet.T x)
  have hd : ∀ t ∈ uIcc 0 (C.sheet.T x), HasDerivAt (fun s => -(C.G x ^ 2) / (s + C.u x))
      (C.sheet.r t θ φ ^ 2 * C.sheet.ee t θ φ) t := by
    intro t ht
    rw [uIcc_of_le (C.sheet.hTpos θ φ).le] at ht
    have h₀ : C.ρ / 2 < t + C.u x := lt_add_of_nonneg_of_lt ht.1 (C.inside θ φ).1
    have hp := ((half_pos C.hρ).trans h₀).ne'
    change HasDerivAt _ (exp (C.L (t, x)) ^ 2 * (C.G x / exp (C.L (t, x)) ^ 2) ^ 2) t
    rw [C.rad_eq h₀]
    convert (hasDerivAt_const t (-(C.G x ^ 2))).div
      ((hasDerivAt_id' t).add_const (C.u x)) hp using 1
    field_simp
    ring
  rw [SmoothBalanceSheet.matter, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  change -(C.G x ^ 2) / (C.R - C.u x + C.u x) - -(C.G x ^ 2) / (0 + C.u x) = _
  rw [sub_add_cancel, zero_add]
  dsimp only [x]
  ring

lemma aspect (θ φ : ℝ) :
    C.sheet.D.LHS θ φ = chDensity C.ν C.R C.u C.G θ φ := by
  rw [ChargedSheet.D, C.sheet.aspect_eq_primitive C.noNull C.momentum,
    SmoothBalanceSheet.excess, C.matter, SmoothBalanceSheet.primitive, C.ua, C.transported]
  change roundPrimitive C.ν _ _ _ _ _ - _ + (_ * (0 : ℝ) + _) = _
  simp [roundPrimitive, chDensity, divS]
  ring

lemma graph_K (θ φ : ℝ) : C.sheet.Kg θ φ = 1 / C.R ^ 2 := by
  have h : C.sheet.L1 = fun _ => Real.log C.R := by
    funext x
    change C.L (C.R - C.u x, x) = _
    rw [C.L_eq (by rw [sub_add_cancel]; exact C.below), sub_add_cancel]
  have hg : grad (fun _ => Real.log C.R) = fun _ => 0 := by
    funext x i
    simp [grad]
  simp [SmoothBalanceSheet.Kg, h, C.R1, lapS, divS, hg]

lemma readout (θ φ : ℝ) :
    C.R + C.R ^ 2 * C.sheet.pg θ φ + C.ν * C.R ^ 3 =
    chDensity C.ν C.R C.u C.G θ φ := by
  rw [← C.aspect, BalanceDatum.LHS]
  have hr : C.sheet.D.R1 θ φ = C.R := (C.sheet.T_add_ua _).trans (congrFun C.R1 _)
  have hz : C.sheet.D.divZ θ φ = 0 := by
    change divS C.sheet.Zamb θ φ = _
    simp [C.Z, divS]
  have hv : ‖C.sheet.D.Z θ φ‖ ^ 2 = 0 := by
    change ‖C.sheet.Zf θ φ‖ ^ 2 = 0
    rw [C.sheet.Zf_sq, C.Z, zero_dotProduct]
  simp only [hr, hz, hv, mul_zero, zero_div, add_zero]
  change _ = C.R ^ 3 * C.sheet.Kg θ φ + C.R ^ 2 * C.sheet.pg θ φ + C.ν * C.R ^ 3
  rw [C.graph_K]
  field_simp [C.R_pos.ne']

/-- Compactness supplies a uniform positive scale for the extension. -/
lemma of_smooth {u G : V3 → ℝ} {R : ℝ} (ν : ℝ) (hu : ContDiff ℝ 2 u) (hG : Continuous G)
    (hi : ∀ x, x ⬝ᵥ x = 1 → 0 < u x ∧ u x < R) :
    ∃ C : Cuts, C.ν = ν ∧ C.R = R ∧ C.u = u ∧ C.G = G := by
  obtain ⟨z, hz, -⟩ := ShearedComplete.exists_skyDomain_nVec (nVec_unit 0 0)
  obtain ⟨y, _, hmin⟩ := isCompact_skyDomain.exists_isMinOn ⟨z, hz⟩
    (hu.continuous.comp continuous_nVec).continuousOn
  have hp := (hi _ (nVec_unit y.1 y.2)).1
  refine ⟨⟨ν, R, u, G, hu, hG, _, hp, fun θ φ => ⟨?_, (hi _ (nVec_unit θ φ)).2⟩⟩,
    rfl, rfl, rfl, rfl⟩
  obtain ⟨a, ha, he⟩ := ShearedComplete.exists_skyDomain_nVec (nVec_unit θ φ)
  rw [← he]
  exact (half_lt_self hp).trans_le (hmin ha)

end Cuts
end
end NullPenrose.Characteristic.ChargedResolution
