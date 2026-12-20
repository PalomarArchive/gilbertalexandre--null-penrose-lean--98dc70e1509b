module

public import NullPenrose.Characteristic.RoundTail

/-!
# Measured finite-cut bounds on shear-free generators

The moving-cut balance and the round comparison now use the same connection and
the same radii. Under the physical constraints with `j = 0`, no assumption on the
angular fit, sky integral, appended current or comparison energy remains.
The equality statement in a fixed sky is pointwise up to both cuts.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Potential.Unconditional NullPenrose.ChargedPenrose

/-- A continuous nonnegative density of zero mass vanishes up to the endpoints. -/
lemma interval_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ s ∈ Icc 0 T, 0 ≤ f s) (hi : ∫ s in (0 : ℝ)..T, f s = 0) :
    ∀ s ∈ Icc 0 T, f s = 0 := by
  have ha : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => hn s ⟨hs.1.le, hs.2⟩
  have he := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le ha
    (hf.intervalIntegrable _ _)).mp hi
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at he
  exact fun _ hs => Measure.eqOn_Icc_of_ae_eq volume hT.ne he hf.continuousOn continuousOn_const hs

/-- Pointwise rigidity for a continuous nonnegative integrand on the whole sky. -/
lemma sky_zero {f : ℝ → ℝ → ℝ} (hf : C2 f) (hn : ∀ θ φ, 0 ≤ f θ φ)
    (hi : ∫ ω, f ω.1 ω.2 ∂skyProb = 0) : ∀ ω ∈ skyDomain, f ω.1 ω.2 = 0 :=
  eqOn_skyDomain_of_ae hf.continuousOn
    ((integral_eq_zero_iff_of_nonneg (f := fun ω : ℝ × ℝ => f ω.1 ω.2)
      (fun ω => hn ω.1 ω.2) (int_C2 hf)).mp hi)

namespace SmoothBalanceSheet

variable (S : SmoothBalanceSheet)

/-- The physically admissible class needed below. Focusing, transversality and
terminal slope are already part of `SmoothBalanceSheet`. -/
structure Admissible : Prop where
  noNull : S.NoNullFlux
  momentum : S.Momentum
  e_nonneg : ∀ θ φ, ∀ s ∈ Icc 0 (S.T (nVec θ φ)), 0 ≤ S.ee s θ φ
  p_nonneg : ∀ θ φ, 0 ≤ S.p0 (nVec θ φ)

lemma aC_pos : 0 < S.aC :=
  Real.sqrt_pos.mpr (integral_pos_sky (fun ω => pow_pos (S.r_pos 0 ω.1 ω.2) 2)
    (int_C2 (F := fun θ φ => S.r 0 θ φ ^ 2) (S.C2_ri.fun_pow 2)))

lemma p_initial (θ φ : ℝ) : S.p 0 θ φ = S.p0 (nVec θ φ) := by
  simp only [p, rp2, intervalIntegral.integral_same, add_zero]
  field_simp [S.r_ne _ _ _]

/-- The initial expansion and the actual accumulated matter energy. -/
def excess (θ φ : ℝ) : ℝ := S.r 0 θ φ ^ 2 * S.p0 (nVec θ φ) + S.matter θ φ

lemma C2_excess : C2 S.excess :=
  ((S.C2_ri.fun_pow 2).fun_mul (C2_comp S.hp0)).fun_add S.C2_matter

lemma matter_nonneg (h : S.Admissible) (θ φ : ℝ) : 0 ≤ S.matter θ φ :=
  intervalIntegral.integral_nonneg (S.hTpos θ φ).le fun s hs =>
    mul_nonneg (sq_nonneg _) (h.e_nonneg θ φ s hs)

lemma excess_nonneg (h : S.Admissible) (θ φ : ℝ) : 0 ≤ S.excess θ φ :=
  add_nonneg (mul_nonneg (sq_nonneg _) (h.p_nonneg θ φ)) (S.matter_nonneg h θ φ)

lemma excess_zero (h : S.Admissible) (θ φ : ℝ) (hz : S.excess θ φ = 0) :
    S.p0 (nVec θ φ) = 0 ∧ ∀ s ∈ Icc 0 (S.T (nVec θ φ)), S.ee s θ φ = 0 := by
  have hr := mul_nonneg (sq_nonneg (S.r 0 θ φ)) (h.p_nonneg θ φ)
  have hm := S.matter_nonneg h θ φ
  rw [excess] at hz
  have h₁ : S.r 0 θ φ ^ 2 * S.p0 (nVec θ φ) = 0 := by linarith
  have h₂ : S.matter θ φ = 0 := by linarith
  refine ⟨(mul_eq_zero.mp h₁).resolve_left (pow_ne_zero 2 (S.r_ne _ _ _)), fun s hs => ?_⟩
  have he := interval_zero (S.hTpos θ φ)
    (((S.C3_r.slice θ φ).fun_pow 2).fun_mul (S.C3_ee.slice θ φ))
    (fun t ht => mul_nonneg (sq_nonneg _) (h.e_nonneg θ φ t ht)) h₂ s hs
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 (S.r_ne _ _ _))

lemma RHS_eq (hj : S.NoNullFlux) (hm : S.Momentum) (θ φ : ℝ) :
    S.toDatum.RHS θ φ = S.ua (nVec θ φ) + S.currentPrice θ φ + S.excess θ φ := by
  rw [BalanceDatum.RHS, S.currentPrice_eq hj hm, excess]
  rw [show S.toDatum.p 0 θ φ = S.p0 (nVec θ φ) from S.p_initial θ φ,
    show S.toDatum.u θ φ = S.ua (nVec θ φ) from rfl,
    show S.toDatum.r 0 θ φ = S.r 0 θ φ from rfl]
  ring

lemma volDef_zero (hj : S.NoNullFlux) : S.volDef = 0 := by
  have he : ∀ θ φ, (∫ s in (0 : ℝ)..S.T (nVec θ φ),
      ((s + S.ua (nVec θ φ)) ^ 2 - S.r s θ φ ^ 2)) = 0 := by
    intro θ φ
    have hz := intervalIntegral.integral_congr_Ioo_of_le (S.hTpos θ φ).le
      (f := fun s => (s + S.ua (nVec θ φ)) ^ 2 - S.r s θ φ ^ 2)
      (g := fun _ => (0 : ℝ)) (μ := volume) (fun t ht => by
        dsimp only
        rw [S.r_eq_add hj θ φ ⟨ht.1.le, ht.2.le⟩, sub_self])
    simpa using hz
  simp [volDef, he]

/-- The actual observation splits into a round comparison, the pressure and
matter costs, and a cosmological term. No free energy variable occurs. -/
theorem observed_eq (hj : S.NoNullFlux) (hm : S.Momentum) :
    S.toDatum.En2 = S.roundData.flatE2 + (∫ ω, S.excess ω.1 ω.2 ∂skyProb) +
      S.ν * (∫ ω, S.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb) := by
  have iU : Integrable (fun ω => S.ua (nVec ω.1 ω.2)) skyProb := int_C2 S.toDatum.huc
  rw [S.balance, S.cosmo_split, S.volDef_zero hj, add_zero, Estar2_int, S.flatE2_eq,
    ← integral_add (iU.fun_add (int_C2 (S.C2_currentPrice hj hm)))
      (int_C2 S.C2_excess)]
  exact congrArg (fun a => a + S.ν * (∫ ω, S.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb))
    (integral_congr_ae (Eventually.of_forall fun ω => S.RHS_eq hj hm ω.1 ω.2))

lemma price_lower (hj : S.NoNullFlux) : S.aC ≤ S.roundData.flatE2 := by
  rw [← S.aCirc_eq hj]
  exact round_penrose_unconditional S.roundData S.hua

/-- The finite-cut energy bound for every admissible shear-free cylinder with
`j = 0`, any moving observation cut and arbitrary nonnegative matter energy. -/
theorem energy_ge (h : S.Admissible) (hν : 0 ≤ S.ν) :
    FiniteInequality.mν S.ν S.aC ≤ S.toDatum.En2 / 2 := by
  rw [S.observed_eq h.noNull h.momentum, FiniteInequality.mν]
  exact div_le_div_of_nonneg_right (add_le_add
    (le_add_of_le_of_nonneg (S.price_lower h.noNull)
      (integral_nonneg fun ω => S.excess_nonneg h ω.1 ω.2))
    (mul_le_mul_of_nonneg_left S.cube_gap hν)) (by norm_num)

/-- The fields in the Schwarzschild equality class, stated on the whole sphere
and the full closed cylinder. The last cut need not have constant affine time. -/
def Radial : Prop :=
  ∀ θ φ, S.ua (nVec θ φ) = S.aC ∧ S.p0 (nVec θ φ) = 0 ∧
    ∀ s ∈ Icc 0 (S.T (nVec θ φ)),
      S.r s θ φ = s + S.aC ∧ S.W (s, nVec θ φ) = 0 ∧ S.ee s θ φ = 0

lemma equality_fields (h : S.Admissible) (hν : 0 ≤ S.ν)
    (he : S.toDatum.En2 / 2 = FiniteInequality.mν S.ν S.aC) :
    S.roundData.flatE2 = S.roundData.aCirc ∧ (∫ ω, S.excess ω.1 ω.2 ∂skyProb) = 0 := by
  rw [S.observed_eq h.noNull h.momentum, FiniteInequality.mν] at he
  have hX : 0 ≤ ∫ ω, S.excess ω.1 ω.2 ∂skyProb :=
    integral_nonneg fun ω => S.excess_nonneg h ω.1 ω.2
  have hU := S.price_lower h.noNull
  have hV := mul_le_mul_of_nonneg_left S.cube_gap hν
  rw [S.aCirc_eq h.noNull]
  constructor <;> linarith

theorem radial_of_energy_eq (h : S.Admissible) (hν : 0 ≤ S.ν)
    (he : S.toDatum.En2 / 2 = FiniteInequality.mν S.ν S.aC) : S.Radial := by
  obtain ⟨hflat, hX⟩ := S.equality_fields h hν he
  obtain ⟨hu, _, _, hw⟩ := (round_penrose_unconditional_iff S.roundData S.hua).mp hflat
  rw [S.aCirc_eq h.noNull] at hu
  have hz := sky_zero S.C2_excess (S.excess_nonneg h) hX
  intro θ φ
  obtain ⟨ω, hω, hωx⟩ := exists_skyDomain_nVec (nVec_unit θ φ)
  have hux : S.ua (nVec θ φ) = S.aC := hu (θ, φ)
  obtain ⟨hp, hm⟩ := S.excess_zero h ω.1 ω.2 (hz ω hω)
  rw [hωx] at hp
  refine ⟨hux, hp, fun s hs => ⟨(S.r_eq_add h.noNull θ φ hs).trans (by rw [hux]), ?_, ?_⟩⟩
  · have hs' : s ∈ Icc 0 (S.T (nVec ω.1 ω.2)) := by rw [hωx]; exact hs
    have heq := (S.flatW_eq_level h.noNull h.momentum ω hs').symm.trans (hw ω hω s)
    rwa [hωx] at heq
  · unfold ee at *
    rw [hωx] at hm
    exact hm s hs

theorem energy_eq_of_radial (h : S.Admissible) (hr : S.Radial) :
    S.toDatum.En2 / 2 = FiniteInequality.mν S.ν S.aC := by
  have hu : ∀ θ φ, S.ua (nVec θ φ) = S.aC := fun θ φ => (hr θ φ).1
  have hg : ∀ θ φ, tgrad S.ua (nVec θ φ) = 0 := by
    intro θ φ
    rw [tgrad_congr_S2 (g := fun _ => S.aC) (S.hua.of_le (by norm_num)) contDiff_const hu]
    have hd : grad (fun _ => S.aC) (nVec θ φ) = 0 := by ext i; simp [grad]
    simp [tgrad, hd, tproj]
  have hz : ∀ θ φ, S.Zamb (nVec θ φ) = 0 := by
    intro θ φ
    rw [Zamb, hg, (hr θ φ).2.2 _ ⟨(S.hTpos θ φ).le, le_rfl⟩ |>.2.1, smul_zero, add_zero]
  have hc : ∀ θ φ, S.currentPrice θ φ = 0 := by
    intro θ φ
    rw [currentPrice_closed]
    simp [transported, hz, hg]
  have hX : ∀ θ φ, S.excess θ φ = 0 := by
    intro θ φ
    have hm : S.matter θ φ = 0 := by
      have hz' := intervalIntegral.integral_congr_Ioo_of_le (S.hTpos θ φ).le
        (f := fun s => S.r s θ φ ^ 2 * S.ee s θ φ)
        (g := fun _ => (0 : ℝ)) (μ := volume) (fun s hs => by
          dsimp only
          rw [((hr θ φ).2.2 s ⟨hs.1.le, hs.2.le⟩).2.2, mul_zero])
      simpa [matter] using hz'
    rw [excess, (hr θ φ).2.1, hm, mul_zero, add_zero]
  rw [S.observed_eq h.noNull h.momentum, S.flatE2_eq, FiniteInequality.mν]
  simp [hu, hc, hX]

/-- Theorem 1 in a specified sky, including rigidity of the matter and
connection fields. -/
theorem energy_eq_iff (h : S.Admissible) (hν : 0 ≤ S.ν) :
    S.toDatum.En2 / 2 = FiniteInequality.mν S.ν S.aC ↔ S.Radial :=
  ⟨S.radial_of_energy_eq h hν, S.energy_eq_of_radial h⟩

end SmoothBalanceSheet

namespace ChargedSheet

variable (X : ChargedSheet)

/-- The extra flux left after subtracting the normal Maxwell energy is
nonnegative on every generator. -/
lemma matter_ge_coulomb (θ φ : ℝ) : X.cq θ φ * X.Iinv θ φ ≤ X.matter θ φ := by
  rw [Iinv, ← intervalIntegral.integral_const_mul, SmoothBalanceSheet.matter]
  refine intervalIntegral.integral_mono_on (X.hTpos θ φ).le
    (((X.C3_rinv.slice θ φ).intervalIntegrable _ _).const_mul _)
    ((((X.C3_r.slice θ φ).fun_pow 2).fun_mul (X.C3_ee.slice θ φ)).intervalIntegrable _ _)
    (fun s hs => ?_)
  rw [mul_one_div, div_le_iff₀ (pow_pos (X.r_pos s θ φ) 2)]
  refine (X.cq_le θ φ hs).trans_eq ?_
  unfold SmoothBalanceSheet.ee
  ring

lemma XN_ge_current (hj : X.NoNullFlux) (hm : X.Momentum) (θ φ : ℝ) :
    X.currentPrice θ φ ≤ X.XN θ φ := by
  rw [XN, tailc, X.currentPrice_eq hj hm]
  exact add_le_add_left (sub_le_sub_left (X.matter_ge_coulomb θ φ) _) _

/-- The remaining comparison in `flatprice` and `thm_charge_coordinate` is a
conclusion for every sheet with zero null flux, including `Q < a∘`. -/
theorem remaining_fit (hj : X.NoNullFlux) (hm : X.Momentum) :
    X.aC ≤ X.U1 + X.XNbar := by
  rw [U1, XNbar, ← integral_add X.iU (int_C2 X.C2_XN)]
  refine (X.current_comparison hj).trans ?_
  exact integral_mono (X.iU.add (int_C2 (X.C2_currentPrice hj hm)))
    (X.iU.add (int_C2 X.C2_XN)) fun ω => add_le_add le_rfl (X.XN_ge_current hj hm ω.1 ω.2)

theorem flatprice_of_momentum (hj : X.NoNullFlux) (hm : X.Momentum) {ϑ : ℝ}
    (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1) :
    (1 - ϑ ^ 2) * X.aC + 2 * ϑ * X.Qc ≤ X.Estar2ch - X.ri2p0 :=
  X.flatprice (X.remaining_fit hj hm) h0 h1

/-- Theorem 17's energy inequality with no `hfit` hypothesis. -/
theorem energy_ge (hj : X.NoNullFlux) (hm : X.Momentum) (hν : 0 ≤ X.ν) :
    mCharged X.ν X.Qc X.aC ≤ X.Ech :=
  X.thm_charge_coordinate hν (X.remaining_fit hj hm)

end ChargedSheet

theorem movingSheet_admissible : movingSheet.Admissible :=
  ⟨movingSheet_noNull, movingSheet_momentum, fun _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩

theorem movingSheet_strict :
    FiniteInequality.mν movingSheet.ν movingSheet.aC < movingSheet.toDatum.En2 / 2 := by
  refine lt_of_le_of_ne (movingSheet.energy_ge movingSheet_admissible zero_le_one) (fun he => ?_)
  have hr := (movingSheet.energy_eq_iff movingSheet_admissible zero_le_one).mp he.symm
  exact wW_ne ((hr (π / 2) 0).2.2 0 ⟨le_rfl, (movingSheet.hTpos _ _).le⟩).2.1

theorem chargedMoving_remaining_fit :
    chargedMoving.aC ≤ chargedMoving.U1 + chargedMoving.XNbar :=
  chargedMoving.remaining_fit (fun _ _ _ _ => rfl) chargedMoving_momentum

end

end NullPenrose.Characteristic
