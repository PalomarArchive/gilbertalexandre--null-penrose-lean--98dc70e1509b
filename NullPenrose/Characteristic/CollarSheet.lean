module

public import NullPenrose.Characteristic.CollarDominant

/-!
# Restriction of a Lorentz metric to its null cylinder

Only the metric functions, a moving cut, curvature inequalities and the
endpoint normalizations are input. The focusing, mixed momentum and
cross-focusing equations all follow from the geometric computations.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

namespace Fields

/-- Geometric hypotheses in the shear-free, zero-null-flux sector. -/
structure Physical (F : Fields) (ν : ℝ) (T : V3 → ℝ) : Prop where
  smooth : ContDiff ℝ 2 T
  positive : ∀ θ φ, 0 < T (nVec θ φ)
  marginal : ∀ θ φ, 0 ≤ F.expansion other 0 θ φ
  normalized : ∀ θ φ, F.expansion ell (T (nVec θ φ)) θ φ = 2 / F.cutRadius T (nVec θ φ)
  null : ∀ θ φ, ∀ s ∈ Ioo 0 (T (nVec θ φ)), F.RicLL s θ φ = 0
  dec : ∀ θ φ, ∀ s ∈ Icc 0 (T (nVec θ φ)), F.Dominant ν s θ φ

namespace Physical

variable {F : Fields} {ν : ℝ} {T : V3 → ℝ} (H : F.Physical ν T)
include H

lemma end_rate (θ φ : ℝ) :
    F.rho (graphPoint T (nVec θ φ)) = 1 / F.cutRadius T (nVec θ φ) := by
  have h := H.normalized θ φ
  rw [F.expansion_ell] at h
  unfold graphPoint
  rw [show (2:ℝ) / F.cutRadius T (nVec θ φ) = 2 * (1 / F.cutRadius T (nVec θ φ)) by ring] at h
  linarith

lemma slope (θ φ : ℝ) :
    F.cutRadius T (nVec θ φ) * F.rho (graphPoint T (nVec θ φ)) = 1 := by
  have hr : 0 < F.cutRadius T (nVec θ φ) := F.r_pos _
  rw [H.end_rate]
  field_simp

lemma focus (θ φ : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (T (nVec θ φ))) :
    HasDerivAt (fun t => F.r (t, nVec θ φ) * F.rho (t, nVec θ φ)) 0 s := by
  simpa only [H.null θ φ s hs, neg_zero, zero_mul, zero_div] using F.acceleration s θ φ

def sheet : SmoothBalanceSheet where
  ν := ν
  T := T
  hT := H.smooth
  hTpos := H.positive
  ℓ := F.L
  hℓ := F.hL
  W := F.W
  hW := F.hW1
  hWtan := fun s θ φ => F.tangent (s, nVec θ φ) (nVec_unit θ φ)
  e := F.energy ν
  he := F.energy_cont ν
  j _ := 0
  hj := fun _ _ _ => le_rfl
  p0 x := F.p (0, x)
  hp0 := F.hp.continuous.comp (continuous_const.prodMk continuous_id)
  focus := fun θ φ _ hs => by rw [neg_zero, zero_mul]; exact H.focus θ φ hs
  slope := H.slope

theorem momentum : H.sheet.Momentum := by
  intro θ φ s hs
  have h := F.mixedVector_zero (H.dec θ φ s ⟨hs.1.le, hs.2.le⟩) (H.null θ φ s hs)
  refine ⟨0, by simp, by simp [sheet], ?_⟩
  rw [← h]
  exact F.flux_deriv s (nVec θ φ)

theorem admissible : H.sheet.Admissible where
  noNull := fun _ _ _ _ => rfl
  momentum := H.momentum
  e_nonneg θ φ s hs := by
    change 0 ≤ F.energy ν (s, nVec θ φ)
    rw [F.energy_eq]
    exact (H.dec θ φ s hs).cross
  p_nonneg θ φ := by
    change 0 ≤ F.p (0, nVec θ φ)
    rw [← F.expansion_other]
    exact H.marginal θ φ

lemma density_deriv (s θ φ : ℝ) :
    HasDerivAt (fun t => F.q (t, nVec θ φ) * F.p (t, nVec θ φ))
      (H.sheet.crossI s θ φ) s := by
  have hd := (F.along_q s (nVec θ φ)).mul
    (hasDerivAt_ds (F.hp1.differentiable one_ne_zero) s (nVec θ φ))
  convert hd using 1
  have hu : H.sheet.lapL s θ φ = jdiv F.U s θ φ := by
    rw [H.sheet.lapL_eq, jdiv_slice F.U_C1, ← F.U_slice]
    rfl
  rw [SmoothBalanceSheet.crossI, SmoothBalanceSheet.Kq, SmoothBalanceSheet.divw,
    SmoothBalanceSheet.wq2, hu]
  change F.q (s, nVec θ φ) * (-((1 - jdiv F.U s θ φ) / F.q (s, nVec θ φ)) +
    jdiv F.W s θ φ / F.q (s, nVec θ φ) +
    (F.W (s, nVec θ φ) ⬝ᵥ F.W (s, nVec θ φ)) / F.q (s, nVec θ φ) +
    F.energy ν (s, nVec θ φ) - 3 * ν) = _
  rw [F.energy_eq, F.EinsteinLN_eq]
  field_simp [(F.q_pos _).ne']
  ring

/-- The pressure integrated by the abstract balance construction is the
expansion of the other null normal in the original metric. -/
theorem pressure (s θ φ : ℝ) : H.sheet.p s θ φ = F.p (s, nVec θ φ) := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => H.density_deriv t θ φ) ((H.sheet.C3_crossI.slice θ φ).intervalIntegrable 0 s)
  rw [SmoothBalanceSheet.p, SmoothBalanceSheet.rp2, hi]
  change (F.q (0, nVec θ φ) * F.p (0, nVec θ φ) + _) / F.q (s, nVec θ φ) = _
  rw [add_sub_cancel, mul_div_cancel_left₀ _ (F.q_pos _).ne']

lemma graph_flux (θ φ : ℝ) : H.sheet.Zamb (nVec θ φ) = F.cutZ T (nVec θ φ) := by
  let x := nVec θ φ
  have h := tgrad_add H.sheet.hT1 (H.sheet.hua.of_le (by norm_num))
  rw [show (fun x => H.sheet.T x + H.sheet.ua x) = H.sheet.R1a from funext H.sheet.T_add_ua,
    show H.sheet.R1a = fun y => exp (H.sheet.L1 y) from rfl, tgrad_exp (H.sheet.hL1.of_le (by norm_num))] at h
  have hd : F.cutRadius T x • tgrad (F.cutLog T) x =
      tgrad T x + tgrad H.sheet.ua x := congrFun h x
  have hu : tgrad H.sheet.ua x =
      F.cutRadius T x • tgrad (F.cutLog T) x - tgrad T x := by rw [hd]; abel
  rw [SmoothBalanceSheet.Zamb, cutZ, cutW, H.end_rate]
  change F.W (graphPoint T x) + (1 / F.cutRadius T x) • tgrad H.sheet.ua x = _
  have hr : 0 < F.cutRadius T x := F.r_pos _
  rw [hu, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hr.ne', one_smul]
  dsimp only [x]
  abel

lemma graph_pressure (θ φ : ℝ) :
    H.sheet.pg θ φ = F.cutExpansion T θ φ := by
  rw [SmoothBalanceSheet.pg, H.pressure, H.sheet.wk_tgrad, H.sheet.k2_tgrad,
    F.cutExpansion_eq H.smooth, H.end_rate]
  let x := nVec θ φ
  let z := graphPoint T x
  let d := tgrad T x
  let R := F.cutRadius T x
  change F.p z + (lapS T θ φ + 2 * R^2 * ((d ⬝ᵥ F.W z) / R^2) -
      (d ⬝ᵥ d) / R) / R^2 =
    F.p z + (lapS T θ φ + 2 * (d ⬝ᵥ F.W z) - 1 / R * (d ⬝ᵥ d)) / R^2
  have hr : 0 < R := F.r_pos _
  field_simp

theorem observation : H.sheet.toDatum.LHS = F.cutAspect ν H.smooth := by
  funext θ φ
  let x := nVec θ φ
  let R := H.sheet.T x + H.sheet.ua x
  change R ^ 3 * H.sheet.Kg θ φ + R ^ 2 * H.sheet.pg θ φ +
    R * divS H.sheet.Zamb θ φ + R * ‖H.sheet.Zf θ φ‖ ^ 2 / 3 + ν * R ^ 3 = _
  dsimp only [R, x, cutAspect]
  rw [H.sheet.T_add_ua, H.graph_pressure, H.sheet.Zf_sq, H.graph_flux, F.cutGauss_eq,
    divS_congr_S2 H.sheet.hZamb (F.cutZ_C1 H.smooth) H.graph_flux]
  rfl

end Physical
end Fields

end Collar

end

end NullPenrose.Characteristic
