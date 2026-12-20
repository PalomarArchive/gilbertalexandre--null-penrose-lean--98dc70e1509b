module

public import NullPenrose.Characteristic.RoundDivergence

/-!
# Pointwise balance of the measured mass aspect

No sky integrals are taken in this calculation. A radial primitive for all
the connection and curvature terms yields a pointwise formula for the last
cut on an arbitrary moving graph. The remaining divergence term is essential
for the spatial components of the observed four-vector.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

/-- The primitive with angular quantities held fixed. -/
def roundPrimitive (ν D G H A r : ℝ) : ℝ :=
  r + ν * r ^ 3 + (D + G) / r - 2 * H / r ^ 2 + A / (3 * r ^ 3)

lemma roundPrimitive_deriv (ν D G H A : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (roundPrimitive ν D G H A)
      (1 + 3 * ν * r ^ 2 - (D + G) / r ^ 2 + 4 * H / r ^ 3 - A / r ^ 4) r := by
  have h := hasDerivAt_id' r
  have h₁ := h.add ((h.pow 3).const_mul ν)
  have h₂ := h₁.add ((hasDerivAt_const r (D + G)).div h hr.ne')
  have h₃ := h₂.sub ((hasDerivAt_const r (2 * H)).div (h.pow 2) (pow_ne_zero _ hr.ne'))
  have h₄ := h₃.add ((hasDerivAt_const r A).div ((h.pow 3).const_mul 3)
    (show (3 : ℝ) * r ^ 3 ≠ 0 by positivity))
  convert h₄ using 1
  · rfl
  norm_num [Pi.pow_apply]
  field_simp
  ring

lemma cross_cancel {r ν e K L D : ℝ} (hr : 0 < r) {G A W : V3}
    (ha : A = r ^ 2 • W + r • G)
    (hd : D = r ^ 2 * (K + L) + 2 / r * (G ⬝ᵥ A)) :
    r ^ 2 * (-((1 - L) / r ^ 2) + K / r ^ 2 + W ⬝ᵥ W / r ^ 2 + e - 3 * ν) +
      (1 + 3 * ν * r ^ 2 - (D + G ⬝ᵥ G) / r ^ 2 + 4 * (G ⬝ᵥ A) / r ^ 3 -
        A ⬝ᵥ A / r ^ 4) = r ^ 2 * e := by
  rw [hd, ha]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm W G]
  field_simp
  ring

namespace SmoothBalanceSheet

variable (S : SmoothBalanceSheet)

/-- The angular coefficients of this primitive are fixed by the terminal
geometry and the transport law. -/
def primitive (θ φ : ℝ) : ℝ → ℝ :=
  let x := nVec θ φ
  let G := tgrad S.ua x
  let A := S.transported x
  roundPrimitive S.ν (divS S.transported θ φ) (G ⬝ᵥ G) (G ⬝ᵥ A) (A ⬝ᵥ A)

lemma primitive_cont (θ φ : ℝ) : Continuous fun s => S.primitive θ φ (S.r s θ φ) := by
  have h := S.C3_r.slice θ φ
  have hn := fun s => S.r_ne s θ φ
  unfold primitive roundPrimitive
  exact (((h.add (continuous_const.mul (h.pow 3))).add
    (continuous_const.div h hn)).sub (continuous_const.div (h.pow 2)
      (fun s => pow_ne_zero _ (hn s)))).add (continuous_const.div
        (continuous_const.mul (h.pow 3)) (fun s => mul_ne_zero (by norm_num)
          (pow_ne_zero _ (hn s))))

lemma cross_hasDerivAt (hj : S.NoNullFlux) (hm : S.Momentum) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Ioo 0 (S.T (nVec θ φ))) :
    HasDerivAt (fun t => S.r t θ φ ^ 2 * S.p t θ φ + S.primitive θ φ (S.r t θ φ))
      (S.r s θ φ ^ 2 * S.ee s θ φ) s := by
  have h := S.hasDerivAt_r s (nVec θ φ)
  rw [S.rdot_eq_one hj θ φ ⟨hs.1.le, hs.2.le⟩] at h
  have ha := S.conserved hj hm θ φ ⟨hs.1.le, hs.2.le⟩
  rw [← S.r_eq_add hj θ φ ⟨hs.1.le, hs.2.le⟩] at ha
  have hc := cross_cancel (ν := S.ν) (e := S.ee s θ φ) (S.r_pos s θ φ) (W := S.W (s, nVec θ φ))
    (A := S.transported (nVec θ φ)) ha.symm (S.divA_level hj hm θ φ hs.1.le hs.2)
  rw [← hc]
  apply (S.hcross θ φ s).add
  have hd := (roundPrimitive_deriv S.ν (divS S.transported θ φ)
    (tgrad S.ua (nVec θ φ) ⬝ᵥ tgrad S.ua (nVec θ φ))
    (tgrad S.ua (nVec θ φ) ⬝ᵥ S.transported (nVec θ φ))
    (S.transported (nVec θ φ) ⬝ᵥ S.transported (nVec θ φ)) (S.r_pos s θ φ)).comp s h
  rw [mul_one] at hd
  exact hd

/-- Integrated cross-focusing, pointwise on every generator up to its moving
endpoint. The expansion on intermediate levels is recovered as well. -/
theorem cross_level (hj : S.NoNullFlux) (hm : S.Momentum) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec θ φ))) :
    S.r s θ φ ^ 2 * S.p s θ φ + S.primitive θ φ (S.r s θ φ) =
      S.r 0 θ φ ^ 2 * S.p0 (nVec θ φ) + S.primitive θ φ (S.ua (nVec θ φ)) +
        ∫ t in (0 : ℝ)..s, S.r t θ φ ^ 2 * S.ee t θ φ := by
  let m := fun t => S.r t θ φ ^ 2 * S.ee t θ φ
  have hc : Continuous m := ((S.C3_r.slice θ φ).fun_pow 2).fun_mul (S.C3_ee.slice θ φ)
  let F := fun t => S.r t θ φ ^ 2 * S.p t θ φ + S.primitive θ φ (S.r t θ φ) -
    ∫ u in (0 : ℝ)..t, m u
  have hM (t : ℝ) : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, m u) (m t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hF : Continuous F :=
    ((((S.C3_r.slice θ φ).pow 2).mul (S.C3_p.slice θ φ)).add (S.primitive_cont θ φ)).sub
      (continuous_iff_continuousAt.mpr fun t => (hM t).continuousAt)
  have hd : ∀ t ∈ Ioo 0 (S.T (nVec θ φ)), HasDerivAt F 0 t := by
    intro t ht
    have hx := (S.cross_hasDerivAt hj hm θ φ ht).sub (hM t)
    exact (sub_self (m t)) ▸ (show HasDerivAt F (m t - m t) t from hx)
  have he := const_on_Icc hF hd hs
  simp only [F, intervalIntegral.integral_same, sub_zero, S.p_initial] at he
  rw [← S.ri_eq_ua hj]
  exact sub_eq_iff_eq_add.mp he

lemma tgrad_R (x : V3) : tgrad S.R1a x = tgrad S.T x + tgrad S.ua x := by
  have h := tgrad_add S.hT1 (S.hua.of_le (by norm_num))
  rw [funext S.T_add_ua] at h
  exact congrFun h x

lemma lap_R (θ φ : ℝ) :
    lapS S.R1a θ φ = lapS S.T θ φ + lapS S.ua θ φ := by
  have h := lapS_add S.hT S.hua θ φ
  rw [funext S.T_add_ua] at h
  exact h

lemma lap_L (θ φ : ℝ) :
    let x := nVec θ φ
    S.R1a x * lapS S.L1 θ φ = lapS S.R1a θ φ -
      (tgrad S.R1a x ⬝ᵥ tgrad S.R1a x) / S.R1a x := by
  dsimp only
  unfold R1a
  rw [lapS_exp S.hL1, tgrad_exp (S.hL1.of_le (by norm_num)),
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma wk_tgrad (θ φ : ℝ) :
    let x := nVec θ φ
    S.wk θ φ = (tgrad S.T x ⬝ᵥ S.W (S.T x, x)) / S.R1a x ^ 2 := by
  dsimp only
  rw [(frameS θ φ).dot_eq, wk, tgrad_dot_eθ, tgrad_dot_eφ, S.hWtan, mul_zero, add_zero]

lemma k2_tgrad (θ φ : ℝ) :
    S.k2 θ φ = tgrad S.T (nVec θ φ) ⬝ᵥ tgrad S.T (nVec θ φ) := by
  rw [S.k2_eq, (frameS θ φ).dot_eq, tgrad_dot_eθ, tgrad_dot_eφ, tgrad_tan _ _ (nVec_unit _ _)]
  ring

lemma Zf_sq (θ φ : ℝ) : ‖S.Zf θ φ‖ ^ 2 = S.Zamb (nVec θ φ) ⬝ᵥ S.Zamb (nVec θ φ) := by
  rw [(frameS θ φ).dot_eq, Zf, norm_sq_mkE2, S.Zamb_tan]
  ring

lemma Kg_tgrad (θ φ : ℝ) :
    let x := nVec θ φ
    S.R1a x ^ 3 * S.Kg θ φ = S.R1a x - (lapS S.T θ φ + lapS S.ua θ φ) +
      (tgrad S.R1a x ⬝ᵥ tgrad S.R1a x) / S.R1a x := by
  dsimp only
  rw [← S.lap_R]
  have h : S.R1a (nVec θ φ) ^ 3 * S.Kg θ φ =
      S.R1a (nVec θ φ) - S.R1a (nVec θ φ) * lapS S.L1 θ φ := by
    rw [Kg]
    field_simp [S.R1a_ne _]
  rw [h, S.lap_L]
  ring

lemma graph_cancel {R : ℝ} (hr : 0 < R) (L U p dZ ν : ℝ) (T G W Z : V3)
    (hz : Z = W + (1 / R) • G) :
    R - (L + U) + ((T + G) ⬝ᵥ (T + G)) / R +
      R ^ 2 * (p + (L + 2 * R ^ 2 * ((T ⬝ᵥ W) / R ^ 2) - (T ⬝ᵥ T) / R) / R ^ 2) +
      R * dZ + R * (Z ⬝ᵥ Z) / 3 + ν * R ^ 3 =
    R ^ 2 * p +
      roundPrimitive ν (R ^ 2 * dZ + 2 * R * ((T + G) ⬝ᵥ Z))
        (G ⬝ᵥ G) (G ⬝ᵥ (R ^ 2 • Z)) ((R ^ 2 • Z) ⬝ᵥ (R ^ 2 • Z)) R - U := by
  rw [roundPrimitive, hz]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm G T, dotProduct_comm W G]
  field_simp
  ring

/-- The graph corrections are exactly those required by the radial primitive. -/
lemma graph_primitive (θ φ : ℝ) :
    let x := nVec θ φ
    S.toDatum.LHS θ φ =
      S.R1a x ^ 2 * S.p (S.T x) θ φ + S.primitive θ φ (S.R1a x) - lapS S.ua θ φ := by
  let x := nVec θ φ
  change (S.T x + S.ua x) ^ 3 * S.Kg θ φ + (S.T x + S.ua x) ^ 2 * S.pg θ φ +
    (S.T x + S.ua x) * divS S.Zamb θ φ + (S.T x + S.ua x) * ‖S.Zf θ φ‖ ^ 2 / 3 +
    S.ν * (S.T x + S.ua x) ^ 3 = _
  rw [S.T_add_ua]
  dsimp only [x, primitive]
  rw [S.Kg_tgrad, pg, lapT, S.wk_tgrad, S.k2_tgrad, S.Zf_sq, S.divA_graph, S.tgrad_R]
  exact graph_cancel (S.R1a_pos _) _ _ _ _ _ _ _ _ _ rfl

/-- What is observed on an arbitrary finite cut, before averaging on the sky. -/
theorem aspect_eq_primitive (hj : S.NoNullFlux) (hm : S.Momentum) (θ φ : ℝ) :
    S.toDatum.LHS θ φ = S.primitive θ φ (S.ua (nVec θ φ)) - lapS S.ua θ φ +
      S.excess θ φ := by
  have h := S.cross_level hj hm θ φ ⟨(S.hTpos θ φ).le, le_rfl⟩
  rw [S.r_T] at h
  rw [S.graph_primitive, h, excess, matter]
  ring

lemma initial_cancel {u : ℝ} (hu : 0 < u) (ν D L : ℝ) (G W A : V3)
    (ha : A = u ^ 2 • W + u • G) :
    roundPrimitive ν (u ^ 2 * D + 2 * u * (G ⬝ᵥ W) + (u * L + G ⬝ᵥ G))
      (G ⬝ᵥ G) (G ⬝ᵥ A) (A ⬝ᵥ A) u - L =
    u + ν * u ^ 3 + u * D + u / 3 * ((W + (1 / u) • G) ⬝ᵥ (W + (1 / u) • G)) := by
  rw [roundPrimitive, ha]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm W G]
  field_simp
  ring

/-- The observation as a function of the initial radius, initial connection,
matter integral and initial expansion. This includes the dipole. -/
theorem aspect_eq (hj : S.NoNullFlux) (hm : S.Momentum) (θ φ : ℝ) :
    let x := nVec θ φ
    let B := S.W (0, x) + (1 / S.ua x) • tgrad S.ua x
    S.toDatum.LHS θ φ = S.ua x + S.ν * S.ua x ^ 3 + S.ua x * jdiv S.W 0 θ φ +
      S.ua x / 3 * (B ⬝ᵥ B) + S.excess θ φ := by
  dsimp only
  rw [S.aspect_eq_primitive hj hm]
  congr 1
  dsimp only [primitive]
  rw [S.divA_initial hj hm]
  exact initial_cancel (S.ua_pos θ φ) _ _ _ _ _ _ (S.transported_initial hj hm θ φ)

end SmoothBalanceSheet

end

end NullPenrose.Characteristic
