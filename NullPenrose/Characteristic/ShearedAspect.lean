module

public import NullPenrose.Characteristic.MovingFlux
public import NullPenrose.Characteristic.WeightedAspect

/-!
# Local divergence formula on a sheared cone

The exact remainder before taking a sky mean is the divergence of two
angular primitives and a single graph trace. This represents all five
integration-by-parts terms by a regular tangent field, also at the poles.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

open Screen NullPenrose.Potential NullPenrose.Schwarzschild

namespace FittedMomentumCone

variable (K : FittedMomentumCone)

def bulk (x : V3) : V3 :=
  Moving.primitive K.H K.T x + Moving.primitive (K.J K.torsion) K.T x

def boundary (x : V3) : V3 := K.R x • (K.Z x - K.Hg x) + K.k x

def residual (x : V3) : V3 := K.bulk x + K.boundary x

def traceW (x : V3) : V3 := tproj x (K.fields.Wout (K.T x) x)

lemma boundary_eq (x : V3) : K.boundary x = K.R x • K.traceW x := by
  rw [boundary, Z, GraphCoframe.Hg, GraphCoframe.dR, smul_sub, smul_add, smul_smul,
    smul_smul, mul_one_div, div_self (K.R_pos _).ne', one_smul, one_smul, traceW]
  abel

lemma ZHg_tan (x : V3) (hx : x ⬝ᵥ x = 1) : (K.Z x - K.Hg x) ⬝ᵥ x = 0 := by
  rw [sub_dotProduct, K.Z_tan hx, K.Hg_tan hx, sub_zero]

lemma boundary_tan (x : V3) (hx : x ⬝ᵥ x = 1) : K.boundary x ⬝ᵥ x = 0 := by
  rw [boundary_eq, smul_dotProduct, traceW, tproj_tangent hx, smul_zero]

variable {K} (h : Smooth K.T K.u K.D K.fields)

include h

lemma bulk_C1 : ContDiff ℝ 1 K.bulk :=
  (Moving.smooth h.H_C1 K.hT).add (Moving.smooth h.J_C1 K.hT)

lemma boundary_C1 : ContDiff ℝ 1 K.boundary :=
  (h.R_C1.smul ((Z_C1 h).sub h.Hg_C1)).add h.k_C1

lemma residual_C1 : ContDiff ℝ 1 K.residual := (bulk_C1 h).add (boundary_C1 h)

lemma bulk_tan (x : V3) (hx : x ⬝ᵥ x = 1) : K.bulk x ⬝ᵥ x = 0 := by
  obtain ⟨ω, _, rfl⟩ := exists_skyDomain_nVec hx
  rw [bulk, add_dotProduct,
    Moving.tangent h.H_C1 (K.hpos _ _).le (fun s _ => K.H_tangent s _ _),
    Moving.tangent (V := K.J K.torsion) h.J_C1 (K.hpos _ _).le
      (fun s _ => K.J_tangent _ s _ _), add_zero]

lemma residual_tan (x : V3) (hx : x ⬝ᵥ x = 1) : K.residual x ⬝ᵥ x = 0 := by
  rw [residual, add_dotProduct, bulk_tan h _ hx, K.boundary_tan _ hx, add_zero]

lemma boundary_div (θ φ : ℝ) :
    let x := nVec θ φ
    divS K.boundary θ φ = K.R x * (divS K.Z θ φ - divS K.Hg θ φ) +
      K.dR x ⬝ᵥ (K.Z x - K.Hg x) + lapS K.T θ φ := by
  have hg := tgrad_congr_S2 h.R_C1 (K.hT.add K.hu) K.R_eq θ φ
  rw [tgrad_add K.hT K.hu] at hg
  have hz := (Z_C1 h).sub h.Hg_C1
  unfold boundary
  rw [divS_add (B := fun x => K.R x • (K.Z x - K.Hg x)) (h.R_C1.smul hz) h.k_C1, divS_scale h.R_C1 hz K.ZHg_tan,
    divS_sub (Z_C1 h) h.Hg_C1, hg, lapS_div h.time]
  rfl

lemma Xk_eq (ν θ φ : ℝ) :
    (datum h ν).Xk θ φ = K.T (nVec θ φ) -
      ∫ s in (0:ℝ)..K.T (nVec θ φ), jdiv K.H s θ φ := by
  have hc := (continuous_jdiv h.H_C1).slice θ φ
  change (∫ s in (0:ℝ)..K.T (nVec θ φ), K.rad s θ φ ^ 2 * K.gauss s θ φ) = _
  simp_rw [GraphCoframe.rad, GraphCoframe.gauss, K.r_sq, mul_div_cancel₀ _ (K.q_pos _).ne']
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

lemma Yw_eq (ν θ φ : ℝ) :
    (datum h ν).Yw θ φ =
      ∫ s in (0:ℝ)..K.T (nVec θ φ), jdiv (K.J K.torsion) s θ φ := by
  change (∫ s in (0:ℝ)..K.T (nVec θ φ), K.rad s θ φ ^ 2 *
    K.divergence K.torsion s θ φ) = _
  simp_rw [GraphCoframe.rad, GraphCoframe.divergence, K.r_sq, mul_div_cancel₀ _ (K.q_pos _).ne']

lemma bulk_div (ν θ φ : ℝ) :
    let x := nVec θ φ
    divS K.bulk θ φ = K.T x - (datum h ν).Xk θ φ + (datum h ν).Yw θ φ +
      K.k x ⬝ᵥ K.Hg x - 2 * K.k2 x / K.R x +
      K.R x ^ 2 * (K.bkk x + K.wk x) := by
  dsimp only
  have hj := K.J_seam K.torsion θ φ (K.k_tan (nVec_unit θ φ))
  have hd := h.dGamma θ φ
  dsimp only at hj hd
  rw [dotProduct_sub] at hd
  unfold bulk
  rw [divS_add (Moving.smooth h.H_C1 K.hT)
    (Moving.smooth (V := K.J K.torsion) h.J_C1 K.hT),
    Moving.divergence h.H_C1 K.hT, Moving.divergence (V := K.J K.torsion) h.J_C1 K.hT,
    Xk_eq h, Yw_eq h]
  change _ + (tgrad K.T _ ⬝ᵥ K.H _) + (_ + (K.k _ ⬝ᵥ K.J _ _)) = _
  rw [dotProduct_comm (K.k _) (K.J _ _), hj, dotProduct_comm (K.torsion _)]
  have hr := K.R_pos (nVec θ φ)
  simp only [wk, GraphCoframe.k, torsion] at hd ⊢
  field_simp at hd ⊢
  linarith

omit h in
lemma seam_pairing (K : FittedMomentumCone) (θ φ : ℝ) :
    let x := nVec θ φ
    K.k x ⬝ᵥ K.Hg x + K.dR x ⬝ᵥ (K.Z x - K.Hg x) =
      K.R x ^ 2 * (K.wk x - K.bkk x) + (K.k2 x - K.du x ⬝ᵥ K.du x) / K.R x +
        K.Z x ⬝ᵥ K.du x := by
  dsimp only
  rw [K.torsion_graph θ φ, GraphCoframe.Hg, GraphCoframe.dR, GraphCoframe.k2]
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (K.k _) (K.Z _),
    dotProduct_comm (K.du _) (K.Z _), dotProduct_comm (K.du _) (K.k _)]
  ring

lemma residual_div (ν θ φ : ℝ) :
    let x := nVec θ φ
    divS K.residual θ φ = K.T x - (datum h ν).Xk θ φ + (datum h ν).Yw θ φ +
      2 * K.R x ^ 2 * K.wk x - K.k2 x / K.R x - (K.du x ⬝ᵥ K.du x) / K.R x +
      K.Z x ⬝ᵥ K.du x + K.R x * (divS K.Z θ φ - divS K.Hg θ φ) + lapS K.T θ φ := by
  dsimp only
  unfold residual
  rw [divS_add (bulk_C1 h) (boundary_C1 h), bulk_div h ν, boundary_div h]
  linear_combination K.seam_pairing θ φ

lemma volume_eq (ν θ φ : ℝ) :
    (datum h ν).COS θ φ = K.R (nVec θ φ) ^ 3 - 3 * (datum h ν).Qr θ φ := by
  rw [K.R_eq]
  exact (FiniteInequality.cosmological_identity (r := fun s => K.rad s θ φ)
    (((datum h ν).C3_r2.slice θ φ).intervalIntegrable _ _)).symm

lemma price_eq (ν θ φ : ℝ) :
    let x := nVec θ φ
    (datum h ν).RHS θ φ = K.u x + K.rad 0 θ φ ^ 2 * K.p x + (datum h ν).Wf θ φ +
      ((K.du x ⬝ᵥ K.du x) / K.R x - K.Z x ⬝ᵥ K.du x +
        K.R x * (K.Z x ⬝ᵥ K.Z x) / 3) := by
  have hx := nVec_unit θ φ
  dsimp only
  rw [BalanceDatum.RHS, ← K.levelP_zero ν θ φ, K.R_eq,
    ← polar_square (K.du_tan hx), ← polar_square (K.Z_tan hx),
    ← polar_inner _ (K.du_tan hx)]
  rfl

omit h in
lemma measured_level (K : FittedMomentumCone) (ν θ φ : ℝ) :
    let x := nVec θ φ
    K.measured ν θ φ =
      K.R x * (1 - divS K.Hg θ φ) + K.R x ^ 2 * K.levelP ν (K.T x) θ φ +
      lapS K.T θ φ + 2 * K.R x ^ 2 * K.wk x - K.k2 x / K.R x +
      K.R x * divS K.Z θ φ + K.R x * (K.Z x ⬝ᵥ K.Z x) / 3 + ν * K.R x ^ 3 := by
  have hr := K.R_pos (nVec θ φ)
  have hp := K.graph_pressure ν θ φ
  dsimp only at hp
  rw [← K.R_eq] at hp
  dsimp only [measured]
  rw [hp, GraphCoframe.Kg]
  field_simp
  ring

lemma level_cross (ν θ φ : ℝ) :
    let x := nVec θ φ
    K.R x ^ 2 * K.levelP ν (K.T x) θ φ - K.rad 0 θ φ ^ 2 * K.p x =
      -(datum h ν).Xk θ φ + (datum h ν).Yw θ φ + (datum h ν).Wf θ φ -
        3 * ν * (datum h ν).Qr θ φ := by
  dsimp only
  rw [K.R_eq, ← K.levelP_zero ν θ φ]
  exact (datum h ν).cross_int θ φ

/-- The observer density equals the generator cost plus a single
divergence on the round sky. This holds pointwise, including the poles. -/
theorem measured_decomposition (ν θ φ : ℝ) :
    K.measured ν θ φ = (datum h ν).RHS θ φ + ν * (datum h ν).COS θ φ +
      divS K.residual θ φ := by
  rw [K.measured_level, price_eq h, volume_eq h, residual_div h ν]
  linear_combination level_cross h ν θ φ + K.R_eq θ φ

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
