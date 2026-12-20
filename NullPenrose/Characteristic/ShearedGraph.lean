module

public import NullPenrose.Characteristic.ShearedPressure

/-!
# Moving graph of the sheared coframe

The innermost optical map on the seam is the derivative of the
coframe, divided by the common radius. The difference of the two
connection fluxes and the change of null normalization both yield the
same shear correction.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

open Screen

namespace GraphCoframe

variable (G : GraphCoframe)

/-- Relative connection flux of the graph metric. -/
def Hg (x : V3) : V3 := (1 / G.R x) • G.dR x

def Kg (θ φ : ℝ) : ℝ := (1 - divS G.Hg θ φ) / G.R (nVec θ φ) ^ 2

def k2 (x : V3) : ℝ := G.k x ⬝ᵥ G.k x

/-- The shape operator on the inner side of the graph. -/
def shape (x v : V3) : V3 := (1 / G.R x) • tproj x (v + G.seam x v)

def bkk (x : V3) : ℝ := (G.k x ⬝ᵥ G.shape x (G.k x)) / G.R x ^ 2

lemma Hg_tan {x : V3} (hx : x ⬝ᵥ x = 1) : G.Hg x ⬝ᵥ x = 0 := by
  rw [Hg, smul_dotProduct, G.dR_tan hx, smul_zero]

lemma bkk_eq {x : V3} (hx : x ⬝ᵥ x = 1) :
    G.bkk x = (G.k2 x + G.k x ⬝ᵥ G.seam x (G.k x)) / G.R x ^ 3 := by
  rw [bkk, shape, dotProduct_smul, dotProduct_comm (G.k _), tproj_dot_tan (G.k_tan hx),
    dotProduct_comm, dotProduct_add, k2, smul_eq_mul]
  ring

lemma shape_eq (ω : ℝ × ℝ) (i j : Fin 2) :
    let x := nVec ω.1 ω.2
    G.shape x (G.Uhat ω j) ⬝ᵥ G.Uhat ω i =
      ((1 : M2) - jump (G.ray ω)) i j / G.R x := by
  dsimp only
  rw [shape, smul_dotProduct, tproj_dot_tan (tangent (G.basis ω) i), add_dotProduct,
    Matrix.sub_apply, G.jump_seam, smul_eq_mul]
  unfold Uhat
  rw [ehat_dot, Matrix.one_apply]
  simp only [eq_comm (a := j) (b := i), sub_neg_eq_add]
  ring

lemma gb_graph (θ φ : ℝ) :
    sin θ * ((G.T (nVec θ φ) + G.u (nVec θ φ)) ^ 2 * G.Kg θ φ) =
      sin θ - (bFθ' G.Hg θ φ + bFφ' G.Hg θ φ) := by
  rw [← G.R_eq, Kg, mul_div_cancel₀ _ (pow_ne_zero _ (G.R_pos _).ne'),
    bF_sum, G.Hg_tan (nVec_unit θ φ)]
  ring

end GraphCoframe

namespace Smooth

variable {G : GraphCoframe} {F : Fields} (h : Smooth G.T G.u G.D F)
include h

lemma R_C1 : ContDiff ℝ 1 G.R := h.R_C2.of_le (by norm_num)
lemma k_C1 : ContDiff ℝ 1 G.k := contDiff_tgrad h.time
lemma du_C1 : ContDiff ℝ 1 G.du := contDiff_tgrad h.delay
lemma dR_C1 : ContDiff ℝ 1 G.dR := h.k_C1.add h.du_C1
lemma seam_C1 : ContDiff ℝ 1 G.seam :=
  (h.coframe.of_le (by norm_num) : ContDiff ℝ 1 _).comp (G.hT.prodMk contDiff_id)

lemma Hg_C1 : ContDiff ℝ 1 G.Hg :=
  (contDiff_const.div h.R_C1 (fun _ => (G.R_pos _).ne')).smul h.dR_C1

lemma k2_C1 : ContDiff ℝ 1 G.k2 := contDiff_dot h.k_C1 h.k_C1

lemma bkk_C1 : ContDiff ℝ 1 G.bkk :=
  (contDiff_dot h.k_C1 ((contDiff_const.div h.R_C1 (fun _ => (G.R_pos _).ne')).smul
    (contDiff_tproj contDiff_id (h.k_C1.add (h.seam_C1.clm_apply h.k_C1))))).div
      (h.R_C1.pow 2) (fun _ => pow_ne_zero _ (G.R_pos _).ne')

lemma Hg_eq (θ φ : ℝ) :
    G.Hg (nVec θ φ) = tgrad (fun x => Real.log (G.R x)) (nVec θ φ) := by
  have hg := tgrad_congr_S2 h.R_C1 (G.hT.add G.hu) G.R_eq θ φ
  rw [tgrad_add G.hT G.hu] at hg
  have he := tgrad_exp (h.R_C1.log (fun _ => (G.R_pos _).ne'))
  simp only [exp_log (G.R_pos _)] at he
  rw [he] at hg
  dsimp only at hg
  rw [GraphCoframe.Hg, GraphCoframe.dR, GraphCoframe.k, GraphCoframe.du, ← hg,
    smul_smul, one_div, inv_mul_cancel₀ (G.R_pos _).ne', one_smul]

lemma Kg_eq (θ φ : ℝ) : G.Kg θ φ =
    (1 - lapS (fun x => Real.log (G.R x)) θ φ) / G.R (nVec θ φ) ^ 2 := by
  have hc := h.R_C2.log (fun _ => (G.R_pos _).ne')
  rw [GraphCoframe.Kg, lapS_div hc, divS_congr_S2 h.Hg_C1 (contDiff_tgrad hc) h.Hg_eq]

lemma Kg_cont : C2 G.Kg :=
  (continuous_const.sub (continuous_divS h.Hg_C1)).div
    ((h.R_C1.continuous.comp continuous_nVec).pow 2) fun _ => pow_ne_zero _ (G.R_pos _).ne'

/-- The wedge of the time differential with the graph connection jump. -/
theorem dGamma (θ φ : ℝ) :
    let x := nVec θ φ
    G.k x ⬝ᵥ (G.Hg x - G.H (G.T x, x)) =
      G.R x ^ 2 * (2 * G.k2 x / G.R x ^ 3 - G.bkk x) := by
  dsimp only
  have hx := nVec_unit θ φ
  have hr := G.R_pos (nVec θ φ)
  rw [dotProduct_comm, sub_dotProduct, h.H_seam θ φ (G.k_tan hx), GraphCoframe.Hg,
    smul_dotProduct, GraphCoframe.dR, add_dotProduct, smul_eq_mul,
    G.bkk_eq hx, GraphCoframe.k2]
  field_simp
  ring

end Smooth

namespace FittedMomentumCone

variable (K : FittedMomentumCone)

def wk (x : V3) : ℝ := (K.k x ⬝ᵥ K.fields.W (K.T x) x) / K.R x ^ 2

def Z (x : V3) : V3 :=
  tproj x (K.fields.Wout (K.T x) x) + (1 / K.R x) • K.du x

lemma Z_tan {x : V3} (hx : x ⬝ᵥ x = 1) : K.Z x ⬝ᵥ x = 0 := by
  rw [Z, add_dotProduct, tproj_tangent hx, smul_dotProduct, K.du_tan hx, smul_zero, add_zero]

/-- The graph expansion after replacing the fixed-level Laplacian by
the Laplacian of the graph metric. -/
def pg (ν θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  K.levelP ν (K.T x) θ φ +
    (lapS K.T θ φ + 2 * K.R x ^ 2 * K.wk x - K.k2 x / K.R x) / K.R x ^ 2

theorem graph_pressure (ν θ φ : ℝ) :
    let x := nVec θ φ
    (K.T x + K.u x)^2 * K.pg ν θ φ =
      (K.T x + K.u x)^2 * K.levelP ν (K.T x) θ φ + lapS K.T θ φ +
      2 * (K.T x + K.u x)^2 * K.wk x - K.k2 x / (K.T x + K.u x) := by
  dsimp only [pg]
  rw [← K.R_eq]
  field_simp [(K.R_pos _).ne']
  ring

theorem torsion_graph (θ φ : ℝ) :
    let x := nVec θ φ
    K.R x ^ 2 * (K.wk x - K.bkk x) =
      (K.Z x - K.Hg x) ⬝ᵥ K.k x := by
  dsimp only
  have hx := nVec_unit θ φ
  have hr := K.R_pos (nVec θ φ)
  have h := K.data.trace_tangent (θ, φ) (K.k_tan hx)
  dsimp only at h
  rw [sub_dotProduct] at h
  rw [K.bkk_eq hx, wk, GraphCoframe.k2, Z, GraphCoframe.Hg, GraphCoframe.dR, sub_dotProduct,
    add_dotProduct, smul_dotProduct, smul_dotProduct, add_dotProduct,
    tproj_dot_tan (K.k_tan hx), dotProduct_comm (K.k _) (K.fields.W _ _),
    smul_eq_mul, smul_eq_mul]
  field_simp
  linarith

variable {K} (h : Smooth K.T K.u K.D K.fields)
include h

lemma Z_C1 : ContDiff ℝ 1 K.Z :=
  (contDiff_tproj contDiff_id h.trace).add
    ((contDiff_const.div h.R_C1 (fun _ => (K.R_pos _).ne')).smul h.du_C1)

lemma wk_C1 : ContDiff ℝ 1 K.wk :=
  (contDiff_dot h.k_C1 (h.torsion.comp (K.hT.prodMk contDiff_id))).div
    (h.R_C1.pow 2) (fun _ => pow_ne_zero _ (K.R_pos _).ne')

lemma pg_cont (ν : ℝ) : C2 (K.pg ν) := by
  have hp : Continuous fun p : ℝ × ℝ => K.levelP ν (K.T (nVec p.1 p.2)) p.1 p.2 :=
    Continuous.comp (g := fun q : ℝ × ℝ × ℝ => K.levelP ν q.1 q.2.1 q.2.2)
      (f := fun p : ℝ × ℝ => (K.T (nVec p.1 p.2), p)) (levelP_cont h ν)
      ((K.hT.continuous.comp continuous_nVec).prodMk continuous_id)
  have ht := continuous_lapS h.time
  have hr := h.R_C1.continuous.comp continuous_nVec
  have hw := (wk_C1 h).continuous.comp continuous_nVec
  have hk := h.k2_C1.continuous.comp continuous_nVec
  exact hp.add (((ht.add ((continuous_const.mul (hr.pow 2)).mul hw)).sub
    (hk.div hr (fun _ => (K.R_pos _).ne'))).div (hr.pow 2)
      (fun _ => pow_ne_zero _ (K.R_pos _).ne'))

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
