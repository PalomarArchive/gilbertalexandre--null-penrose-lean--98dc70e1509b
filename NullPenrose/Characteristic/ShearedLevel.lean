module

public import NullPenrose.Characteristic.ShearedArea

/-!
# Intrinsic level fields of the sheared cone

In the round-sky gauge, the Cartan equation gives the curvature
density as one minus the round divergence of the relative connection
flux. The level divergence and kinetic energy use the same metric
Hodge star.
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

/-- Interior-product representative of the relative connection. -/
def H (z : Base) : V3 := flux z.2 (G.C z) (G.q z) (columns G.C z)

/-- Interior-product representative of the Hodge dual of a one-form. -/
def J (w : Base → V3) (z : Base) : V3 := star z.2 (G.C z) (G.q z) (w z)

def rad (s θ φ : ℝ) : ℝ := G.r (s, nVec θ φ)

def gauss (s θ φ : ℝ) : ℝ := (1 - jdiv G.H s θ φ) / G.q (s, nVec θ φ)

def divergence (w : Base → V3) (s θ φ : ℝ) : ℝ :=
  jdiv (G.J w) s θ φ / G.q (s, nVec θ φ)

def square (w : Base → V3) (s θ φ : ℝ) : ℝ :=
  let z := (s, nVec θ φ)
  (G.J w z ⬝ᵥ w z) / G.q z

lemma H_tangent (s θ φ : ℝ) : G.H (s, nVec θ φ) ⬝ᵥ nVec θ φ = 0 :=
  flux_tan (nVec_unit θ φ) _ _ _

lemma J_tangent (w : Base → V3) (s θ φ : ℝ) :
    G.J w (s, nVec θ φ) ⬝ᵥ nVec θ φ = 0 := star_tan (nVec_unit θ φ) _ _ _

lemma q_frame (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    G.q (s, nVec ω.1 ω.2) = (frame (G.ray ω) s).det := by
  rw [G.q_eq ω hs, frame_det, Dt_eq, (G.ray ω).X.r_sq hs.1]

lemma represented (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    Represents (G.Uhat ω) (nVec ω.1 ω.2) (G.C (s, nVec ω.1 ω.2)) (frame (G.ray ω) s) :=
  G.realize ω _ hs

lemma basis (ω : ℝ × ℝ) : Frame (G.Uhat ω 0) (G.Uhat ω 1) (nVec ω.1 ω.2) :=
  hat_frame _ _ _

theorem hodge (w : Base → V3) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    iota (G.Uhat ω) (G.J w (s, nVec ω.1 ω.2)) =
      NullConstraints.starC (frame (G.ray ω) s) (project (G.Uhat ω) (w (s, nVec ω.1 ω.2))) := by
  rw [J, G.q_frame ω hs]
  exact star_eq (G.basis ω) (G.represented ω hs) _

lemma gb (s θ φ : ℝ) :
    sin θ * (G.rad s θ φ ^ 2 * G.gauss s θ φ) =
      sin θ - (jfθ' G.H s θ φ + jfφ' G.H s θ φ) := by
  rw [jflux_sum, G.H_tangent, rad, G.r_sq, gauss, mul_div_cancel₀ _ (G.q_pos _).ne']
  ring

lemma div (w : Base → V3) (s θ φ : ℝ) :
    sin θ * (G.rad s θ φ ^ 2 * G.divergence w s θ φ) =
      jfθ' (G.J w) s θ φ + jfφ' (G.J w) s θ φ := by
  rw [jflux_sum, G.J_tangent, rad, G.r_sq, divergence, mul_div_cancel₀ _ (G.q_pos _).ne']
  ring

lemma kinetic (F : Fields) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    G.rad s ω.1 ω.2 ^ 2 * G.square (Function.uncurry F.W) s ω.1 ω.2 =
      Momentum.kinetic (G.ray ω) (F.w G ω) s := by
  dsimp only [rad, square, Momentum.kinetic]
  rw [G.r_sq, mul_div_cancel₀ _ (G.q_pos _).ne', J, G.q_frame ω hs,
    kinetic_eq (G.basis ω) (G.represented ω hs), frame_det, Fields.w, ite_eq_left hs.2]
  rfl

lemma J_C1 {w : Base → V3} (hw : ContDiff ℝ 1 w)
    (hC : ContDiff ℝ 1 G.C) (hq : ContDiff ℝ 1 G.q) : ContDiff ℝ 1 (G.J w) :=
  star_smooth contDiff_snd hC hq (fun _ => (G.q_pos _).ne') hw

end GraphCoframe

namespace Smooth

variable {G : GraphCoframe} {F : Fields} (h : Smooth G.T G.u G.D F)
include h

lemma C_C1 : ContDiff ℝ 1 G.C := h.C_C2.of_le (by norm_num)
lemma q_C1 : ContDiff ℝ 1 G.q := h.q_C2.of_le (by norm_num)

lemma H_C1 : ContDiff ℝ 1 G.H :=
  flux_smooth contDiff_snd h.C_C1 h.q_C1 (fun _ => (G.q_pos _).ne') (columns_smooth h.C_C2)

lemma J_C1 : ContDiff ℝ 1 (G.J (Function.uncurry F.W)) :=
  G.J_C1 h.torsion h.C_C1 h.q_C1

lemma rad_cont : C3 G.rad :=
  h.r_C2.continuous.comp (continuous_fst.prodMk (continuous_nVec.comp continuous_snd))

lemma q_cont : C3 (fun s θ φ => G.q (s, nVec θ φ)) :=
  h.q_C2.continuous.comp (continuous_fst.prodMk (continuous_nVec.comp continuous_snd))

lemma gauss_cont : C3 G.gauss :=
  (continuous_const.sub (continuous_jdiv h.H_C1)).div h.q_cont fun _ => (G.q_pos _).ne'

lemma divergence_cont : C3 (G.divergence (Function.uncurry F.W)) :=
  (continuous_jdiv h.J_C1).div h.q_cont fun _ => (G.q_pos _).ne'

lemma square_cont : C3 (G.square (Function.uncurry F.W)) :=
  ((continuous_jG h.J_C1).dotProduct (continuous_jG h.torsion)).div h.q_cont fun _ =>
    (G.q_pos _).ne'

theorem relative_connection (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    iota (G.Uhat ω) (G.H (s, nVec ω.1 ω.2)) =
      NullConstraints.conn (frame (G.ray ω) s) (G.d ω s 0) (G.d ω s 1) := by
  rw [GraphCoframe.H, G.q_frame ω hs]
  refine connection_eq (G.basis ω) (G.represented ω hs) (G.d ω s) _ ?_
  intro i
  rw [GraphCoframe.d, ite_eq_left hs.2]
  exact columns_jet h.C_C2 s (G.basis ω) i

end Smooth

end

end NullPenrose.Characteristic.Momentum
