module

public import NullPenrose.Uniformization.FGCurrent

/-!
# Initial-cut comparison under a change of generator labels

The finite affine scale and the square root of the sky Jacobian are
independent until equality. The initial connection transforms as a
covector with a logarithmic gauge shift. The mixed null matter term
is pulled back by the full graph-change formula on the finite sheet.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


/-- The graph-change one-form from finite coordinates back to the fixed
affine parameter. -/
def backShift (r : V3 → ℝ) (x : V3) : V3 := -(r x)⁻¹ • tgrad r x

/-- Identifications of the initial normal pair and of the mixed matter
field. The Jacobian and its angular derivative converge in the aligned sky.
At the initial cut no graph tilt is present. -/
structure Gauge {S : ℕ → Physical} (C : Clock S) where
  label : ℕ → V3 → V3
  labels : ∀ n x, label n (pt x) = pt (C.label n x)
  derivative : ∀ x : Sph, ∀ b : V3, b ⬝ᵥ pt x = 0 →
    Tendsto (fun n => fderiv ℝ (label n) (pt x) b) atTop (𝓝 b)
  measureScale : ℕ → V3 → ℝ
  affineScale : ℕ → V3 → ℝ
  measure_C1 : ∀ n, ContDiff ℝ 1 (measureScale n)
  affine_C1 : ∀ n, ContDiff ℝ 1 (affineScale n)
  measure_eq : ∀ n x, measureScale n (pt x) = C.jac n x
  affine_eq : ∀ n x, affineScale n (pt x) = C.scale n x
  jacobian : ∀ n (w : ℝ × ℝ), let x := nVec w.1 w.2
    let d := fderiv ℝ (label n) x
    (d (axes w 0) ⨯₃ d (axes w 1)) ⬝ᵥ label n x = measureScale n x ^ 2
  grad_limit : ∀ x : Sph, Tendsto (fun n => tgrad (measureScale n) (pt x)) atTop (𝓝 0)
  bounded : ∀ᶠ n in atTop, ∀ x : Sph,
    1/2 ≤ C.jac n x ∧ C.jac n x ≤ 2 ∧ ‖tgrad (measureScale n) (pt x)‖ ≤ 1
  w₀ : Sph → V3
  p₀ : Sph → ℝ
  e : Sph → ℝ → ℝ
  w_cont : Continuous w₀
  p_cont : Continuous p₀
  e_cont : Continuous e.uncurry
  tangent : ∀ x, w₀ x ⬝ᵥ pt x = 0
  pressure : ∀ n x, (S n).p (pt x) = C.scale n x * p₀ (C.label n x)
  torsion : ∀ n x b, b ⬝ᵥ pt x = 0 → connection (S n) x 0 ⬝ᵥ b =
    w₀ (C.label n x) ⬝ᵥ fderiv ℝ (label n) (pt x) b + backShift (affineScale n) (pt x) ⬝ᵥ b
  matter : ∀ n x, ∀ s ∈ Icc 0 (time (S n) x), (S n).shiftE (backShift (affineScale n))
    (s,pt x) = e (C.label n x) (s / C.scale n x)

lemma dot_limit {F G : ℕ → V3} {x y : V3}
    (hf : Tendsto F atTop (𝓝 x)) (hg : Tendsto G atTop (𝓝 y)) :
    Tendsto (fun n => F n ⬝ᵥ G n) atTop (𝓝 (x ⬝ᵥ y)) :=
  ((continuous_fst.dotProduct continuous_snd).tendsto (x,y)).comp (hf.prodMk_nhds hg)

lemma tangent_limit {F : ℕ → V3} {v : V3} {x : Sph} (hf : ∀ n, F n ⬝ᵥ pt x = 0)
    (hv : v ⬝ᵥ pt x = 0) (h : ∀ b : V3, b ⬝ᵥ pt x = 0 →
      Tendsto (fun n => F n ⬝ᵥ b) atTop (𝓝 (v ⬝ᵥ b))) : Tendsto F atTop (𝓝 v) := by
  obtain ⟨w,hw⟩ := represents x
  rw [← hw,Observer.n] at hv h
  have hd (p : V3) (hp : p ⬝ᵥ pt x = 0) :
      p = (p ⬝ᵥ axes w 0) • axes w 0 + (p ⬝ᵥ axes w 1) • axes w 1 := by
    rw [← hw,Observer.n] at hp
    simpa only [hp,zero_smul,add_zero] using (axes_frame w).decomp p
  have hh (i : Fin 2) := (h (axes w i) (Screen.tangent (axes_frame w) i)).smul_const (axes w i)
  have he := (hh 0).add (hh 1)
  have hv' : v ⬝ᵥ pt x = 0 := by rw [← hw,Observer.n]; exact hv
  rw [← hd v hv'] at he
  exact he.congr fun n => (hd (F n) (hf n)).symm

namespace Gauge

variable {S : ℕ → Physical} {C : Clock S} {a : ℝ} (G : Gauge C) (h : C.Affine a)

include G h

lemma derivative_eq (n : ℕ) (x : Sph) :
    tgrad (G.affineScale n) (pt x) = tgrad (G.measureScale n) (pt x) := by
  obtain ⟨w,hw⟩ := represents x
  rw [← hw]
  apply tgrad_congr_S2 (G.affine_C1 n) (G.measure_C1 n)
  intro θ φ
  rw [← show pt (skyPt (θ,φ)) = nVec θ φ from pt_skyPt _,G.affine_eq,h.scale_eq,G.measure_eq]

lemma delay_gradient (n : ℕ) (x : Sph) :
    tgrad (S n).u (pt x) = a • tgrad (G.measureScale n) (pt x) := by
  have ht : ∀ θ φ, (S n).u (nVec θ φ) = G.measureScale n (nVec θ φ) * a := by
    intro θ φ
    rw [show (S n).u (nVec θ φ) = _ from h.delay n (θ,φ),← G.measure_eq,pt_skyPt]
  obtain ⟨w,hw⟩ := represents x
  rw [← hw,Observer.n]
  rw [tgrad_congr_S2 ((S n).delay.of_le (by norm_num))
    ((G.measure_C1 n).mul (contDiff_const (c := a))) ht,
    tgrad_mul (G.measure_C1 n) contDiff_const,tgrad_const]
  simp

lemma shift_eq (n : ℕ) (x : Sph) :
    backShift (G.affineScale n) (pt x) = -(C.jac n x)⁻¹ • tgrad (G.measureScale n) (pt x) := by
  rw [backShift,G.affine_eq,h.scale_eq,G.derivative_eq h]

lemma initial_limit (x : Sph) : Tendsto (fun n => connection (S n) x 0) atTop (𝓝 (G.w₀ x)) := by
  apply tangent_limit (F := fun n => connection (S n) x 0) (x := x) (fun _ => tproj_tangent (pt_dot_self x) _) (G.tangent x)
  intro b hb
  have hκ := G.grad_limit x
  have hr : Tendsto (fun n => -(C.jac n x)⁻¹ • tgrad (G.measureScale n) (pt x)) atTop (𝓝 0) := by
    simpa using ((C.measure_limit x).inv₀ one_ne_zero).neg.smul hκ
  have ht := (dot_limit ((G.w_cont.tendsto _).comp (C.aligned x)) (G.derivative x b hb)).add
    (dot_limit hr (tendsto_const_nhds (x := b)))
  rw [zero_dotProduct,add_zero] at ht
  exact ht.congr fun n => by rw [G.torsion n x b hb,G.shift_eq h]; rfl

lemma pressure_limit (x : Sph) : Tendsto (fun n => (S n).p (pt x)) atTop (𝓝 (G.p₀ x)) := by
  have ht := (C.measure_limit x).mul ((G.p_cont.tendsto x).comp (C.aligned x))
  rw [one_mul] at ht
  exact ht.congr fun n => by rw [G.pressure,h.scale_eq]; rfl

lemma matter_eq (n : ℕ) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time (S n) x)) :
    Rest.matter (S n) x s = G.e (C.label n x) (s / C.jac n x) := by
  have hm := G.matter n x s hs
  rw [h.scale_eq] at hm
  rw [← hm]
  obtain ⟨w,hw⟩ := represents x
  rw [time_eq (S n) hw] at hs
  rw [Rest.matter,← hw,Observer.n]
  dsimp only [Physical.shiftE,Physical.pairing]
  rw [(S n).j_eq w hs,(h.saturated n).density w hs.1,(h.saturated n).representative w hs,
    map_zero,zero_dotProduct,zero_div,mul_zero,sub_zero,mul_zero,zero_mul,add_zero]

lemma matter_limit (x : Sph)
    (hT : Tendsto (fun n => time (S n) x) atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => Rest.matter (S n) x s) atTop (𝓝 (G.e x s)) := by
  have ht := (tendsto_const_nhds (x := s)).div (C.measure_limit x) one_ne_zero
  rw [div_one] at ht
  refine ((G.e_cont.tendsto _).comp ((C.aligned x).prodMk_nhds ht)).congr' ?_
  filter_upwards [hT.eventually (eventually_ge_atTop s)] with n hn
  exact (G.matter_eq h n x ⟨hs,hn⟩).symm

lemma connection_limit (ha : 0 < a) (x : Sph)
    (hT : Tendsto (fun n => time (S n) x) atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => connection (S n) x s) atTop
      (𝓝 (((s+a)^2)⁻¹ • (a^2 • G.w₀ x))) := by
  have hu : Tendsto (fun n => intercept (S n) x) atTop (𝓝 a) := by
    simp only [h.intercept_affine]
    simpa using (C.measure_limit x).mul_const a
  have hg : Tendsto (fun n => tgrad (S n).u (pt x)) atTop (𝓝 0) := by
    simp only [G.delay_gradient h]
    simpa using (G.grad_limit x).const_smul a
  have ht := (((hu.const_add s).pow 2).inv₀ (by positivity)).smul
    (((hu.pow 2).smul (G.initial_limit h x)).sub (hg.const_smul s))
  simp only [smul_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hT.eventually (eventually_ge_atTop s)] with n hn
  exact (MomentumLaw.connection_formula (h.saturated n) x ⟨hs,hn⟩).symm

def cost (G : Gauge C) (a : ℝ) (x : Sph) (s : ℝ) : ℝ :=
  let v := ((s+a)^2)⁻¹ • (a^2 • G.w₀ x)
  v ⬝ᵥ v + (s+a)^2 * G.e x s

omit h in
lemma cost_cont (ha : 0 < a) (x : Sph) : ContinuousOn (G.cost a x) (Ici 0) := by
  have hv : ContinuousOn (fun s : ℝ => ((s+a)^2)⁻¹ • (a^2 • G.w₀ x)) (Ici 0) :=
    (((continuousOn_id.add continuousOn_const).pow 2).inv₀ (fun s hs =>
      pow_ne_zero _ (add_pos_of_nonneg_of_pos hs ha).ne')).smul continuousOn_const
  exact ((continuous_fst.dotProduct continuous_snd).comp_continuousOn (hv.prodMk hv)).add (((continuousOn_id.add continuousOn_const).pow 2).mul
    (G.e_cont.uncurry_left x).continuousOn)

lemma rate_limit (ha : 0 < a) (x : Sph)
    (hT : Tendsto (fun n => time (S n) x) atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => rate (S n) x s) atTop (𝓝 (G.cost a x s)) := by
  have hw := G.connection_limit h ha x hT hs
  have hr : Tendsto (fun n => ray (S n) x s) atTop (𝓝 (s+a)) := by
    have hl := ((C.measure_limit x).mul_const a).const_add s
    rw [one_mul] at hl
    refine hl.congr' ?_
    filter_upwards [hT.eventually (eventually_ge_atTop s)] with n hn
    exact (h.ray_affine n x ⟨hs,hn⟩).symm
  refine ((dot_limit hw hw).add ((hr.pow 2).mul (G.matter_limit h x hT hs))).congr' ?_
  filter_upwards [hT.eventually (eventually_ge_atTop s)] with n hn
  exact (rate_round (h.saturated n) x ⟨hs,hn⟩).symm

end Gauge

end Rest

end NullPenrose.Uniformization.FG
end
