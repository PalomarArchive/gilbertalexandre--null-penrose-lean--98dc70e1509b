module

public import NullPenrose.Characteristic.PrescribedMetric

/-!
# The two null expansions on affine levels

The first variation of the screen metric gives the outgoing trace.
The conjugate expansion of the constructed spacetime is precisely
the prescribed scalar.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Chart

variable (C : Chart)

lemma spacelike {z : Base} (hz : z ∈ tube C.S.T) {u : V3}
    (hu : u ⬝ᵥ z.2 = 0) (hne : u ≠ 0) :
    0 < C.M.g (atH z) (horizontal u) (horizontal u) := by
  have he : C.E z u ≠ 0 := fun h => hne ((C.inverse_frame hz hu).symm.trans
    (by rw [h,map_zero]))
  rw [C.metric hz]
  simp only [horizontal,zero_mul,add_zero,neg_zero,zero_add]
  exact lt_of_le_of_ne (NullPenrose.SphereCalculus.dot_self_nonneg' _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr he))

lemma ruling (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    let z := (s,nVec ω.1 ω.2)
    let u := C.B z (axes ω 0)
    let v := C.B z (axes ω 1)
    C.M.K (atH z) u ell u + C.M.K (atH z) v ell v = Matrix.trace (C.S.B ω s) := by
  let z := (s,nVec ω.1 ω.2)
  let H := skyBlock C.S.Q ω s
  let V := skyBlock (radial C.S.q) ω s
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have hh (i : Fin 2) : C.M.K (atH z) (C.B z (axes ω i)) ell (C.B z (axes ω i)) =
      inFrame H V i i / 2 := by
    rw [Raw.K,C.M.d_symm _ (C.B z (axes ω i)) ell,C.longitudinal hz,
      add_sub_cancel_left]
    congr 1
    simpa only [B,horizontal,z,inFrame,H,V] using C.longitudinal_entry (radial C.S.q) ω s i i
  have ht : Matrix.trace (C.S.B ω s) = (1/2:ℝ) * Matrix.trace (inFrame H V) := by
    rw [ScreenMetric.B,metricShape,Matrix.trace_smul,smul_eq_mul,
      frame_trace (C.S.Q_positive ω hs).ne',C.S.Q_metric ω hs]
  dsimp only
  rw [hh,hh,ht,Matrix.trace,Fin.sum_univ_two]
  simp only [Matrix.diag_apply]
  ring

theorem terminal_expansion (ω : ℝ × ℝ) :
    Matrix.trace (C.S.B ω (C.S.T (nVec ω.1 ω.2))) = 2 / C.S.R (nVec ω.1 ω.2) := by
  have hr := (C.S.hR (nVec ω.1 ω.2) (nVec_dot_self _ _)).ne'
  rw [ScreenMetric.B,metricShape,C.S.graph,inverse_scalar _ (pow_ne_zero _ hr),
    Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_smul,C.S.normalized,
    smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem expanding : Affine.FinallyExpanding C.M C.S.T := by
  intro x hx
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  let ω := (θ,φ)
  have ht : C.S.T (nVec θ φ) ∈ Icc 0 (C.S.T (nVec θ φ)) := ⟨(C.S.hT _ hx).le,le_rfl⟩
  have hz : (C.S.T (nVec θ φ),nVec θ φ) ∈ tube C.S.T := ⟨hx,ht⟩
  refine ⟨_,_,C.valid hz (axes_frame ω),?_⟩
  exact (C.ruling ω ht).symm ▸ (C.terminal_expansion ω).symm ▸
    div_pos (by norm_num) (C.S.hR _ hx)

end Chart

namespace Prescribed

variable (P : Prescribed) {z : Base} (hz : z ∈ tube P.S.T)
include hz

omit hz in
lemma q_eq (a b : V3) :
    P.q z a b = P.metric.g (atH z) (horizontal a) (horizontal b) := by
  rw [P.metric_eq,value]
  simp [q,productMetric,atH,foot,horizontal]

lemma principal {a : V3} (ha : a ⬝ᵥ z.2 = 0) (hu : a ⬝ᵥ a = 1) :
    P.metric.K (atH z) (P.chart.B z a) other (P.chart.B z a) = P.p z / 2 := by
  have hq : P.q z (P.chart.I z a) (P.chart.I z a) = 1 :=
    (P.q_eq (z := z) _ _).trans ((P.chart.orthogonal hz ha ha).trans hu)
  rw [Raw.K,P.metric.d_symm _ _ other,P.transverse,add_sub_cancel_left]
  change P.jet z (horizontal (P.chart.I z a)) (horizontal (P.chart.I z a)) / 2 = _
  simp [jet,horizontal,hq]

theorem expansion {u v : V3} (F : Frame u v z.2) :
    P.chart.expansion z u v = P.p z := by
  change P.metric.K _ (P.chart.B z u) other (P.chart.B z u) +
    P.metric.K _ (P.chart.B z v) other (P.chart.B z v) = _
  rw [P.principal hz F.hux F.hu,P.principal hz F.hvx F.hv]
  ring

lemma pressure_eq (hc : P.S.NullConvergence) :
    (P.chart.data hc).p z = P.p z := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hz.1
  rw [← P.chart.expansion_eq hc hz F,P.expansion hz F]

end Prescribed

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
