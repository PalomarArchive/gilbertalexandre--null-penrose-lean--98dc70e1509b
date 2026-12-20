module

public import NullPenrose.ShearedComplete.AtomBounds

/-!
# The atom-free angular term is a classical divergence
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


namespace Atom


open NullPenrose.ShearedSkyTransport (divZS)

namespace Free

variable (S : Free) (Z : Test uncharged) (ω : Angle) {s : ℝ}

lemma initial : Continuous fun ω => (S.X ω).ρ 0 := by
  have hf : (fun ω => (S.X ω).ρ 0) =
      fun ω => Screen.det (sky ω) (S.atlas.C S.u 0 (sky ω)) := by
    funext η
    rw [← (S.X η).M_det]
    exact (Screen.det_eq (axes_frame η) (S.realize η 0 le_rfl)).symm
  rw [hf]
  have hu : Continuous (fun ω => S.atlas.C S.u 0 (sky ω)) :=
    (S.atlas.smooth S.delay).continuous.comp ((continuous_const (y := (0:ℝ))).prodMk
      (show Continuous sky from continuous_nVec))
  have hh := det_continuous.comp ((show Continuous sky from continuous_nVec).prodMk hu)
  exact hh

lemma slow : S.toComplete.Slow := by
  obtain ⟨C,_,hC⟩ := S.atlas.derivative_bound S.delay
  intro ω i
  refine squeeze_zero_norm' (a := fun t => (6*C)/t) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [S.jet ω t ht.le,Real.norm_eq_abs,abs_div,abs_of_pos ht]
  exact div_le_div_of_nonneg_right ((columns_bound (axes_frame ω) (S.atlas.C S.u t) i).trans
    (mul_le_mul_of_nonneg_left (hC t ht.le _ (nVec_dot_self _ _)) (by norm_num))) ht.le

def flow (s : ℝ) (x : V3) := S.atlas.C S.u s x (Z.field (max s 0) x)

lemma regular : Regular (Maxwell.domain Z) (S.flow Z) :=
  (S.atlas.regular S.delay _).apply Z.field_regular


lemma represents (hs : 0 ≤ s) :
    Represents (Z.basis ω) (sky ω) (S.atlas.C S.u s (sky ω)) ((S.toComplete.beam Z ω).M s) := by
  rw [S.toComplete.beam_M]
  exact Turn.represents (Z.angle ω) (S.realize ω s hs)

lemma tangent (hs : 0 ≤ s) : S.flow Z s (sky ω) ⬝ᵥ sky ω = 0 := by
  rw [flow,max_eq_left hs,Z.field_at,map_smul,smul_dotProduct,(S.represents Z ω hs).tangent,
    smul_zero]

lemma angular_eq (hs : 0 ≤ s) :
    S.toComplete.angular Z ω s = divZS (S.flow Z) s ω := by
  have hd := (S.atlas.regular S.delay (Maxwell.domain Z)).diff s (sky ω) (Z.domain ω).lt
  have hh := Z.div_linear ω hs hd (S.represents Z ω hs)
  rw [S.atlas.col_turn Z ω,← S.jet ω s hs] at hh
  rw [Complete.angular,Beam.drift,Beam.κ,Beam.K,S.toComplete.beam_y]
  have he : S.flow Z s = fun x => S.atlas.C S.u s x (Z.field s x) := by
    funext x
    rw [flow,max_eq_left hs]
  exact hh.symm.trans (congrArg (fun F => divS F ω.1 ω.2) he.symm)


lemma majorant :
    ∃ C : ℝ, ∀ ω t, 0 < t → |S.toComplete.angular Z ω t| ≤ C*Z.majorant ω t := by
  obtain ⟨d,_,hd⟩ := scale_bound Z
  obtain ⟨h,_,hh⟩ := H_bound Z
  obtain ⟨C,_,hC⟩ := S.atlas.derivative_bound S.delay
  obtain ⟨M,_,hM⟩ := S.atlas.growth S.delay
  refine ⟨d*(6*C) + 2*(3*M)*h,fun ω t ht => ?_⟩
  rw [Complete.angular,Beam.drift,Beam.κ,Beam.K,S.toComplete.beam_y]
  refine linear_estimate ht.le ((Z.domain ω).kY_nonneg ht.le)
    ((Z.domain ω).KY_nonneg ht.le) (hd ω) ?_ ?_ (hh ω)
  · rw [S.jet ω t ht.le,← S.atlas.col_turn Z ω]
    exact (columns_bound (hat_frame Z.b ω.1 ω.2) (S.atlas.C S.u t) 0).trans
      (mul_le_mul_of_nonneg_left (hC t ht.le _ (nVec_dot_self _ _)) (by norm_num))
  · intro i j
    have he := congrArg adj (S.represents Z ω ht.le).matrix
    rw [adj_adj] at he
    rw [← he]
    apply adj_bound
    intro k l
    rw [mul_assoc 3 M]
    exact (block_bound (unit_basis (hat_frame Z.b ω.1 ω.2)) _ k l).trans
      (mul_le_mul_of_nonneg_left (hM t ht.le _ (nVec_dot_self _ _)) (by norm_num))

lemma transport :
    (∀ ω, IntegrableOn (S.toComplete.angular Z ω) (Ioi 0)) ∧
    HasMean (fun ω => ∫ s in Ioi (0:ℝ), S.toComplete.angular Z ω s) 0 := by
  have hc : ContinuousOn (S.toComplete.angular Z).uncurry (univ ×ˢ Ioi 0) :=
    (Z.div_cont (S.regular Z)).continuousOn.congr (fun p hp => S.angular_eq Z p.1 hp.2.le)
  obtain ⟨hi,hf⟩ := Z.transport_int hc (S.majorant Z)
  refine ⟨hi,hf.integral_prod_left,?_⟩
  rw [integral_integral_swap hf]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simp only [S.angular_eq Z _ (le_of_lt hs)]
  exact Z.div_zero (S.regular Z) s (fun ω => S.tangent Z ω (le_of_lt hs))

theorem cancellation : S.toComplete.Cancellation where
  initial := S.initial
  slow := S.slow
  radial Z := (S.transport Z).1
  zero Z := (S.transport Z).2

end Free

end Atom

end RN


end

end NullPenrose.ShearedFit
