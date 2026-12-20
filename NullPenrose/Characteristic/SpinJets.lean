module

public import NullPenrose.Characteristic.SpinEinstein

/-!
# Optical identities on the closed tube

Agreement of two differentiable representatives on a generator segment
determines their radial derivatives at both ends. This gives the
area, spin and torsion derivatives used by the angular Ricci trace.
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

namespace Data

variable (D : Data)

def incoming (ν : ℝ) : Incoming where
  toFiniteCoframe := D.toFiniteCoframe
  W := D.W
  e := D.energy ν
  p x := D.p (0,x)
  torsion := D.hW.of_le (by norm_num)
  energy := D.energy_cont ν
  pressure := D.p_C2.continuous.comp (continuous_const.prodMk continuous_id)

lemma radial_congr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : Base → Y} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (he : ∀ z, D.Tube z → f z = g z) {z : Base} (hz : D.Tube z) :
    radial f z = radial g z := by
  rcases z with ⟨s,x⟩
  have hu := uniqueDiffOn_Icc (D.hT x hz.1) s hz.2
  have hd := (radial_deriv (hf.differentiable one_ne_zero (s,x))).hasDerivWithinAt
    (s := Icc 0 (D.T x))
  have hc := (radial_deriv (hg.differentiable one_ne_zero (s,x))).hasDerivWithinAt
    (s := Icc 0 (D.T x))
  exact hu.eq_deriv _ hd (hc.congr (fun t ht => he (t,x) ⟨hz.1,ht⟩) (he _ hz))

lemma radial_E {z : Base} (hz : D.Tube z) : radial D.frameE z = D.V z := by
  have he (y : Base) (hy : D.Tube y) : D.frameE y = Angular.restrict D.frameE y :=
    (plane_tangentPart (D.frameE_plane hy.1)).symm
  have hc : ContDiff ℝ 1 D.frameE := D.frameE_C2.of_le (by norm_num)
  rw [D.radial_congr hc (Angular.smooth hc) he hz, Angular.radial_restrict hc]
  rfl

lemma theta_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec ω.1 ω.2))) :
    D.theta (s,nVec ω.1 ω.2) = Matrix.trace (ShearedFit.expansion (D.polar.X ω) s) := by
  rw [theta, tr_block (axes_frame ω)]
  exact congrArg Matrix.trace (D.polar.block_A ω hs)

lemma volume_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec ω.1 ω.2))) :
    D.volume (s,nVec ω.1 ω.2) = (D.polar.X ω).ρ s :=
  (D.polar.q_det ω hs).trans (det_E _ _)

lemma radial_volume {z : Base} (hz : D.Tube z) :
    radial D.volume z = D.theta z * D.volume z := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  let ω := (θ,φ)
  have hc : Continuous (fun t : ℝ => (t,nVec θ φ)) := continuous_id.prodMk continuous_const
  have hq : ContDiff ℝ 1 D.volume := D.volume_C2.of_le (by norm_num)
  have ha := (radial_cont hq).comp hc
  have hb := (D.theta_C1.continuous.mul hq.continuous).comp hc
  refine close_eq (D.pencil ω).time ha.continuousOn hb.continuousOn
    (fun t ht => ?_) hz.2
  have hh : t ∈ Ioo 0 (D.polar.X ω).T := ht
  change radial D.volume (t,nVec ω.1 ω.2) = D.theta _ * D.volume _
  erw [D.theta_eq ω (Ioo_subset_Icc_self ht), D.volume_eq ω (Ioo_subset_Icc_self ht)]
  exact (radial_deriv (hq.differentiable one_ne_zero (t,nVec θ φ))).unique
    ((Optics.derivative_area hh).congr_of_eventuallyEq (eventually_of_mem
      (isOpen_Ioo.mem_nhds hh) (fun _ h => D.volume_eq ω (Ioo_subset_Icc_self h))))

lemma weight_eq (ν : ℝ) :
    (D.incoming ν).weight = fun z => D.volume z • D.w z := by
  funext z
  rw [D.w_weight, smul_smul, mul_one_div, div_self (D.volume_pos z).ne', one_smul]
  rfl

lemma radial_weight (ν : ℝ) {z : Base} (hz : D.Tube z) :
    radial (D.incoming ν).weight z =
      (D.theta z * D.volume z) • D.w z + D.volume z • radial D.w z := by
  rcases z with ⟨s,x⟩
  have hv := radial_deriv ((D.volume_C2.differentiable (by norm_num)) (s,x))
  have hw := radial_deriv ((D.w_C2.differentiable (by norm_num)) (s,x))
  have hd := hv.smul hw
  rw [D.radial_volume hz] at hd
  apply (radial_deriv ((D.incoming ν).weight_C1.differentiable one_ne_zero (s,x))).unique
  rw [D.weight_eq]
  exact hd.congr_deriv (add_comm _ _)

lemma columns_eq (ν : ℝ) {z : Base} (hz : D.Tube z) :
    (D.incoming ν).columns z = D.frameE z (D.H z) := (D.frame_H hz).symm

lemma radial_columns (ν : ℝ) {z : Base} (hz : D.Tube z) :
    radial (D.incoming ν).columns z =
      D.shape z ((D.incoming ν).columns z) + D.frameE z (radial D.H z) := by
  rcases z with ⟨s,x⟩
  have he : ContDiff ℝ 1 D.frameE := D.frameE_C2.of_le (by norm_num)
  have h := (radial_deriv (he.differentiable one_ne_zero (s,x))).clm_apply
    (radial_deriv (D.H_C1.differentiable one_ne_zero (s,x)))
  rw [D.radial_E hz, D.V_eq hz (D.H_tan hz.1)] at h
  rw [D.radial_congr (D.incoming ν).columns_C1 (he.clm_apply D.H_C1)
    (fun _ hy => D.columns_eq ν hy) hz, D.columns_eq ν hz]
  exact (radial_deriv ((he.clm_apply D.H_C1).differentiable one_ne_zero (s,x))).unique h

lemma w_twist {z : Base} (hz : D.Tube z) (a : V3) :
    D.twist z ⬝ᵥ a = D.w z ⬝ᵥ D.frameE z a := by
  rw [twist, Angular.dot_projection, ← D.w_dot hz (tproj_tangent hz.1 _),
    plane_self (D.frameE_plane hz.1)]

lemma radial_twist {z : Base} (hz : D.Tube z) (a : V3) :
    radial D.twist z ⬝ᵥ a =
      radial D.w z ⬝ᵥ D.frameE z a + D.w z ⬝ᵥ D.V z a := by
  rcases z with ⟨s,x⟩
  have ht : ContDiff ℝ 1 D.twist := D.twist_C2.of_le (by norm_num)
  have he : ContDiff ℝ 1 D.frameE := D.frameE_C2.of_le (by norm_num)
  have hw : ContDiff ℝ 1 D.w := D.w_C2.of_le (by norm_num)
  have hs := contDiff_dot hw (he.clm_apply (contDiff_const (c := a)))
  have hd := hasDerivAt_dot (radial_deriv (hw.differentiable one_ne_zero (s,x)))
    ((radial_deriv (he.differentiable one_ne_zero (s,x))).clm_apply (hasDerivAt_const s a))
  rw [map_zero,add_zero,D.radial_E hz] at hd
  unfold radial
  rw [← Collar.d_read_vec ht, show fderiv ℝ (fun y => D.twist y ⬝ᵥ a) (s,x) (1,0) =
    radial (fun y => D.twist y ⬝ᵥ a) (s,x) from rfl]
  rw [D.radial_congr (contDiff_dot ht contDiff_const) hs (fun _ hy => D.w_twist hy a) hz]
  exact (radial_deriv (hs.differentiable one_ne_zero (s,x))).unique hd

lemma force_eq (ν : ℝ) {z : Base} (hz : D.Tube z) :
    (D.incoming ν).force z =
      D.volume z • (radial D.w z + D.shape z (D.w z) + D.theta z • D.w z) -
      D.frameE z (radial D.H z) := by
  have hc := (D.incoming ν).columns_C1
  have hw := (D.incoming ν).weight_C1
  have hd : radial (D.incoming ν).difference z =
      radial (D.incoming ν).columns z - radial (D.incoming ν).weight z := by
    unfold radial
    rw [show (D.incoming ν).difference = (D.incoming ν).columns - (D.incoming ν).weight from rfl,
      fderiv_sub (hc.differentiable one_ne_zero _) (hw.differentiable one_ne_zero _), sub_apply]
  change D.shape z ((D.incoming ν).columns z + (D.incoming ν).weight z) -
    radial (D.incoming ν).difference z = _
  rw [hd, D.radial_weight ν hz, D.radial_columns ν hz, D.weight_eq, map_add, map_smul]
  module

lemma mixedRicci_eq (ν : ℝ) {z : Base} (hz : D.Tube z) {a : V3} (ha : a ⬝ᵥ z.2 = 0) :
    (D.incoming ν).mixedRicci z ⬝ᵥ a =
      radial D.twist z ⬝ᵥ a + D.theta z * (D.W z ⬝ᵥ a) -
      D.frameE z (radial D.H z) ⬝ᵥ D.frameE z a / D.volume z := by
  have h := (D.frameE_plane hz.1).tangent a
  change (1 / D.volume z) • tangentPart z.2 (dual (D.frameE z)) ((D.incoming ν).force z)
    ⬝ᵥ a = _
  rw [smul_dotProduct, smul_eq_mul, tangentPart_apply, tproj_dot_tan ha, dual_dot,
    dotProduct_comm (D.frameE z a), tproj_dot_tan h, D.force_eq ν hz, sub_dotProduct,
    smul_dotProduct, add_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    D.w_dot hz ha, D.shape_symm hz, dotProduct_comm (D.shape z (D.frameE z a)),
    ← D.V_eq hz ha, D.radial_twist hz]
  field_simp [(D.volume_pos z).ne']

end Data

end Horizon

end

end NullPenrose.ShearedFit
