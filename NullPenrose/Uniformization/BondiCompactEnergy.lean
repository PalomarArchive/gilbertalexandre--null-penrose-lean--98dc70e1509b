module

public import NullPenrose.Uniformization.BondiCompact
public import NullPenrose.Uniformization.SobolevLuminosity

/-!
# Weighted Sobolev and flux integrals from compactification

Dilation factors out of the rotational norm on each sphere. This
proves the energy assumptions in the luminosity gauge directly from
joint smoothness in inverse radius, including the convergence in
distributions of the intrinsic metric.

-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

open NullPenrose.ShearedFit
open scoped ContDiff

namespace Compact

open Luminosity Ambient NullPenrose.Potential.Schauder
open Asymptotics

variable {n : ℕ} {F G : Base3 → ℝ}

section Mean
variable (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def integral : C(Sph,Y) →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂skyMeasure
      map_add' := fun f g => integral_add
        (integrable_of_cont f.continuous) (integrable_of_cont g.continuous)
      map_smul' := fun c f => integral_smul c f } 1 (by
    intro f
    rw [one_mul]
    change ‖∫ x, f x ∂skyMeasure‖ ≤ _
    simpa using norm_integral_le_of_norm_le_const (μ := skyMeasure)
      (Eventually.of_forall (fun x => f.norm_coe_le_norm x)))

lemma continuous_average {I : Type*} [TopologicalSpace I]
    {H : I → Sph → Y} (h : Continuous (Function.uncurry H)) :
    Continuous (fun r => ∫ x, H r x ∂skyMeasure) :=
  (integral Y).continuous.comp
    ((⟨Function.uncurry H,h⟩ : C(I × Sph,Y)).curry.continuous)

end Mean

open Sobolev in
lemma size_cont (h : ContDiff ℝ ∞ F) (p : Ex) :
    Continuous (size p h) := by
  refine ((includeC p).continuous.comp (slice_cont h)).norm.add (Continuous.norm ?_)
  rw [continuous_pi_iff]
  intro i
  exact (includeC p).continuous.comp (slice_rotation_cont h i)

open Sobolev in
lemma size_smul (p : Ex) (h : ContDiff ℝ ∞ F) (k : ContDiff ℝ ∞ G) {r t c : ℝ}
    (he : ∀ x, F (r,x) = c • G (t,x)) :
    size p h r = ‖c‖ * size p k t := by
  have hf : (Sobolev.Smooth.atRadius h r).sf = c • (Sobolev.Smooth.atRadius k t).sf :=
    ContinuousMap.ext fun x => he (pt x)
  have hd : Sobolev.gradient p (Sobolev.Smooth.atRadius h r).c1 = c • Sobolev.gradient p (Sobolev.Smooth.atRadius k t).c1 := by
    ext1 i
    have hg : Sobolev.angular (Sobolev.Smooth.atRadius h r).c1 i = c • Sobolev.angular (Sobolev.Smooth.atRadius k t).c1 i := by
      ext x
      change Calderon.rotD i (slice F r) (pt x) = c • Calderon.rotD i (slice G t) (pt x)
      have hm : slice F r = c • slice G t := funext he
      rw [Calderon.rotD,hm,fderiv_const_smul ((slice_smooth k t).differentiable (by simp) _)]
      rfl
    simp only [Sobolev.gradient,hg,map_smul,Pi.smul_apply]
  rw [size,hf,hd,map_smul,norm_smul,norm_smul,← mul_add]
  rfl

lemma Profile.size (h : Profile n F G) (p : Ex) :
    Tendsto (fun r : ℝ => r^n * Sobolev.size p h.smooth r) atTop
      (𝓝 (Sobolev.size p h.regular 0)) := by
  refine (((size_cont h.regular p).tendsto _).comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [h.tail,eventually_gt_atTop 0] with r hr hp
  rw [Function.comp_apply,size_smul p h.smooth h.regular hr,Real.norm_of_nonneg (by positivity),
    ← mul_assoc,← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_mul]

lemma Profile.map_limit (h : Profile n F G) :
    Tendsto (fun r : ℝ => r^n • (Sobolev.Smooth.atRadius h.smooth r).sf) atTop
      (𝓝 (Sobolev.Smooth.atRadius h.regular 0).sf) := by
  refine (((Sobolev.slice_cont h.regular).tendsto _).comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [h.tail,eventually_gt_atTop 0] with r hr hp
  ext x
  change G (r⁻¹,pt x) = r^n • F (r,pt x)
  rw [hr _,smul_smul,← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_smul]

lemma Profile.distribution (h : Profile 1 F G) (φ : Sph → ℝ) (hφ : Continuous φ) :
    Tendsto (fun r => ∫ x : Sph, F (r,pt x) * φ x ∂skyMeasure) atTop (𝓝 0) := by
  have hf : Tendsto (fun r => (Sobolev.Smooth.atRadius h.smooth r).sf) atTop (𝓝 0) := by
    have hu := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul h.map_limit
    rw [zero_smul] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [pow_one,inv_smul_smul₀ hr.ne']
  have hu := ((integral ℝ).continuous.tendsto _).comp
    (hf.mul_const (⟨φ,hφ⟩ : C(Sph,ℝ)))
  rw [zero_mul,map_zero] at hu
  exact hu

lemma weighted {a c : ℝ} {f : ℝ → ℝ} (hc : Continuous f)
    (h : Tendsto (fun r : ℝ => r^4 * f r) atTop (𝓝 c)) :
    IntegrableOn (fun r : ℝ => r^2 * f r) (Ioi a) := by
  have hp : Power (1+1) (fun r : ℝ => r^2 * f r) := by
    refine (h.isBigO_one ℝ).congr (fun r => ?_) (fun _ => rfl)
    simp only [smul_eq_mul]
    ring
  exact (Power.primitive zero_lt_one ((continuous_id.pow 2).mul hc).continuousOn hp).1

lemma Profile.incoming (h : Profile 4 F G) (a : ℝ) :
    IntegrableOn (fun r : ℝ => r^2 * ∫ x : Sph, ‖F (r,pt x)‖ ∂skyMeasure) (Ioi a) := by
  have hc {L : Base3 → ℝ} (hh : ContDiff ℝ ∞ L) :
      Continuous (fun r => ∫ x : Sph, ‖L (r,pt x)‖ ∂skyMeasure) :=
    continuous_average ℝ (H := fun r x => ‖L (r,pt x)‖)
      (hh.continuous.comp (continuous_fst.prodMk (continuous_pt.comp continuous_snd))).norm
  refine weighted (c := ∫ x : Sph, ‖G (0,pt x)‖ ∂skyMeasure) (hc h.smooth) ?_
  refine (((hc h.regular).tendsto 0).comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [h.tail,eventually_gt_atTop 0] with r hr hp
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hr _,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹ ^ 4),← mul_assoc,← mul_pow,
    mul_inv_cancel₀ hp.ne',one_pow,one_mul]

lemma Profile.flux (h : Profile 4 F G) (p : Ex) (a : ℝ) :
    IntegrableOn (fun r : ℝ => r^2 * Sobolev.size p h.smooth r) (Ioi a) :=
  weighted (size_cont h.smooth p) (h.size p)

lemma metric {T : Tensor} {G : Idx → Idx → Base3 → ℝ}
    (h : ∀ i j, Profile 2 (T i j).val (G i j)) (p : Ex) (a : ℝ) :
    IntegrableOn (fun r : ℝ => r^2 * T.size p r ^ 2) (Ioi a) := by
  have hc : Continuous (T.size p) := by
    unfold Tensor.size
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      size_cont (T i j).smooth p
  have ht : Tendsto (fun r : ℝ => r^2 * T.size p r) atTop
      (𝓝 (∑ i, ∑ j, Sobolev.size p (h i j).regular 0)) := by
    simp only [Tensor.size, Finset.mul_sum]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h i j).size p
  apply weighted (hc.pow 2) (c := (∑ i, ∑ j, Sobolev.size p (h i j).regular 0)^2)
  exact (ht.pow 2).congr (fun r => by rw [Pi.pow_apply]; ring)

end Compact

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
