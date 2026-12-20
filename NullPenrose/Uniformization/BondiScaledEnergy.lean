module

public import NullPenrose.Uniformization.BondiScaledSky
public import NullPenrose.Uniformization.SachsBondi

/-!
# Finite energy from differentiated decay at infinity

The radial conditions of the finite-energy theorem follow from the
scaled decay of the intrinsic metric and outgoing flux, together with
a uniform zeroth-order incoming bound. This argument allows bounded
oscillations in inverse radius.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

variable {F : Base3 → ℝ} {f : ℝ → ℝ}

lemma Power.weighted (h : Power 4 f) (hc : Continuous f) (a : ℝ) :
    IntegrableOn (fun r => r^2 * f r) (Ioi a) := by
  have hp : Power (1+1) (fun r => r^2 * f r) := by
    refine (IsBigO.congr h (fun r => ?_) (fun _ => rfl))
    simp only [smul_eq_mul]
    ring
  exact (Power.primitive zero_lt_one ((continuous_id.pow 2).mul hc).continuousOn hp).1

lemma Power.square (h : Power 2 f) : Power 4 (fun r => f r ^ 2) := by
  refine (IsBigO.pow h 2).congr (fun r => ?_) (fun _ => one_pow _)
  simp only [smul_eq_mul]
  ring

lemma Uniform.distribution (h : Uniform 1 F) (hc : Continuous F)
    (φ : Sph → ℝ) (hφ : Continuous φ) :
    Tendsto (fun r => ∫ x : Sph, F (r,pt x) * φ x ∂skyMeasure) atTop (𝓝 0) := by
  let G : ℝ → C(Sph,ℝ) := fun r => ⟨fun x => F (r,pt x),
    hc.comp (continuous_const.prodMk continuous_pt)⟩
  have hf : Power 1 G := h.map_power fun _ _ => rfl
  have ht := ((Compact.integral ℝ).continuous.tendsto _).comp
    (hf.tends.mul_const (⟨φ,hφ⟩ : C(Sph,ℝ)))
  rw [zero_mul,map_zero] at ht
  exact ht

lemma Uniform.incoming (h : Uniform 4 F) (hc : Continuous F) (a : ℝ) :
    IntegrableOn (fun r => r^2 * ∫ x : Sph, ‖F (r,pt x)‖ ∂skyMeasure) (Ioi a) := by
  let G : ℝ → C(Sph,ℝ) := fun r => ⟨fun x => ‖F (r,pt x)‖,
    (hc.comp (continuous_const.prodMk continuous_pt)).norm⟩
  have hu : Uniform 4 (fun z => ‖F z‖) := by simpa only [Uniform,norm_norm]
  have hg : Power 4 G := hu.map_power fun _ _ => rfl
  have ht : Continuous (fun r => ∫ x : Sph, ‖F (r,pt x)‖ ∂skyMeasure) :=
    Compact.continuous_average ℝ (H := fun r x => ‖F (r,pt x)‖)
      (hc.comp (continuous_fst.prodMk (continuous_pt.comp continuous_snd))).norm
  exact (hg.linear (Compact.integral ℝ)).weighted ht a

namespace SkyFamily.Orders

variable {X : Fields} (D : Orders X)
include D

lemma metric_energy (p : Ex) (a : ℝ) :
    IntegrableOn (fun r => r ^ 2 * X.g.dot.size p r ^ 2) (Ioi a) := by
  have hc : Continuous (X.g.dot.size p) := by
    unfold Tensor.size
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      Compact.size_cont (X.g.dot i j).smooth p
  have hh : Power 2 (X.g.dot.size p) :=
    Power.sum Finset.univ fun i => Power.sum Finset.univ fun j =>
      (D.derivative i j).size (X.g.dot i j).smooth p
  exact hh.square.weighted (hc.pow 2) a

theorem finiteEnergy (he : Uniform 4 X.e.val) (p : Ex) (a : ℝ) :
    Sachs.Metric.FiniteEnergy X p a := by
  refine ⟨fun i j φ hφ => ?_, D.metric_energy p a,
    (D.matter.size X.j.smooth p).weighted (Compact.size_cont X.j.smooth p) a,
    he.incoming X.e.smooth.continuous a⟩
  exact (D.metric i j).value.distribution (D.metric i j).continuous
    (fun x => φ (x : Fit.E3)) (hφ.continuous.comp continuous_subtype_val)

theorem solves {M : Sachs.Metric} {a : ℝ} (he : Uniform 4 X.e.val)
    (p : Ex) (h : M.Restriction X a) (hd : M.Dominant a) : X.Solves p a :=
  h.solves hd (D.finiteEnergy he p a)

end SkyFamily.Orders

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
