module

public import NullPenrose.Uniformization.BondiAffineConnection

/-!
# Integrability on each complete ray

The normal connection is order one over the radius. The cone inequality
and the expansion of the shifted slope give order four decay for
the incoming matter. Thus every improper integral in the affine
energy exists, including on individual generators.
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

open Asymptotics

def Radiation.Decay (T : Radiation) := ∀ x : Sph,
  Decays 4 (fun r => T.j (r,pt x)) ∧ Decays 4 (fun r => T.e (r,pt x))

namespace Gauge
variable (D : Gauge) (O : Observer) (S : Expansion) (T : Radiation)

lemma decay_rays {n : ℕ} {f : ℝ → ℝ} (hf : Decays n f) (x : V3) :
    Decays n (fun s => f (D.tilted O s x)) := by
  have h₁ := ((D.radius_ratio O x).pow n).isBigO_one ℝ
  have h₂ := IsBigO.comp_tendsto hf (D.tends_radius O x)
  have h := h₁.mul h₂
  simp only [Function.comp_apply, one_mul] at h
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [div_pow]
  field_simp [(D.tilted_positive O hs x).ne']

lemma slope_charge_limit (x : Sph) :
    ∃ c, Tendsto (fun s => Matter.charge (D.cometric O S s (pt x))
      (logSlope O D.R s (pt x))) atTop (𝓝 c) := by
  have hb := logSlope_limit O (D.levels (pt x))
  have hc : Continuous (fun p : End3 × V3 => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have ht := (hc.tendsto _).comp ((D.cometric_limit O S x).prodMk_nhds hb)
  exact ⟨_,tendsto_dot ht hb⟩

lemma cone_bound {s : ℝ} (hs : 0 ≤ s) (h : D.Normalized O S s)
    (ht : D.Dominant O S T s) (x : Sph) :
    D.incoming O S T s (pt x) ≤ 2 * (T.e (D.tilted O s (pt x),pt x) +
      T.j (D.tilted O s (pt x),pt x) *
        Matter.charge (D.cometric O S s (pt x)) (logSlope O D.R s (pt x))) := by
  have hb : logSlope O D.R s (pt x) ⬝ᵥ pt x = 0 := by
    rw [logSlope, add_dotProduct, neg_dotProduct, smul_dotProduct,O.btan (pt_dot_self x),
      tgrad_tan _ _ (pt_dot_self x), smul_zero, neg_zero, zero_add]
  exact (ht x).1.upper (h x).positive (ht x).2 hb (D.tilted_positive O hs _)

namespace Cross
variable {D O S T} (h : D.Cross O S T)
include h

lemma incoming_decay (hr : T.Decay) (x : Sph) :
    Decays 4 (fun s => D.incoming O S T s (pt x)) := by
  obtain ⟨c,hc⟩ := D.slope_charge_limit O S x
  refine Matter.decay_mono (Matter.decay_bound (D.decay_rays O (hr x).2 (pt x))
    (D.decay_rays O (hr x).1 (pt x)) hc) ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact ⟨(D.cone O S T hs (h.metric s hs) (h.matter s hs) x).1.incoming_nonneg,
    D.cone_bound O S T hs (h.metric s hs) (h.matter s hs) x⟩

lemma cost_decay (hr : T.Decay) (x : Sph) :
    Decays 2 (fun s => D.cost O S T s x) := by
  obtain ⟨c,hc⟩ := D.charge_limit_along O S x
  have ht := ((D.radius_ratio O (pt x)).inv₀ (O.fpos _).ne').pow 2
  have hi := (ht.isBigO_one ℝ).mul (h.incoming_decay hr x)
  simp only [one_mul] at hi
  refine ((hc.isBigO_one ℝ).add hi).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [cost, inv_div,div_pow]
  field_simp

theorem cost_integrable (hr : T.Decay) (x : Sph) :
    IntegrableOn (fun s => D.cost O S T s x) (Ioi 0) :=
  (Power.primitive (by decide : 0 < 1) (h.source.line x) (h.cost_decay hr x)).1

theorem flux_integrable (hr : T.Decay) (y : Sph) :
    IntegrableOn (fun s => D.flux O S T s y) (Ioi 0) := by
  obtain ⟨x,rfl⟩ := (sky O).surjective y
  exact D.flux_integrable O S T (h.cost_integrable hr _)

theorem flux_nonneg {s : ℝ} (hs : 0 ≤ s) (y : Sph) :
    0 ≤ D.flux O S T s y := by
  obtain ⟨x,rfl⟩ := (sky O).surjective y
  apply nonneg_of_mul_nonneg_right _ (weight_pos O x)
  rw [D.flux_scaled O S T]
  exact D.cost_nonneg O S T hs (h.metric s hs) (h.matter s hs) x

theorem balance_of_decay (hr : T.Decay) (hs : UniformExpansion S) :
    (∀ y, IntegrableOn (fun s => D.flux O S T s y) (Ioi 0)) ∧
      Avg (D.flat O S T) (2 * observed O S) :=
  ⟨h.flux_integrable hr, h.flat_energy hs⟩

end Cross

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
