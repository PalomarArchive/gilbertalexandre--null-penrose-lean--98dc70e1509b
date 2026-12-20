module

public import NullPenrose.Restart.ShortLegOptics

/-!
# The two mixed null second forms

The radial Christoffel coefficients vanish in the geodesic equation.
The normal connection vanishes as well. Raising a screen index with the
full inverse metric gives the two optical endomorphisms in (E1).
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg
open NullPenrose.Characteristic.Goursat.Chart
open Stereo

variable {i j : Bool} {p : Coord}

open NullPenrose.Characteristic.Goursat
open Einstein
open Transverse (slab)
open Stereo.Global
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature (jacMat pullMetric)


namespace LongLeg

open GaugeData (gamma)

variable {r₀ R r₁ ν d : ℝ} {G M : Direction → ℝ} {w : Bool → Slice → Value}

namespace Neighborhood

variable (h : Neighborhood r₀ R r₁ ν d G M w) (hG : OnSphere G)
    {k l : Index} (hu : p 1 = 0) (hv : p 0 ∈ Ioo (r₀ - d) (r₁ + d))

include h hG hu hv

theorem block (i : Bool) : NullBlock 1 0 (Einstein.metric (w i) p) := by
  have hh := h.physical i (fromChart p) (show p 1 ∈ Ioo (-d) d by
    rw [hu];exact ⟨neg_lt_zero.mpr h.positive,h.positive⟩) hv
  have he := (h.all_charts hG i hu hv).metric
  refine ⟨by decide,?_,metric_symm _,?_,?_⟩
  · simpa only [to_from] using hh.2.equations.nonsingular
  · intro k
    rw [he]
    fin_cases k <;> simp [metricTable]
  intro k
  rw [he]
  fin_cases k <;> simp [metricTable]

omit h hG in
theorem on_sheet (hk : k ≠ 1) :
    ∀ᶠ t in 𝓝 (p k), update p k t 1 = 0 ∧
      update p k t 0 ∈ Ioo (r₀ - d) (r₁ + d) := by
  have ht := (hasDerivAt_update p k (p k)).continuousAt.tendsto
  rw [update_eq_self] at ht
  have hv' := (continuous_apply 0).continuousAt.tendsto.comp ht
  exact (hv'.eventually (isOpen_Ioo.eventually_mem hv)).mono fun _ hz =>
    ⟨by rw [update_of_ne hk.symm,hu],hz⟩

theorem jet (i : Bool) :
    BlockJet 1 0 (Einstein.metric (w i) p) (pdM (Einstein.metric (w i)) p) := by
  refine ⟨h.block hG hu hv i,?_,?_,?_⟩
  · intro k
    ext j l
    exact congrArg (fun f => pd k f p) (funext fun z =>
      (show (Einstein.metric (w i) z).IsSymm from metric_symm _).apply j l)
  · intro k hk l
    have he : (fun t => Einstein.metric (w i) (update p k t) 1 l) =ᶠ[𝓝 (p k)]
        fun _ => if l = 0 then (-1 : ℝ) else 0 :=
      (on_sheet hu hv hk).mono fun _ hz => (h.block hG hz.1 hz.2 i).transverse l
    exact he.deriv_eq.trans (deriv_const _ _)
  intro k hk l
  have he : (fun t => Einstein.metric (w i) (update p k t) 0 l) =ᶠ[𝓝 (p k)]
      fun _ => if l = 1 then (-1 : ℝ) else 0 :=
    (on_sheet hu hv hk).mono fun _ hz => (h.block hG hz.1 hz.2 i).generator l
  exact he.deriv_eq.trans (deriv_const _ _)

theorem geodesic (i : Bool) (k : Index) :
    christoffel (Einstein.metric (w i)) p k 0 0 = 0 :=
  ExtensionFocus.tangent_affine (h.jet hG hu hv i) (h.all_charts hG i hu hv).affine k

theorem connection (i : Bool) (hk : k ∈ screen 1 0) :
    christoffel (Einstein.metric (w i)) p 0 k 0 = 0 := by
  let g := Einstein.metric (w i)
  have L := h.jet hG hu hv i
  have hc : christoffel g p = gamma (g p)⁻¹ (pdM g p) := rfl
  change christoffel g p 0 k 0 = 0
  have hd := (h.all_charts hG i hu hv).torsion _ hk
  rw [hc,gamma,Matrix.of_apply,L.sum_v,L.along_u k (mem_screen.mp hk).1,
    L.along_u 0 (by decide),(L.symmetric 1).apply 0 k,hd]
  ring

omit h hG hu hv in
theorem proportional {A : Mat} {H : Index → Mat}
    (L : BlockJet 1 0 A H) (hk : k ∈ screen 1 0) (hl : l ∈ screen 1 0)
    {m : Index} (hm : m ∉ screen 1 0) {c : ℝ}
    (hf : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0, H m k l / 2 = c * A k l) :
    gamma A⁻¹ H k l m = if k = l then c else 0 := by
  rw [L.angular_normal hk hl hm,lift]
  have hA := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp L.unit)
  have ha := congrFun (congrFun hA k) l
  rw [Matrix.mul_apply,Matrix.one_apply] at ha
  have hb : ∑ x ∈ screen 1 0, A⁻¹ k x * form H m x l =
      c * ∑ x ∈ screen 1 0, A⁻¹ k x * A x l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [form,hf x hx l hl]
    ring
  rw [hb,← L.sum_screen hk,ha]
  split <;> simp

theorem outgoing_shape (i : Bool) (hk : k ∈ screen 1 0) (hl : l ∈ screen 1 0) :
    christoffel (Einstein.metric (w i)) p k l 0 = if k = l then 1 / p 0 else 0 :=
  proportional (m := 0) (h.jet hG hu hv i) hk hl (not_v 1 0)
    (h.all_charts hG i hu hv).outgoing

theorem incoming_shape (i : Bool) (hk : k ∈ screen 1 0) (hl : l ∈ screen 1 0) :
    christoffel (Einstein.metric (w i)) p k l 1 =
      if k = l then -coefficient ν G M (p 0) (chart (pole i) p).2.2 / (2 * p 0) else 0 :=
  proportional (m := 1) (h.jet hG hu hv i) hk hl (not_u 1 0)
    (h.all_charts hG i hu hv).incoming

end Neighborhood
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
