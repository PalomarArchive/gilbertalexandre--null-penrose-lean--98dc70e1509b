module

public import NullPenrose.Uniformization.BondiAffineCost

/-!
# Positivity down to the inner cut

A continuous family of symmetric determinant-one metrics that tends
to the round metric remains positive throughout the interval.
Applying this on each generator supplies positivity away from the
small perturbation region. The full affine cone condition comes from
the luminosity constraints on the same generator.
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

lemma zero_of_polarized {a b c u v : ℝ} (hd : a*c-b^2 = 1)
    (h : u*(a*u+b*v) + v*(b*u+c*v) = 0) : u = 0 ∧ v = 0 := by
  have h₁ : (a*u+b*v)^2 + v^2 = 0 := by linear_combination a*h - v^2*hd
  have h₂ : (b*u+c*v)^2 + u^2 = 0 := by linear_combination c*h - u^2*hd
  constructor
  · nlinarith only [h₂, sq_nonneg (b*u+c*v)]
  · nlinarith only [h₁, sq_nonneg (a*u+b*v)]

lemma nondegenerate {α : Exponent} [FunctionScale α] {A : M}
    (ha : Covariant A) (hd : UnitArea A)
    {x : Sph} {w : V3} (hw : w ⬝ᵥ pt x = 0) (hn : w ≠ 0) :
    mat A x w ⬝ᵥ w ≠ 0 := by
  intro he
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  have hw' := F.decomp w
  rw [hw,zero_smul,add_zero] at hw'
  have hf := he
  rw [hw'] at hf
  simp only [map_add,map_smul,dotProduct_add,dotProduct_smul,add_dotProduct,
    smul_dotProduct,smul_eq_mul,ha.symm x v u] at hf
  obtain ⟨hu,hv⟩ := zero_of_polarized (u := w ⬝ᵥ u) (v := w ⬝ᵥ v)
    (hd x _ _ F) (by linarith only [hf])
  rw [hu,hv,zero_smul,zero_smul,zero_add] at hw'
  exact hn hw'

open Luminosity

namespace Radiation

def fromFields (X : Fields) : Radiation where
  j := X.j.val
  e := X.e.val
  J z i := (X.J i).val z

lemma decay {X : Fields} (Y : Smooth.Orders X) : (fromFields X).Decay :=
  fun x => ⟨Y.matter_out x,Y.matter_in x⟩

end Radiation

namespace SkyFamily

variable {X : Fields} {p : Ex} {a : ℝ}
variable (Y : Smooth.Orders X) (h : X.Solves p a)

def metric (X : Fields) (x : Sph) (r : ℝ) := angular (pt x) (Smooth.deviation X (r,pt x))

lemma metric_eq (X : Fields) (p : Ex) (x : Sph) (r : ℝ) :
    metric X x r = @mat (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r) x := by
  let s := Sobolev.scale p
  rw [metric,angular,Smooth.deviation_eq _ p]
  change project (pt x) + mat (X.g.sky p r - round) x = _
  rw [mat_sub,mat_round,add_sub_cancel]

lemma metric_continuous (X : Fields) (x : Sph) : Continuous (metric X x) :=
  continuous_const.add ((Smooth.deviation_smooth X).continuous.comp
    (continuous_id.prodMk continuous_const))

include Y h in
theorem positive {x : Sph} {r : ℝ} (hr : a < r)
    {w : V3} (hw : w ⬝ᵥ pt x = 0) (hn : w ≠ 0) :
    0 < metric X x r w ⬝ᵥ w := by
  let s := Sobolev.scale p
  let q := fun t => metric X x t w ⬝ᵥ w
  have hc : Continuous q := ((metric_continuous X x).clm_apply continuous_const).dotProduct
    continuous_const
  have he : Tendsto q atTop (𝓝 (w ⬝ᵥ w)) := by
    have ht := tendsto_dot (tendsto_eval (unscale (Y.metric x)) w)
      (tendsto_const_nhds (x := w))
    have hv := ht.const_add (w ⬝ᵥ w)
    rw [zero_apply,zero_dotProduct,add_zero] at hv
    refine hv.congr (fun t => ?_)
    have hw' : pt x ⬝ᵥ w = 0 := by rw [dotProduct_comm,hw]
    unfold q
    rw [metric,angular,add_apply,project_eq hw',add_dotProduct]
  have hp : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (by unfold dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
  obtain ⟨t,ht,hq⟩ := ((eventually_ge_atTop r).and
    (he.eventually (eventually_gt_nhds hp))).exists
  by_contra! hz
  obtain ⟨z,hz',hzq⟩ := intermediate_value_Icc ht hc.continuousOn
    (show (0:ℝ) ∈ Icc (q r) (q t) from ⟨hz,hq.le⟩)
  have hw'' := hr.trans_le hz'.1
  unfold q at hzq
  rw [metric_eq _ p] at hzq
  exact nondegenerate (h.covariant hw'') (h.unit_area hw'') hw hn hzq

include Y h in
theorem geometry (x : Sph) {r : ℝ} (hr : a < r) :
    Riemannian x (Smooth.deviation X (r,pt x)) := by
  let s := Sobolev.scale p
  have he := Smooth.deviation_eq X p r x
  have ha := h.covariant hr
  have hc := perturbation ha
  refine ⟨?_,?_,?_,fun _ hw hn => positive Y h hr hw hn⟩
  · rw [he]
    exact hc.normal _
  · rw [he]
    exact hc.symm _
  intro u v F
  change (metric X x r u ⬝ᵥ u) * (metric X x r v ⬝ᵥ v) -
    (metric X x r u ⬝ᵥ v)^2 = 1
  rw [metric_eq _ p]
  exact h.unit_area hr x u v F

include h in
theorem matter (x : Sph) {r : ℝ} (hr : a < r) :
    Matter.Cone (reciprocal (Smooth.deviation X (r,pt x))) r (X.j.atPoint r x)
      (X.e.atPoint r x) (Matter.covector X x r) ∧ Matter.covector X x r ⬝ᵥ pt x = 0 := by
  let s := Sobolev.scale p
  have hv : pt x ⬝ᵥ Matter.covector X x r = 0 := h.mixed r hr x
  refine ⟨⟨h.outgoing r hr x,h.incoming r hr x,?_⟩,by rw [dotProduct_comm,hv]⟩
  have hc := h.cone r hr x
  rw [X.square_eq p (h.J_tangent hr)] at hc
  rw [Matter.charge,reciprocal_metric (S := s) (Smooth.deviation_eq X p r x) hv]
  exact hc

variable {D : Gauge} {O : Observer}

def Covers (D : Gauge) (O : Observer) (a : ℝ) := ∀ x : Sph, a < D.tilted O 0 (pt x)

lemma Covers.above (hd : Covers D O a) {s : ℝ} (hs : 0 ≤ s) (x : Sph) :
    a < D.tilted O s (pt x) :=
  lt_of_lt_of_le (hd x) (div_le_div_of_nonneg_right
    ((D.rays (pt x)).radius.monotone hs) (O.fpos _).le)

include Y h in
theorem normalized (hd : Covers D O a) {s : ℝ} (hs : 0 ≤ s) :
    D.Normalized O (Y.expansion h) s :=
  fun x => geometry Y h x (hd.above hs x)

include Y h in
theorem dominant (hd : Covers D O a) {s : ℝ} (hs : 0 ≤ s) :
    D.Dominant O (Y.expansion h) (Radiation.fromFields X) s :=
  fun x => matter h x (hd.above hs x)

end SkyFamily

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
