module

public import NullPenrose.Uniformization.BondiMixedTransport
public import NullPenrose.Uniformization.BondiAboveGeometry

/-!
# Optical and mixed equations above a nonconstant initial cut

The geometric identities depend only on the area and tangency gauge.
The mixed field equation is used at the physical point of each ray,
regardless of whether other points at the same radius lie in the sheet.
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
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian

namespace Mixed
namespace OnGraph

open Luminosity Ambient NullPenrose.Potential.Schauder

variable {p : Sph} {U : Fin 2 → V3}
  {X : Luminosity.Fields} {e : Ex} {a t : ℝ} (Y : Smooth.Orders X)
  (h : X.Kinematics e a)
lemma geometry (ht : a < t) : Geometry (Y.expansion h.solves) t := by
  intro x
  filter_upwards [lt_mem_nhds ht] with r hr
  exact h.geometry Y x hr

lemma metric_entries (ht : a < t) :
    Entries (X.g.atRadius t) (skyMetric (Y.expansion h.solves) t) := by
  let s := Sobolev.scale e
  intro i j y
  change (X.g i j).atPoint t y = SkyFamily.metric X y t (basis j) i
  rw [SkyFamily.metric_eq _ e,mat_basis,h.symm t ht y i j]
  exact (X.g.sky_extends e t).eq j i y

lemma shear_entries (ht : a < t) :
    Entries (Ambient.raise (X.g.atRadius t - sphere) (X.g.dot.atRadius t))
      (fun y => (2:ℝ) • (Y.expansion h.solves).σ t y) := by
  let s := Sobolev.scale e
  intro i j y
  change _ = ((2:ℝ) • optical (Smooth.deviation X (t,pt y))
    (rate (Smooth.deviation X) (t,pt y))) (basis j) i
  rw [Smooth.deviation_eq _ e,rate,Smooth.deviation_derivative _ e]
  change _ = ((2:ℝ) • optical (mat (X.g.sky e t - round) y)
    (mat (X.g.dot.sky e t) y)) (basis j) i
  rw [optical_mat (h.deriv_covariant ht),smul_apply,Pi.smul_apply,smul_eq_mul,mat_basis]
  linarith only [Ambient.raise_shear (X.g.sky_extends e t) (X.g.dot.sky_extends e t).at_one
    (h.deriv_covariant ht) i j y]

theorem connection_fields (F : Frame (U 0) (U 1) (pt p))
    (ha : ScaledOrder 1 5 (Y.expansion h.solves).A) (ht : a < t) (i : Fin 2) :
    block U (along (symbols (X.g.atRadius t - sphere)) (pt p) (U i)) =
      christoffel U (Y.expansion h.solves) t (pt p) i := by
  let s := Sobolev.scale e
  exact connection_frame (classical_sobolev e) (X.g.sky_extends e t) (h.covariant ht)
    F ha (h.positive.trans ht) (h.geometry Y p ht) (metric_entries Y h ht)
    (Smooth.deviation_eq X e t p) i

include h in
lemma normal_symbols (ht : a < t) (p : Sph) :
    along (symbols (X.g.atRadius t - sphere)) (pt p) (pt p) = 0 := by
  let s := Sobolev.scale e
  apply ext_basis
  intro i j
  rw [along_basis]
  exact Ambient.gamma_normal_second (classical_sobolev e)
    ((X.g.sky_extends e t).sub extends_sphere) (perturbation (h.covariant ht)) p i j

lemma normal_shape (ha : ScaledOrder 1 5 (Y.expansion h.solves).A) (ht : a < t) (p : Sph) :
    along (shapeDerivative (X.g.atRadius t) (X.g.dot.atRadius t)) (pt p) (pt p) = 0 := by
  let R := Ambient.raise (X.g.atRadius t - sphere) (X.g.dot.atRadius t)
  have hm := geometry Y h ht p
  have he : array R (pt p) = (2:ℝ) • (Y.expansion h.solves).σ t (pt p) :=
    (shear_entries Y h ht).array_eq p
  have hn : array R (pt p) (pt p) = 0 := by rw [he,smul_apply,shear_normal ha hm,smul_zero]
  have hs : ∀ v, array R (pt p) v ⬝ᵥ pt p = 0 := by
    intro v
    rw [he,smul_apply,smul_dotProduct,shear_tangent ha hm,smul_zero]
  unfold R at hn hs
  rw [along_product]
  simp only [normal_deriv hn hs,normal_symbols h ht p,ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero,add_zero,sub_zero,smul_zero]

lemma projected_raise (F : Frame (U 0) (U 1) (pt p))
    (ha : ScaledOrder 1 5 (Y.expansion h.solves).A) (ht : a < t) (i : Fin 2) :
    block U (along (Ambient.deriv (Ambient.raise (X.g.atRadius t - sphere)
      (X.g.dot.atRadius t))) (pt p) (U i)) =
      (2:ℝ) • rawJet U ((Y.expansion h.solves).σ t) (pt p) i := by
  let s := Sobolev.scale e
  have hv := shear_diff ha t (pt p)
  have hR := Ambient.raise_cont ((X.g.sky_extends e t).sub extends_sphere)
    (X.g.dot.sky_extends e t).at_one
  ext j k
  have he := triple_deriv (shear_entries Y h ht) hR (hv.const_smul (2:ℝ))
    (axis_tangent F i) (axis_tangent F j) (axis_tangent F k)
  rw [fderiv_fun_const_smul hv,smul_apply,smul_apply,smul_dotProduct] at he
  exact he

theorem projected_shape (F : Frame (U 0) (U 1) (pt p))
    (ha : ScaledOrder 1 5 (Y.expansion h.solves).A) (ht : a < t) (i : Fin 2) :
    block U (along (shapeDerivative (X.g.atRadius t) (X.g.dot.atRadius t)) (pt p) (U i)) =
      covariantShape (block U ((Y.expansion h.solves).σ t (pt p)))
        (rawJet U ((Y.expansion h.solves).σ t) (pt p))
        (christoffel U (Y.expansion h.solves) t (pt p)) i := by
  have hm := geometry Y h ht p
  have he := (shear_entries Y h ht).array_eq p
  rw [along_product]
  rw [he,ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp,
    block_smul,block_sub,block_add,block_smul,block_smul,
    block_comp F _ _ (fun j => shear_tangent ha hm (U j)),
    block_comp_left F _ _ (shear_normal ha hm),projected_raise Y h F ha ht,
    connection_fields Y h F ha ht,covariantShape]
  module

theorem divergence_fields (F : Frame (U 0) (U 1) (pt p))
    (ha : ScaledOrder 1 5 (Y.expansion h.solves).A) (ht : a < t) (j : Fin 2) :
    (fun i => X.divShear t i (pt p)) ⬝ᵥ U j =
      sourceCodazzi U (Y.expansion h.solves) t (pt p) j := by
  have hn := normal_shape Y h ha ht p
  have he : contraction (shapeDerivative (X.g.atRadius t) (X.g.dot.atRadius t))
      (pt p) (U j) (pt p) = 0 := by rw [contraction_apply,hn,zero_apply]
  rw [Luminosity.Fields.divShear,shear_div_trace,trace3_frame F he,
    codazzi_shear F ha (h.positive.trans ht) (geometry Y h ht)]
  simp_rw [contraction_apply,← projected_shape Y h F ha ht,Fin.sum_univ_two]
  rfl

variable {C : Cut} (s : X.SolvesAbove e C a)

theorem source_balance (F : Frame (U 0) (U 1) (pt p))
    (ha : ScaledOrder 1 5 (Y.expansion s.solves).A) (hr : C.radius (pt p) ≤ t) (j : Fin 2) :
    SourceBalance (Y.expansion s.solves) (Radiation.fromFields X) t p U j := by
  have ht := s.lower hr
  have ht' := s.positive.trans ht
  have he : fderiv ℝ (fun v => (Y.expansion s.solves).κ (t,v)) (pt p) (U j) =
      (fun i => Sobolev.tangentD i (X.kappa t) (pt p)) ⬝ᵥ U j := by
    rw [dotProduct_comm,dotProduct,tangent_sum,
      project_eq ((dotProduct_comm _ _).trans (axis_tangent F j))]
    rfl
  rw [SourceBalance,← divergence_fields Y s.toKinematics F ha ht,he]
  change rate (Smooth.connection X) (t,pt p) ⬝ᵥ U j +
    2/t * (Smooth.connection X (t,pt p) ⬝ᵥ U j) = _
  simp only [dotProduct,connection_rate,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (X.w.dot i).atPoint t p * U j i + 2 / t * ((X.w i).atPoint t p * U j i) =
    -(X.divShear t i (pt p) * U j i) + Sobolev.tangentD i (X.kappa t) (pt p) * U j i +
      (X.J i).atPoint t p * U j i
  apply (mul_left_cancel₀ (pow_ne_zero 2 ht'.ne'))
  field_simp
  apply (mul_left_cancel₀ ht'.ne')
  linear_combination U j i * s.connection t p hr i

end OnGraph
end Mixed

open RN Luminosity NullPenrose.Potential.Schauder

namespace OnGraph

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (O : Observer) (Y : Smooth.Orders X)
  (h : X.SolvesAbove p C a) (d : SkyFamily.Differentiated X)

theorem rays :
    Rays O (SkyFamily.affine C O Y h.solves d) (Y.expansion h.solves) (Radiation.fromFields X) where
  chart := C.chart O (S := Y.expansion h.solves) d.toOrders.kappa
  order := by
    have hm : ScaledOrder 1 5 (fun z => fun i j => SkyFamily.perturb X i j z) :=
      ScaledOrder.pi fun i => ScaledOrder.pi fun j => d.metric i j
    exact hm.linear Smooth.matrix
  calibrated := C.calibrated O (S := Y.expansion h.solves) d.toOrders.kappa
  metric t ht x := by
    filter_upwards [lt_mem_nhds (h.lower (h.tilted O Y d ht x))] with r hr
    exact h.geometry Y x hr
  endMetric x := by
    filter_upwards [eventually_gt_atTop a] with r hr
    exact h.geometry Y x hr
  matter _ hs := h.dominant Y (h.tilted O Y d le_rfl) hs
  radial _ hs x := h.kappa_eq x (h.lower (h.tilted O Y d hs.le x))

theorem local_mixed : LocalMixed C O Y h.solves d := by
  have H := rays C O Y h d
  apply Mixed.equation H (SkyFamily.regular Y h.solves)
  intro ω t ht i
  exact Mixed.OnGraph.source_balance Y h (frameAt_frame O ω) H.order
    (h.tilted O Y d ht.le _) i

def data := (rays C O Y h d).smoothData

theorem area : (data C O Y h d).area = C.areaRadius :=
  (rays C O Y h d).area_eq C.positive_area.le
    (C.boosted_area O (S := Y.expansion h.solves) d.toOrders.kappa)

lemma cross (hc : SkyFamily.LocalCross C O Y h.solves d) :
    (SkyFamily.affine C O Y h.solves d).Cross O (Y.expansion h.solves)
      (Radiation.fromFields X) :=
  Gauge.cross (SkyFamily.regular Y h.solves)
    (fun _ hs => (rays C O Y h d).normalized hs)
    (rays C O Y h d).matter (fun _ hs => C.levels O d.toOrders.kappa hs) hc

theorem energy (hc : SkyFamily.LocalCross C O Y h.solves d) :
    (data C O Y h d).energy = (action O (Rest.momentum Y.m)).1 := by
  have hz := SkyFamily.regular Y h.solves
  exact (rays C O Y h d).energy_eq hz ((cross C O Y h d hc).complete_balance hz
    (d.bounds Y h.solves) (Radiation.decay Y)).2

theorem laws (hc : SkyFamily.LocalCross C O Y h.solves d) :
    (data C O Y h d).toComplete.Laws := by
  have hz := SkyFamily.regular Y h.solves
  have he := (cross C O Y h d hc).complete_balance hz (d.bounds Y h.solves) (Radiation.decay Y)
  exact (rays C O Y h d).laws hz (local_mixed C O Y h d) he.1 he.2.int

theorem pressure_boost (y : V3) (hy : y ∈ S2) :
    (data C O Y h d).p y = (SkyFamily.affine C O Y h.solves d).scale O 0 (O.x y) *
      C.pressure (Y.expansion h.solves) (O.x y) := by
  let x : Sph := ⟨WithLp.toLp 2 (O.x y),
    mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one (O.xp hy))⟩
  exact C.pressure_initial _ O d.toOrders.kappa (SkyFamily.regular Y h.solves) x

theorem initial_pressure (hp : ∀ x : Sph, 0 ≤ C.pressure (Y.expansion h.solves) (pt x)) :
    (data C O Y h d).InitialPressure := by
  intro y hy
  rw [pressure_boost _ _ _ _ _ _ hy]
  let x : Sph := ⟨WithLp.toLp 2 (O.x y),
    mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one (O.xp hy))⟩
  exact mul_nonneg ((SkyFamily.affine C O Y h.solves d).scale_pos _ _ _).le (hp x)

end OnGraph

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
