module

public import NullPenrose.Uniformization.BondiMixedOptics

/-!
# Projected covariant derivatives in a round frame

We evaluate fully contracted ambient derivatives on tangent triples.
The normal correction terms vanish on these triples. The contraction
of the ambient Christoffel difference gives exactly the Levi-Civita
difference of the screen metric in a round normal frame.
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

open Luminosity Ambient NullPenrose.Potential.Schauder

def along (T : Three) (x d : V3) := Smooth.matrix (fun j i => ∑ k, d k * T k i j x)

def triple (T : Three) (x d w v : V3) := along T x d v ⬝ᵥ w

lemma along_apply (T : Three) (x d v : V3) (i : Idx) :
    along T x d v i = ∑ j, (∑ k, d k * T k i j x) * v j := rfl

lemma triple_eq (T : Three) (x d w v : V3) :
    triple T x d w v = ∑ i, (∑ j, (∑ k, d k * T k i j x) * v j) * w i := rfl

lemma triple_order (T : Three) (x d w v : V3) :
    triple T x d w v = ∑ i, ∑ j, ∑ k, d k * w i * v j * T k i j x := by
  simp only [triple_eq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma axes_sum (v : V3) : ∑ i, v i • basis i = v := by
  ext j
  simp [basis,Pi.single_apply,Finset.sum_apply]

lemma tangent_sum (f : V3 → ℝ) (x d : V3) :
    ∑ i, d i * Sobolev.tangentD i f x = fderiv ℝ f x (CK.project x d) := by
  conv_rhs => rw [← axes_sum d]
  simp only [map_sum,map_smul,smul_eq_mul,Sobolev.tangentD]

lemma matrix_apply (M : End3) (v : V3) (i : Idx) :
    ∑ j, M (basis j) i * v j = M v i := by
  conv_rhs => rw [← axes_sum v]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

variable {p : Sph} {H : Two} {M : V3 → End3} {d w v : V3}

def Entries (H : Two) (M : V3 → End3) :=
  ∀ (i j : Idx) (y : Sph), H i j (pt y) = M (pt y) (basis j) i

lemma Entries.derivative (he : Entries H M) (hh : ∀ i j, ContDiff ℝ 1 (H i j))
    (hm : DifferentiableAt ℝ M (pt p)) (hd : d ⬝ᵥ pt p = 0) (i j : Idx) :
    fderiv ℝ (H i j) (pt p) d = fderiv ℝ M (pt p) d (basis j) i := by
  have hc := (CK.coord i).hasFDerivAt.comp (pt p)
    (hm.hasFDerivAt.clm_apply (hasFDerivAt_const (basis j) (pt p)))
  rw [tangent_congr (he i j) ((hh i j).differentiable one_ne_zero _) hc.differentiableAt hd,
    hc.fderiv]
  simp only [ContinuousLinearMap.comp_zero,zero_add]
  rfl

lemma contracted_deriv (he : Entries H M) (hh : ∀ i j, ContDiff ℝ 1 (H i j))
    (hm : DifferentiableAt ℝ M (pt p)) (hd : d ⬝ᵥ pt p = 0) (i j : Idx) :
    ∑ k, d k * Ambient.deriv H k i j (pt p) =
      fderiv ℝ M (pt p) d (basis j) i +
        pt p i * (∑ k, d k * H k j (pt p)) + pt p j * (∑ k, d k * H i k (pt p)) := by
  simp only [Ambient.deriv,mul_add,Finset.sum_add_distrib,tangent_sum]
  rw [project_eq ((dotProduct_comm _ _).trans hd),he.derivative hh hm hd]
  simp only [Finset.mul_sum,mul_left_comm (pt p i),mul_left_comm (pt p j)]

lemma triple_deriv (he : Entries H M) (hh : ∀ i j, ContDiff ℝ 1 (H i j))
    (hm : DifferentiableAt ℝ M (pt p)) (hd : d ⬝ᵥ pt p = 0)
    (hw : w ⬝ᵥ pt p = 0) (hv : v ⬝ᵥ pt p = 0) :
    triple (Ambient.deriv H) (pt p) d w v = fderiv ℝ M (pt p) d v ⬝ᵥ w := by
  have hi (i : Idx) :
      ∑ j, (∑ k, d k * Ambient.deriv H k i j (pt p)) * v j =
        fderiv ℝ M (pt p) d v i + pt p i * (∑ j, (∑ k, d k * H k j (pt p)) * v j) := by
    have hx : ∑ j, pt p j * v j = 0 := (dotProduct_comm _ _).trans hv
    have hc (j : Idx) : pt p j * (∑ k, d k * H i k (pt p)) * v j =
        pt p j * v j * (∑ k, d k * H i k (pt p)) := by ring
    simp only [contracted_deriv he hh hm hd,add_mul,Finset.sum_add_distrib,matrix_apply,hc]
    rw [← Finset.sum_mul,hx,zero_mul,add_zero,Finset.mul_sum]
    simp only [mul_assoc,Finset.sum_mul,Finset.mul_sum]
  rw [triple_eq]
  simp only [hi,add_mul,Finset.sum_add_distrib]
  have hx : ∑ i, pt p i * w i = 0 := (dotProduct_comm _ _).trans hw
  set A := ∑ j, (∑ k, d k * H k j (pt p)) * v j
  simp_rw [show ∀ i, pt p i * A * w i = pt p i * w i * A from fun _ => by ring]
  rw [← Finset.sum_mul,hx,zero_mul,add_zero]
  rfl

def lowered (H : Two) : Three := fun l i j => Ambient.lower H i l j

def symbols (H : Two) : Three := fun l i j => gamma H i l j

lemma triple_lower (H : Two) (x d w v : V3) :
    triple (lowered H) x d w v =
      (triple (Ambient.deriv H) x d v w + triple (Ambient.deriv H) x v d w -
        triple (Ambient.deriv H) x w d v) / 2 := by
  have he : ∀ i j k,
      d k * w i * v j * lowered H k i j x =
        (d k * v j * w i * Ambient.deriv H k j i x +
         v j * d k * w i * Ambient.deriv H j k i x -
         w i * d k * v j * Ambient.deriv H i k j x) / 2 := by
    intro i j k
    rw [lowered,Ambient.lower]
    ring
  simp only [triple_order,he,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  congr 2
  · congr 1
    · rw [Finset.sum_comm]
    · conv_lhs => arg 2; ext; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    conv_lhs => arg 2; ext; rw [Finset.sum_comm]
    rw [Finset.sum_comm]

def covector (H : Two) (x w : V3) : V3 :=
  fun b => ∑ i, Ambient.inverse H i b x * w i

lemma triple_symbols (H : Two) (x d w v : V3) :
    triple (symbols H) x d w v = triple (lowered H) x d (covector H x w) v := by
  have he (i j k : Idx) : d k * w i * v j * symbols H k i j x =
      ∑ b, d k * (Ambient.inverse H i b x * w i) * v j * lowered H k b j x := by
    rw [symbols,gamma,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lowered]
    ring
  rw [triple_order,triple_order]
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext
    arg 2
    ext
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [covector,Finset.mul_sum,Finset.sum_mul]

variable {α : Exponent} [FunctionScale α] {A : Sky.M} {G : Two}

lemma covector_eq (hg : Extends 2 A G) {B : End3} (he : B = mat (A-round) p)
    (hw : w ⬝ᵥ pt p = 0) :
    covector (G - sphere) (pt p) w = reciprocal B w := by
  rw [reciprocal_metric he ((dotProduct_comm _ _).trans hw)]
  have hG := hg.sub extends_sphere
  ext i
  simp only [covector,hG.inverse_eq,inverseEntry_applied A p w hw]

lemma triple_sum (T : Three) (x d w v : V3) {U : Fin 2 → V3} (F : Frame (U 0) (U 1) x)
    (hw : w ⬝ᵥ x = 0) :
    triple T x d w v = ∑ i, (w ⬝ᵥ U i) * triple T x d (U i) v := by
  simp only [triple,Fin.sum_univ_two]
  rw [F.dot_eq _ w,hw]
  ring

variable {S : Expansion} {t : ℝ} {U : Fin 2 → V3}

def skyMetric (S : Expansion) (t : ℝ) (x : V3) := angular x (S.A (t,x))

lemma skyMetric_diff (ha : ScaledOrder 1 5 S.A) (t : ℝ) (x : V3) :
    DifferentiableAt ℝ (skyMetric S t) x :=
  ((projection (k := 1)).differentiable one_ne_zero x).add
    ((ha.diff (t,x)).comp x ((differentiableAt_const t).prodMk differentiableAt_id))

lemma unscaled_gradient (ha : ScaledOrder 1 5 S.A) (U : Fin 2 → V3) (t : ℝ) (x : V3) :
    gradient U (screen S) t x = fun i => t^2 • rawJet U (skyMetric S t) x i := by
  have he : cut (screen S) t = fun y => t^2 • skyMetric S t y := rfl
  funext i
  rw [gradient,rawJet,he,fderiv_fun_const_smul (skyMetric_diff ha _ _),smul_apply,block_smul]
  rfl

lemma unscaled_levi {g : M2} (hg : g.det ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (dg : Momentum.Jet) :
    leviCivita (c • g) (fun i => c • dg i) = leviCivita g dg := by
  funext i
  ext j k
  simp only [leviCivita,Matrix.of_apply,inverse_smul hg hc, Matrix.smul_apply,
    smul_eq_mul,Fin.sum_univ_two]
  field_simp

lemma unscaled_christoffel (F : Frame (U 0) (U 1) (pt p))
    (ha : ScaledOrder 1 5 S.A) (ht : 0 < t) (hm : Riemannian p (S.A (t,pt p))) :
    christoffel U S t (pt p) =
      leviCivita (block U (skyMetric S t (pt p))) (rawJet U (skyMetric S t) (pt p)) := by
  rw [christoffel,unscaled_gradient ha,values,screen,block_smul]
  exact unscaled_levi ((hm.block_det F).trans_ne one_ne_zero) (sq_pos_of_pos ht).ne' _

lemma inverse_applied (F : Frame (U 0) (U 1) (pt p))
    (hm : Riemannian p (S.A (t,pt p))) (j k : Fin 2) :
    reciprocal (S.A (t,pt p)) (U j) ⬝ᵥ U k =
      (ShearedFit.inverse (block U (skyMetric S t (pt p)))) j k := by
  have he : reciprocal (S.A (t,pt p)) (U j) ⬝ᵥ U k =
      reciprocal (S.A (t,pt p)) (U k) ⬝ᵥ U j := by
    rw [reciprocal_apply,reciprocal_apply,correction_apply,correction_apply,
      sub_dotProduct,sub_dotProduct,sub_dotProduct,sub_dotProduct,smul_dotProduct,
      smul_dotProduct,hm.symm,dotProduct_comm (U j)]
  rw [he]
  exact congrArg (fun M : M2 => M j k) (reciprocal_matrix F hm)

lemma triple_symmetric {D : Bondi.Gradient} (hD : ClassicalGradient D)
    (hg : Extends 2 A G) (hA : Sky.Covariant A) (p : Sph) (d w v : V3) :
    triple (Ambient.deriv G) (pt p) d w v = triple (Ambient.deriv G) (pt p) d v w := by
  rw [triple_order,triple_order,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Ambient.deriv_symm hD hg hA p k i j]
  ring

lemma triple_christoffel {D : Bondi.Gradient} (hD : ClassicalGradient D)
    (hg : Extends 2 A G) (hA : Sky.Covariant A)
    (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A)
    (he : Entries G (skyMetric S t)) (i j k : Fin 2) :
    let dg := rawJet U (skyMetric S t) (pt p)
    triple (lowered (G - sphere)) (pt p) (U i) (U j) (U k) =
      (dg i j k + dg k j i - dg j i k) / 2 := by
  have hj (u a b : V3) : triple (Ambient.deriv (G - sphere)) (pt p) u a b =
      triple (Ambient.deriv G) (pt p) u a b := by
    simp only [triple_order,Ambient.deriv_sub_sphere hg]
  have hd := skyMetric_diff ha t (pt p)
  have hp := axis_tangent F
  rw [triple_lower,hj,hj,hj,triple_symmetric hD hg hA p (U i) (U k) (U j),
    triple_symmetric hD hg hA p (U k) (U i) (U j),
    triple_deriv he hg.at_one.smooth hd (hp i) (hp j) (hp k),
    triple_deriv he hg.at_one.smooth hd (hp k) (hp j) (hp i),
    triple_deriv he hg.at_one.smooth hd (hp j) (hp i) (hp k)]
  rfl

lemma connection_frame {D : Bondi.Gradient} (hD : ClassicalGradient D)
    (hg : Extends 2 A G) (hA : Sky.Covariant A)
    (F : Frame (U 0) (U 1) (pt p)) (ha : ScaledOrder 1 5 S.A) (ht : 0 < t)
    (hm : Riemannian p (S.A (t,pt p))) (he : Entries G (skyMetric S t))
    (hb : S.A (t,pt p) = mat (A-round) p) (i : Fin 2) :
    block U (along (symbols (G - sphere)) (pt p) (U i)) = christoffel U S t (pt p) i := by
  rw [unscaled_christoffel F ha ht hm]
  ext j k
  change triple (symbols (G - sphere)) (pt p) (U i) (U j) (U k) = _
  rw [triple_symbols,covector_eq hg hb (axis_tangent F j),triple_sum _ _ _ _ _ F
    (hm.dual_tangent (axis_tangent F j))]
  simp_rw [inverse_applied F hm,triple_christoffel hD hg hA F ha he]
  simp only [leviCivita,Matrix.of_apply,Fin.sum_univ_two]
  ring

variable {X : Luminosity.Fields} {e : Ex} {a : ℝ}
    (Y : Smooth.Orders X) (h : X.Solves e a)

lemma geometry (ht : a < t) : Geometry (Y.expansion h) t := by
  intro x
  filter_upwards [lt_mem_nhds ht] with r hr
  exact SkyFamily.geometry Y h x hr

lemma metric_entries (ht : a < t) :
    Entries (X.g.atRadius t) (skyMetric (Y.expansion h) t) := by
  let s := Sobolev.scale e
  intro i j y
  change (X.g i j).atPoint t y = SkyFamily.metric X y t (basis j) i
  rw [SkyFamily.metric_eq _ e,mat_basis,h.symm t ht y i j]
  exact (X.g.sky_extends e t).eq j i y

lemma shear_entries (ht : a < t) :
    Entries (Ambient.raise (X.g.atRadius t - sphere) (X.g.dot.atRadius t))
      (fun y => (2:ℝ) • (Y.expansion h).σ t y) := by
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
    (ha : ScaledOrder 1 5 (Y.expansion h).A) (ht : a < t) (i : Fin 2) :
    block U (along (symbols (X.g.atRadius t - sphere)) (pt p) (U i)) =
      christoffel U (Y.expansion h) t (pt p) i := by
  let s := Sobolev.scale e
  exact connection_frame (classical_sobolev e) (X.g.sky_extends e t) (h.covariant ht)
    F ha (h.positive.trans ht) (SkyFamily.geometry Y h p ht) (metric_entries Y h ht)
    (Smooth.deviation_eq X e t p) i

end Mixed

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
