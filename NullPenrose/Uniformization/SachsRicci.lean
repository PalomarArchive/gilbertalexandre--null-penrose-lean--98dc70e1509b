module

public import NullPenrose.Uniformization.SachsGauss
public import NullPenrose.Uniformization.SobolevMatchedGauss

/-!
# Contraction of the intrinsic Gauss tensor

The curvature in the moving frame contracts to the intrinsic
angular Ricci tensor. Its normal components vanish, so contraction
against the actual inverse screen metric gives the angular Gaussian
curvature divided by the squared radius.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


namespace Sachs


namespace Metric


open AngularFrame (D Smooth)

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma Γ_first (x : Sph) (k l : Idx) : ∑ j, pt x j * M.Γ r x j k l = 0 := by
  simp only [h.Γ_symm hr x _ k]
  exact h.Γ_zero hr x k l

lemma DΓ_first (x : Sph) (i k l : Idx) :
    ∑ j, pt x j * D i (fun y => M.Γ r y j k l) x = -M.Γ r x i k l := by
  let s := Sobolev.scale exponent
  have hg (j : Idx) : Smooth 1 (fun y => M.Γ r y j k l) :=
    (AngularFrame.smooth_pt 1).comp
      (((M.slice.sky_extends exponent r).sub extends_sphere).gamma_cont l j k)
  have hd := AngularFrame.D_sum i x (u := fun j y => pt y j * M.Γ r y j k l)
    (fun j => (AngularFrame.smooth_coord j 1).mul (hg j))
  have he : (fun y => ∑ j, pt y j * M.Γ r y j k l) = fun _ => 0 :=
    funext fun y => h.Γ_first hr y k l
  have hp : ∑ j, sphere i j (pt x) * M.Γ r x j k l = M.Γ r x i k l := by
    simp only [sphere,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum,
      h.Γ_first hr,mul_zero,sub_zero]
  have hm (j : Idx) : D i (fun y => pt y j * M.Γ r y j k l) x =
      sphere i j (pt x) * M.Γ r x j k l + pt x j * D i (fun y => M.Γ r y j k l) x := by
    rw [AngularFrame.D_mul i x (AngularFrame.smooth_coord j 1) (hg j),AngularFrame.D_coord]
  rw [he,AngularFrame.D_const] at hd
  simp only [hm,Finset.sum_add_distrib,hp] at hd
  exact eq_neg_of_add_eq_zero_right hd.symm

lemma deriv3_first (x : Sph) (i k l : Idx) :
    ∑ j, pt x j * deriv3 (gamma (M.slice.atRadius r - sphere)) i l j k (pt x) = 0 := by
  have he (j : Idx) : pt x j * deriv3 (gamma (M.slice.atRadius r-sphere)) i l j k (pt x) =
      pt x j * D i (fun y => M.Γ r y j k l) x +
      pt x l * (pt x j * M.Γ r x j k i) + pt x j * pt x j * M.Γ r x i k l +
      pt x k * (pt x j * M.Γ r x j i l) := by
    rw [D_Γ,deriv3]
    unfold Γ
    ring
  have hu : ∑ l, pt x l * pt x l = 1 := pt_dot_self x
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,h.DΓ_first hr,
    h.Γ_first hr,hu,mul_zero,add_zero,one_mul,neg_add_cancel]

lemma square_first (x : Sph) (j l : Idx) :
    ∑ i, pt x i * ricciSquare (gamma (M.slice.atRadius r - sphere)) l i j (pt x) = 0 := by
  have he (i m : Idx) : pt x i * (M.Γ r x l m l * M.Γ r x i j m -
      M.Γ r x j m l * M.Γ r x i l m) =
      M.Γ r x l m l * (pt x i * M.Γ r x i j m) -
        M.Γ r x j m l * (pt x i * M.Γ r x i l m) := by ring
  change ∑ i, pt x i * (∑ m, (M.Γ r x l m l * M.Γ r x i j m -
    M.Γ r x j m l * M.Γ r x i l m)) = 0
  simp only [Finset.mul_sum,he]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,h.Γ_first hr,mul_zero,sub_zero,
    Finset.sum_const_zero]

lemma ricci_first (x : Sph) (j : Idx) :
    ∑ i, pt x i * ricci (M.slice.atRadius r-sphere) i j (pt x) = 0 := by
  let s := Sobolev.scale exponent
  have hs : ∑ i, pt x i * sphere i j (pt x) = 0 :=
    (extends_sphere (n := 2)).normal round_covariant x j
  have he (i : Idx) : pt x i * ricci (M.slice.atRadius r-sphere) i j (pt x) =
      pt x i * sphere i j (pt x) + ∑ l, pt x i *
        (deriv3 (gamma (M.slice.atRadius r-sphere)) l l i j (pt x) -
         deriv3 (gamma (M.slice.atRadius r-sphere)) j l i l (pt x) +
         ricciSquare (gamma (M.slice.atRadius r-sphere)) l i j (pt x)) := by
    rw [ricci,mul_add,Finset.mul_sum]
  simp only [he,Finset.sum_add_distrib,hs,zero_add]
  rw [Finset.sum_comm]
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    h.deriv3_first hr,h.square_first hr,sub_zero,add_zero,Finset.sum_const_zero]

lemma deriv3_symm (x : Sph) (l i j k : Idx) :
    deriv3 (gamma (M.slice.atRadius r - sphere)) i l j k (pt x) =
    deriv3 (gamma (M.slice.atRadius r - sphere)) i l k j (pt x) := by
  have hd := congrArg (fun u => D i u x) (show (fun y => M.Γ r y j k l) =
    fun y => M.Γ r y k j l from funext fun y => congrFun (h.Γ_symm hr y j k) l)
  rw [M.D_Γ,M.D_Γ] at hd
  have hs (l j k : Idx) : gamma (M.slice.atRadius r - sphere) l j k (pt x) =
      gamma (M.slice.atRadius r - sphere) l k j (pt x) := congrFun (h.Γ_symm hr x j k) l
  rw [deriv3,deriv3,hd,hs i j k,hs l i k,hs l j i]
  ring

lemma intrinsic_delta (x : Sph) (l i j : Idx) :
    M.intrinsicTerm r x l j i l - M.intrinsicTerm r x j l i l =
      deriv3 (gamma (M.slice.atRadius r-sphere)) l l i j (pt x) -
        deriv3 (gamma (M.slice.atRadius r-sphere)) j l i l (pt x) +
          ricciSquare (gamma (M.slice.atRadius r-sphere)) l i j (pt x) := by
  rw [intrinsicTerm,intrinsicTerm,h.deriv3_symm hr x l l j i,h.deriv3_symm hr x l j l i,
    h.Γ_symm hr x j i,h.Γ_symm hr x l i,ricciSquare,Finset.sum_sub_distrib]
  unfold Γ
  ring

lemma intrinsic_trace (x : Sph) (i j : Idx) :
    ∑ l, M.intrinsic r x l j i l = ricci (M.slice.atRadius r-sphere) i j (pt x) := by
  have hs : sphere j i (pt x) = sphere i j (pt x) := by simp [sphere,eq_comm,mul_comm]
  simp only [intrinsic,h.intrinsic_delta hr,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,SkyChart.sphere_trace,SkyChart.sphere_project,ricci,hs]
  ring

theorem qInv_ricci (x : Sph) :
    ∑ j, ∑ k, M.qInv r x j k * ricci (M.slice.atRadius r-sphere) k j (pt x) =
      2 * gauss (M.slice.atRadius r-sphere) x / r ^ 2 := by
  have he (i j : Idx) :
      Ambient.inverse (M.slice.atRadius r-sphere) i j (pt x) *
        ricci (M.slice.atRadius r-sphere) i j (pt x) =
      co M.slice r x j i * ricci (M.slice.atRadius r-sphere) i j (pt x) +
        pt x j * (pt x i * ricci (M.slice.atRadius r-sphere) i j (pt x)) := by
    rw [RegularMetric.inverse_eq,h.metric.co_symm hr]
    ring
  rw [gauss,Finset.sum_comm (f := fun i j => Ambient.inverse _ i j _ * ricci _ i j _)]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,h.ricci_first hr,mul_zero,
    add_zero,qInv,div_mul_eq_mul_div,← Finset.sum_div]
  ring

lemma screen_trace (x : Sph) (j k : Idx) :
    M.screenRic r x j k = ricci (M.slice.atRadius r-sphere) k j (pt x) +
      M.second r x j k * (2/r) + M.outgoing r x j k * M.pressure r x -
        (∑ i, M.second r x i k * M.B r x j i) -
        (∑ i, M.outgoing r x i k * M.C r x j i) := by
  simp only [screenRic,h.gauss_equation hr,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,h.intrinsic_trace hr,h.B_trace hr,C_trace]

omit h hr in
lemma mixed_trace (M : Metric) (r : ℝ) (x : Sph) (U V : Idx → V3) :
    (∑ j, ∑ k, M.qInv r x j k * (∑ i, U i k * V j i)) =
      ∑ j, ∑ i, M.liftForm r x (U i) j * V j i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum,liftForm,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem gauss_trace (x : Sph) :
    (∑ j, ∑ k, M.qInv r x j k * M.screenRic r x j k) / 2 =
      gauss (M.slice.atRadius r-sphere) x / r ^ 2 +
      2 / r * M.pressure r x - ∑ i, ∑ j, M.C r x i j * M.B r x j i := by
  have hb : ∑ j, ∑ k, M.qInv r x j k * M.outgoing r x j k = 2 / r := h.B_trace hr x
  have hc : ∑ j, ∑ k, M.qInv r x j k * M.second r x j k = M.pressure r x := C_trace _ _ _
  have he : ∑ j, ∑ i, M.B r x i j * M.C r x j i =
      ∑ i, ∑ j, M.C r x i j * M.B r x j i := by
    simp only [mul_comm (M.B r x _ _)]
  simp only [h.screen_trace hr,mul_sub,mul_add,
    ← mul_assoc (M.qInv _ _ _ _) (M.second _ _ _ _),
    ← mul_assoc (M.qInv _ _ _ _) (M.outgoing _ _ _ _),
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,h.qInv_ricci hr,hb,hc]
  rw [mixed_trace M r x (M.second r x) (M.B r x),
    mixed_trace M r x (M.outgoing r x) (M.C r x)]
  change (2 * gauss _ _ / r ^ 2 + M.pressure r x * (2/r) + 2/r * M.pressure r x -
    (∑ j, ∑ i, M.C r x i j * M.B r x j i) - (∑ j, ∑ i, M.B r x i j * M.C r x j i)) / 2 = _
  rw [he,Finset.sum_comm (f := fun j i => M.C r x i j * M.B r x j i)]
  ring

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
