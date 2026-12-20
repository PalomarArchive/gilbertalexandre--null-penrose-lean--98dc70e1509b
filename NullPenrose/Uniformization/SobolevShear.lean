module

public import NullPenrose.Uniformization.SobolevDivergence

/-!
# Divergence of the angular shear

The endomorphism `S = h⁻¹ h'/2` is obtained by raising a slot of
the radial metric derivative. Its covariant derivative uses the angular
Levi-Civita connection. Applying the product rule to the raised slot
gives the divergence tested in the connection equation.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Ambient

noncomputable section

open MeasureTheory Filter Topology
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Sobolev

variable {α : Exponent} [S : FunctionScale α]
variable {D : Gradient} {A B T : M} {G H L : Two}

/-- The mixed endomorphism before division by two. -/
def raise (H L : Two) (i j : Idx) (v : V3) :=
  ∑ k, inverse H k i v * L j k v

lemma raise_cont (h : Extends 2 T H) (hL : Extends 1 B L) (i j : Idx) :
    ContDiff ℝ 1 (raise H L i j) :=
  ContDiff.sum (fun k _ => (h.at_one.inverse_cont k i).mul (hL.smooth j k))

lemma raise_eq (h : Extends 2 T H) (hL : Extends 1 B L) (i j : Idx) (x : Sph) :
    raise H L i j (pt x) = raised T B x i j := by
  simp only [raise, raised, h.inverse_eq, hL.eq]

lemma raise_shear (h : Extends 2 A G) (hL : Extends 1 B L) (hb : Covariant B)
    (i j : Idx) (x : Sph) :
    raise (G-sphere) L i j (pt x) / 2 = shear A B (j,i) x := by
  rw [raise_eq (h.sub extends_sphere) hL, raised_shear A hb]
  ring

lemma raise_derivative (h : Extends 2 T H) (hL : Extends 1 B L)
    (x : Sph) (l i j : Idx) :
    tangentD l (raise H L i j) (pt x) =
      ∑ k, (tangentD l (adj H k i) (pt x) * L j k (pt x) +
        inverse H k i (pt x) * tangentD l (L j k) (pt x)) := by
  let F (k : Idx) := inverse H k i * L j k
  have hF (k : Idx) : ContDiff ℝ 1 (F k) := (h.at_one.inverse_cont k i).mul (hL.smooth j k)
  change tangentD l (fun v => ∑ k, F k v) (pt x) = _
  rw [tangentD_sum l F hF]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold F
  rw [tangentD_mul l (h.at_one.inverse_cont k i) (hL.smooth j k), inverse_deriv]

lemma raise_adj (H L : Two) (x : Sph) (l j : Idx) :
    ∑ k, adj H k l (pt x) * L j k (pt x) =
      raise H L l j (pt x) - L j l (pt x) := by
  simp only [raise, inverse, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_sub_cancel_left]

theorem covariant_raise (h : Extends 2 T H) (ht : Covariant T)
    (hL : Extends 1 B L) (hb : Covariant B) (x : Sph) (l i j : Idx) :
    deriv (raise H L) l i j (pt x) =
      ∑ k, (deriv (adj H) l k i (pt x) * L j k (pt x) +
        inverse H k i (pt x) * deriv L l j k (pt x)) := by
  have hn : ∑ k, pt x k * L j k (pt x) = 0 := by
    simp only [hL.eq, entry_symm hb j]
    exact entry_tangent hb x j
  have he (k : Idx) :
      deriv (adj H) l k i (pt x) * L j k (pt x) +
        inverse H k i (pt x) * deriv L l j k (pt x) =
      (tangentD l (adj H k i) (pt x) * L j k (pt x) +
        inverse H k i (pt x) * tangentD l (L j k) (pt x)) +
        adj H l i (pt x) * (pt x k * L j k (pt x)) +
        pt x i * (adj H k l (pt x) * L j k (pt x)) +
        pt x j * (inverse H k i (pt x) * L l k (pt x)) +
        L j l (pt x) * (pt x k * inverse H k i (pt x)) := by
    unfold deriv
    ring
  have h₀ : ∑ k, inverse H k i (pt x) * L l k (pt x) = raise H L i l (pt x) := rfl
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hn, h.inverse_normal ht, raise_adj, h₀]
  rw [deriv, raise_derivative h hL, Finset.sum_add_distrib]
  ring

/-- Covariant derivative of the shape endomorphism in the angular metric. -/
def shapeDerivative (G L : Two) (l i j : Idx) (v : V3) : ℝ :=
  (deriv (raise (G-sphere) L) l i j v +
    ∑ k, (gamma (G-sphere) i l k v * raise (G-sphere) L k j v -
      gamma (G-sphere) k l j v * raise (G-sphere) L i k v)) / 2

def shearDiv (G L : Two) (j : Idx) (v : V3) : ℝ :=
  ∑ i, shapeDerivative G L i i j v

lemma deriv_continuous (h : ∀ i j, ContDiff ℝ 1 (H i j)) (l i j : Idx) :
    Continuous (deriv H l i j) := by
  have hd : ContDiff ℝ (0+1) (H i j) := by simpa using h i j
  exact (((tangentD_cont l hd).continuous).add
    ((continuous_apply i).mul (h l j).continuous)).add
      ((continuous_apply j).mul (h i l).continuous)

lemma shearDiv_cont (h : Extends 2 A G) (hL : Extends 1 B L) (j : Idx) :
    Continuous (shearDiv G L j) := by
  have h₀ := h.sub extends_sphere
  have hr := raise_cont h₀ hL
  have hc (l i j : Idx) := (h₀.gamma_cont l i j).continuous
  refine continuous_finsetSum _ fun i _ => Continuous.div_const ?_ _
  refine (deriv_continuous hr i i j).add (continuous_finsetSum _ fun k _ => ?_)
  exact ((hc i i k).mul (hr k j).continuous).sub ((hc k i j).mul (hr i k).continuous)

theorem covariant_shear_divergence (h : Extends 2 A G) (ha : Covariant A)
    (hL : Extends 1 B L) (hb : Covariant B) (x : Sph) (j : Idx) :
    2 * shearDiv G L j (pt x) = ∑ i, ∑ k,
      (deriv (adj (G-sphere)) i k i (pt x) * L j k (pt x) +
        inverse (G-sphere) k i (pt x) * deriv L i j k (pt x) +
        gamma (G-sphere) i i k (pt x) * raise (G-sphere) L k j (pt x) -
        gamma (G-sphere) k i j (pt x) * raise (G-sphere) L i k (pt x)) := by
  rw [shearDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shapeDerivative, covariant_raise (h.sub extends_sphere) (perturbation ha) hL hb,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem shear_divergence (hD : ClassicalGradient D) (h : Extends 2 A G) (ha : Covariant A)
    (hL : Extends 1 B L) (hb : Covariant B) :
    ShearDivergence D A B (asForm (shearDiv_cont h hL)) := by
  have h₀ := h.sub extends_sphere
  intro j
  filter_upwards [asForm_ae (shearDiv_cont h hL), h₀.adjugate.at_one.deriv_eq hD,
    hL.deriv_eq hD, h₀.at_one.gamma_eq hD] with x hx hd hb' hc
  rw [hx]
  change 2 * shearDiv G L j (pt x) = _
  rw [covariant_shear_divergence h ha hL hb]
  simp only [Gradient.twiceDiv, hd, hb', hc, h₀.inverse_eq, hL.eq, raise_eq h₀ hL]

end

end NullPenrose.Uniformization.Bondi.Ambient