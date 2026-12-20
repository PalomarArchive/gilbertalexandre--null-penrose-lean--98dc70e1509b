module

public import NullPenrose.Uniformization.BondiFalloffShear

/-!
# Mixed current and transport of the connection

Dominance and the two energy bounds give a uniform cubic bound on
the angular current. Substitution into the mixed constraint then
bounds the error in the radial derivative of the rescaled connection.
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

namespace Falloff

variable {X : Fields} {p : Ex} {a : ℝ} (P : Falloff X)

include P

lemma kappa_gradient (i : Idx) : ScaledOrder 3 3
    (fun z : Base3 => Sobolev.tangentD i (X.kappa z.1) z.2) := by
  have hd := P.differentiated.toOrders.kappa
  have hu : ContDiff ℝ (3:ℕ) (fun x => project x (basis i)) := by
    simp only [project_apply,dotProduct_comm _ (basis i)]
    exact contDiff_const.sub ((dotLV (basis i)).contDiff.smul contDiff_id)
  change ScaledOrder 3 3
    (fun z => Sobolev.tangentD i (fun y => Function.uncurry X.kappa (z.1,y)) z.2)
  simp only [Sobolev.tangentD,Leading.slice hd.diff]
  exact hd.ambient.clm (ScaledOrder.fixed (contDiff_const.prodMk hu))

variable (s : X.Solves p a)
include s

lemma current (i : Idx) : ∃ C ≥ 0, ∀ᶠ r : ℝ in atTop, ∀ x : Sph,
    |r^3 * (X.J i).atPoint r x| ≤ C := by
  let _ := Sobolev.scale p
  obtain ⟨c,hc,hj⟩ := P.outgoing.value.sky
  obtain ⟨d,hd,he⟩ := P.incoming.sky
  obtain ⟨R,hR,hm⟩ := s.exterior
  refine ⟨Real.sqrt (8 * (c*d)),Real.sqrt_nonneg _,?_⟩
  filter_upwards [hj,he,eventually_ge_atTop R] with r hr ht hR'
  intro x
  have h := hR.trans_le hR'
  have hJ := s.J_tangent h
  have hb := (dualSquare_comparable (hm r hR') (hJ.inner x)).1
  rw [← X.square_eq p hJ] at hb
  have hu : |(X.J i).atPoint r x| ≤ ‖Ambient.vector (X.J.atRadius r) x‖ :=
    PiLp.norm_apply_le (Ambient.vector (X.J.atRadius r) x) i
  have hv := (sq_le_sq' (by linarith [abs_nonneg ((X.J i).atPoint r x)]) hu)
  have hl : |(X.J i).atPoint r x|^2 ≤ 8 * r^2 * (X.j.atPoint r x * X.e.atPoint r x) := by
    linarith only [hv,hb,s.cone r h x]
  have hj' : |r^4 * X.j.atPoint r x| ≤ c := hr x
  have he' : |r^4 * X.e.atPoint r x| ≤ d := ht x
  refine Real.le_sqrt_of_sq_le ?_
  rw [abs_mul,mul_pow,sq_abs]
  calc
    _ ≤ r^6 * (8 * r^2 * (X.j.atPoint r x * X.e.atPoint r x)) := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left hl (by rw [pow_mul]; exact sq_nonneg _)
    _ = 8 * ((r^4 * X.j.atPoint r x) * (r^4 * X.e.atPoint r x)) := by ring
    _ ≤ 8 * (c*d) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hj' he' (abs_nonneg _) hc

lemma transport (i : Idx) : ∃ C ≥ 0, ∀ᶠ r : ℝ in atTop, ∀ x : Sph,
    |r * (2 * r * (X.w i).atPoint r x + r^2 * (X.w.dot i).atPoint r x - P.W (pt x) i)| ≤ C := by
  obtain ⟨c,hc,hf⟩ := (P.divergence i).error.value.sky
  obtain ⟨d,hd,hk⟩ := (P.kappa_gradient i).value.sky
  obtain ⟨e,he,hJ⟩ := P.current s i
  refine ⟨c + d + e,by positivity,?_⟩
  filter_upwards [hf,hk,hJ,eventually_gt_atTop a] with r hf' hk' hJ' hr
  intro x
  have hf'' : |r * (r^2 * X.divShear r i (pt x) - -P.W (pt x) i)| ≤ c := by
    simpa only [pow_one,smul_eq_mul,Real.norm_eq_abs] using hf' x
  have hk'' : |r^3 * Sobolev.tangentD i (X.kappa r) (pt x)| ≤ d := hk' x
  rw [s.connection r hr x i]
  refine le_trans ?_ (add_le_add (add_le_add hf'' hk'') (hJ' x))
  rw [← abs_neg (r * (r^2 * X.divShear r i (pt x) - -P.W (pt x) i))]
  refine le_trans ?_ (add_le_add_left (abs_add_le _ _) _ |>.trans' (abs_add_le _ _))
  exact le_of_eq (congrArg abs (by ring))

end Falloff

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
