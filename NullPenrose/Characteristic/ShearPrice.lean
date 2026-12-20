module

public import NullPenrose.Characteristic.ShearDominant
public import NullPenrose.ShearedComplete.PhysicalFit

/-!
# Price variation on the inner segment

The linear matter term and the changes in kinetic and scalar energy
form one total derivative up to a relative connection flux. This is
the radial counterpart of the angular divergence identity.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

open Optics Polar

namespace Tilt

def cost (X : ShearRay) (s : ℝ) (W : Plane) (e : ℝ) : ℝ :=
  (P (E X s) W ⬝ᵥ P (E X s) W) / X.ρ s + X.ρ s * e

lemma cost_eq (S : Physical) (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    S.cost ω s = cost (S.X ω) s (components S.W ω s) (S.e s (nVec ω.1 ω.2)) := by
  simp only [Physical.cost, cost, dotProduct, Fin.sum_univ_two, (S.X ω).r_sq hs, sq]

def change (s j : ℝ) (A : M2) (p w r : Plane) : ℝ :=
  2*s*(w ⬝ᵥ A *ᵥ p) - 2*(w ⬝ᵥ p) - s*(r ⬝ᵥ p) +
    (s • (A *ᵥ p) - p) ⬝ᵥ (s • (A *ᵥ p) - p) + s^2*j*(p ⬝ᵥ p)

lemma cost_change {X : ShearRay} {s : ℝ} (hs : s ∈ Icc 0 X.T) (b W J : Plane) (e : ℝ) :
    cost X s (torsion X b s W) (energy X b s J e) - cost X s W e =
      change s (X.j s) (expansion X s) (P (E X s) b)
        (P (E X s) W) (P (E X s) J) / X.ρ s := by
  have hρ := X.ρ_pos hs.1
  rw [cost, cost, P_torsion hs, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (shift _ _ _) (P _ W)]
  simp only [energy, gram, det_E, change, shift, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

lemma dot_deriv {u v : ℝ → Plane} {u' v' : Plane} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t => u t ⬝ᵥ v t) (u' ⬝ᵥ v s + u s ⬝ᵥ v') s := by
  simp only [dotProduct, Fin.sum_univ_two]
  refine (((hasDerivAt_pi.mp hu 0).mul (hasDerivAt_pi.mp hv 0)).add
    ((hasDerivAt_pi.mp hu 1).mul (hasDerivAt_pi.mp hv 1))).congr_deriv ?_
  ring

def num (s a : ℝ) (D p : Plane) : ℝ :=
  s * (D ⬝ᵥ p) + (s - s^2*a/2) * (p ⬝ᵥ p)

def rate (s a a' : ℝ) (D D' p p' : Plane) : ℝ :=
  1 * (D ⬝ᵥ p) + s * (D' ⬝ᵥ p + D ⬝ᵥ p') +
    ((1 - (2 * s ^ (2-1) * 1 * a + s^2*a') / 2) * (p ⬝ᵥ p) +
      (s - s^2*a/2) * (p' ⬝ᵥ p + p ⬝ᵥ p'))

lemma num_deriv {a : ℝ → ℝ} {a' s : ℝ} {D p : ℝ → Plane} {D' p' : Plane}
    (ha : HasDerivAt a a' s) (hD : HasDerivAt D D' s) (hp : HasDerivAt p p' s) :
    HasDerivAt (fun t => num t (a t) (D t) (p t))
      (rate s (a s) a' (D s) D' (p s) p') s := by
  have hi := hasDerivAt_id' s
  refine ((hi.mul (dot_deriv hD hp)).add
      ((hi.sub ((((hi.pow 2).mul ha).div_const 2))).mul (dot_deriv hp hp))).congr_deriv ?_
  simp only [rate, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  push_cast
  ring

lemma rate_eq (s j : ℝ) {A : M2} (ha : A.IsSymm) (p w r L : Plane) :
    rate s A.trace (2 * (A.det - j) - A.trace ^ 2) (L-w)
      (A *ᵥ (L+w) - r) p (A.trace • p - A *ᵥ p) - A.trace * num s A.trace (L-w) p =
      (L+w) ⬝ᵥ p + change s j A p w r := by
  have h := symm_dot ha (A *ᵥ p) p
  rw [characteristic] at h
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h
  simp only [rate, num, change, sub_dotProduct, add_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    symm_dot ha (L+w) p, dotProduct_comm (A *ᵥ p) p, ← h]
  ring

lemma quotient_deriv {F q : ℝ → ℝ} {s a D N : ℝ}
    (hq : HasDerivAt q (a * q s) s) (hp : 0 < q s) (hF : HasDerivAt F D s)
    (h : D - a * F s = N) :
    HasDerivAt (fun t => F t / q t) (N / q s) s := by
  refine (hF.div hq hp.ne').congr_deriv ?_
  rw [← h]
  field_simp

variable (S : Physical) (ω : ℝ × ℝ) (b : Plane)

def primitive (s : ℝ) : ℝ :=
  num s (expansion (S.X ω) s).trace (S.derivativeForm ω s)
    (P (E (S.X ω) s) b) / (S.X ω).ρ s

def work (s : ℝ) : ℝ :=
  S.plusForm ω s ⬝ᵥ P (E (S.X ω) s) b / (S.X ω).ρ s

def tiltedCost (s : ℝ) : ℝ :=
  cost (S.X ω) s (torsion (S.X ω) b s (components S.W ω s))
    (energy (S.X ω) b s (project (axes ω) (S.J (s,nVec ω.1 ω.2))) (S.e s (nVec ω.1 ω.2)))

theorem primitive_deriv {s : ℝ} (hs : s ∈ Ioo 0 (S.X ω).T) :
    HasDerivAt (primitive S ω b)
      (work S ω b s + (tiltedCost S ω b s - S.cost ω s)) s := by
  have hd : HasDerivAt (S.derivativeForm ω) (expansion (S.X ω) s *ᵥ S.plusForm ω s -
      P (E (S.X ω) s) (components S.Jm ω s)) s :=
    hasDerivAt_pi.mpr (S.vector_equation ω hs)
  have hn := num_deriv (derivative_trace hs) hd (p_deriv hs b)
  rw [work, tiltedCost, S.J_eq ω hs, cost_eq S ω hs.1.le, cost_change (Ioo_subset_Icc_self hs),
    ← add_div]
  exact quotient_deriv (derivative_area hs) ((S.X ω).ρ_pos hs.1.le) hn
    (rate_eq _ _ (symmetric (Ioo_subset_Icc_self hs)) _ _ _ _)

end Tilt

end

end NullPenrose.ShearedFit
