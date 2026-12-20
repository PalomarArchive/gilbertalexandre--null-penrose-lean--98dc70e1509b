module

public import NullPenrose.Restart.RadialChart

/-!
# The Levi-Civita connection of a radial null chart
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.RadialChart

noncomputable section

open Matrix Function Set Filter Topology
open scoped ContDiff


def gradientTable (d h₀ h₂ h₃ : ℝ) : Index → Mat :=
  ![!![0,0,0,0; 0,-d,0,0; 0,0,h₀,0; 0,0,0,h₀],
    0,
    !![0,0,0,0; 0,0,0,0; 0,0,h₂,0; 0,0,0,h₂],
    !![0,0,0,0; 0,0,0,0; 0,0,h₃,0; 0,0,0,h₃]]

/-- Entries in order upper, lower, lower. -/
def gammaTable (a d u w X Z : ℝ) : Index → Mat :=
  ![!![0,d/2,0,0; d/2,a*d/2,0,0; 0,0,-a*u,0; 0,0,0,-a*u],
    !![0,0,0,0; 0,-d/2,0,0; 0,0,u,0; 0,0,0,u],
    !![0,0,w,0; 0,0,0,0; w,0,X,Z; 0,0,Z,-X],
    !![0,0,0,w; 0,0,0,0; 0,0,-Z,X; w,0,X,Z]]

def christoffel (g : Point → Mat) (p : Point) (k : Index) : Mat :=
  Matrix.of fun i j => (∑ l, (g p)⁻¹ k l *
    (pd i (fun q => g q l j) p + pd j (fun q => g q l i) p - pd l (fun q => g q i j) p)) / 2

namespace Profile

variable (P : Profile)

def u (p : Point) := P.r (p 0) * deriv P.r (p 0) * σ (p 2) (p 3) ^ 2

def w (s : ℝ) := deriv P.r s / P.r s

lemma height_derivative (p : Point) (i : Index) :
    pd i P.height p = ![2 * P.u p,0,-2 * p 2 * σ (p 2) (p 3) * P.height p,
      -2 * p 3 * σ (p 2) (p 3) * P.height p] i := by
  have hr := (P.smooth_r.differentiable (by simp) (p 0)).hasDerivAt
  have hs := ((hr.fun_pow 2).mul_const (σ (p 2) (p 3) ^ 2)).deriv
  have hx := (((scale_x (p 2) (p 3)).fun_pow 2).const_mul (P.r (p 0) ^ 2)).deriv
  have hz := (((scale_z (p 2) (p 3)).fun_pow 2).const_mul (P.r (p 0) ^ 2)).deriv
  fin_cases i <;> simp [pd,height,u,hs,hx,hz] <;> ring


lemma temporal_derivative (p : Point) (i : Index) :
    pd i (fun q => - P.a (q 0)) p = ![-deriv P.a (p 0),0,0,0] i := by
  fin_cases i <;> simp [pd,deriv.fun_neg]

lemma constant_derivative (p : Point) (i : Index) (x : ℝ) : pd i (fun _ => x) p = 0 :=
  deriv_const _ _

set_option maxHeartbeats 1000000 in
lemma metric_derivative (p : Point) (k i j : Index) :
    pd k (fun q => P.metric q i j) p =
      gradientTable (deriv P.a (p 0)) (2 * P.u p)
        (-2 * p 2 * σ (p 2) (p 3) * P.height p)
        (-2 * p 3 * σ (p 2) (p 3) * P.height p) k i j := by
  fin_cases i <;> fin_cases j <;>
    simp [metric,metricTable,height_derivative,temporal_derivative,constant_derivative] <;>
    fin_cases k <;> simp [gradientTable]

theorem u_ratio (p : Point) : P.u p / P.height p = P.w (p 0) := by
  have hp := P.pos (p 0)
  have hh := scale_pos (p 2) (p 3)
  rw [u,height,w]
  field_simp


end Profile

set_option maxHeartbeats 2400000 in
lemma connection_algebra (a d u h X Z : ℝ) (hp : 0 < h) (k i j : Index) :
    let D := gradientTable d (2*u) (2*X*h) (2*Z*h)
    (∑ l, dualTable a h k l * (D i l j + D j l i - D l i j)) / 2 =
      gammaTable a d u (u / h) X Z k i j := by
  dsimp only
  rw [Fin.sum_univ_four]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [gammaTable,dualTable,gradientTable] <;> field_simp

namespace Profile

variable (P : Profile)

theorem connection (p : Point) :
    christoffel P.metric p =
      gammaTable (P.a (p 0)) (deriv P.a (p 0)) (P.u p) (P.w (p 0))
        (-p 2 * σ (p 2) (p 3)) (-p 3 * σ (p 2) (p 3)) := by
  ext k i j
  simp only [christoffel,of_apply,P.dual,P.metric_derivative,← P.u_ratio]
  convert connection_algebra (P.a (p 0)) (deriv P.a (p 0)) (P.u p) (P.height p)
    (-p 2 * σ (p 2) (p 3)) (-p 3 * σ (p 2) (p 3)) (P.height_pos _) k i j using 1
  ring_nf

end Profile

end

end NullPenrose.ShearedFit.RN.RadialChart
