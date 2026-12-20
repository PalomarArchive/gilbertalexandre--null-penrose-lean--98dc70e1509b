module

public import NullPenrose.Restart.RadialConnection

/-!
# Coordinate Ricci curvature of the double-null radial metric
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.RadialChart

noncomputable section

open Matrix Function Set Filter Topology
open scoped ContDiff


abbrev Connection := Point → Index → Mat

def contraction (C : Index → Mat) (i : Index) := ∑ k, C k k i

def quadratic (C : Index → Mat) : Mat := Matrix.of fun i j =>
  ∑ k, (C k i j * contraction C k - ∑ l, C k j l * C l i k)

def divergence (Γ : Connection) (p : Point) : Mat := Matrix.of fun i j =>
  ∑ k, pd k (fun q => Γ q k i j) p

def gradient (Γ : Connection) (p : Point) : Mat := Matrix.of fun i j =>
  pd j (fun q => contraction (Γ q) i) p

/-- Ricci tensor from the coordinate Levi-Civita symbols, in the
convention that the Riemannian unit sphere has positive curvature. -/
def ricci (g : Point → Mat) (p : Point) : Mat :=
  divergence (christoffel g) p - gradient (christoffel g) p + quadratic (christoffel g p)

theorem contraction_eq (a d u w X Z : ℝ) :
    contraction (gammaTable a d u w X Z) = ![2*w,0,2*X,2*Z] := by
  ext i
  fin_cases i <;> simp [contraction,Fin.sum_univ_four,gammaTable] <;> ring

set_option maxHeartbeats 1800000 in
theorem quadratic_eq (a d u w X Z : ℝ) :
    quadratic (gammaTable a d u w X Z) =
      !![-2*w^2,d*w,0,0; d*w,a*d*w-d^2/2,0,0; 0,0,0,0; 0,0,0,0] := by
  ext i j
  simp only [quadratic,of_apply,contraction_eq,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [gammaTable] <;> ring

def xx (x z : ℝ) := -σ x z + x^2 * σ x z ^ 2

def zz (x z : ℝ) := -σ x z + z^2 * σ x z ^ 2

def xz (x z : ℝ) := x * z * σ x z ^ 2

theorem spherical (x z : ℝ) : -xx x z - zz x z = σ x z ^ 2 := by
  unfold xx zz σ
  have hp : 0 < 1 + x^2 + z^2 := by positivity
  field_simp
  ring

lemma logarithmic (x z : ℝ) :
    HasDerivAt (fun t => -t * σ t z) (xx x z) x ∧
      HasDerivAt (fun t => -t * σ x t) (zz x z) z ∧
      HasDerivAt (fun t => -z * σ t z) (xz x z) x ∧
      HasDerivAt (fun t => -x * σ x t) (xz x z) z := by
  refine ⟨?_,?_,?_,?_⟩
  · convert (hasDerivAt_id' x).neg.fun_mul (scale_x x z) using 1
    simp only [Pi.neg_apply,xx]
    ring
  · convert (hasDerivAt_id' z).neg.fun_mul (scale_z x z) using 1
    simp only [Pi.neg_apply,zz]
    ring
  · convert (scale_x x z).const_mul (-z) using 1
    unfold xz
    ring
  · convert (scale_z x z).const_mul (-x) using 1
    unfold xz
    ring


namespace Profile

variable (P : Profile)

theorem w_derivative (s : ℝ) : HasDerivAt P.w (deriv (deriv P.r) s / P.r s - P.w s ^ 2) s := by
  have hp := P.pos s
  have hr := (P.smooth_r.differentiable (by simp) s).hasDerivAt
  have hd := ((contDiff_infty_iff_deriv.mp P.smooth_r).2.differentiable (by simp) s).hasDerivAt
  unfold w
  convert hd.fun_div hr hp.ne' using 1
  field_simp

def traceTable (p : Point) : Mat :=
  let x := p 2
  let z := p 3
  !![2*(deriv (deriv P.r) (p 0) / P.r (p 0) - P.w (p 0)^2),0,0,0;
      0,0,0,0; 0,0,2*xx x z,2*xz x z; 0,0,2*xz x z,2*zz x z]

set_option maxHeartbeats 900000 in
theorem gradient_eq (p : Point) :
    gradient (christoffel P.metric) p = P.traceTable p := by
  obtain ⟨hx,hz,hxz,hzx⟩ := logarithmic (p 2) (p 3)
  have hd := ((P.w_derivative (p 0)).const_mul 2).deriv
  have ex := (hx.const_mul 2).deriv
  have ez := (hz.const_mul 2).deriv
  have exz := (hxz.const_mul 2).deriv
  have ezx := (hzx.const_mul 2).deriv
  ext i j
  simp only [gradient,of_apply,P.connection,contraction_eq]
  fin_cases i <;> fin_cases j <;> simp [traceTable,pd,-neg_mul,hd,ex,ez,exz,ezx]

def radialMixed (p : Point) :=
  -(deriv P.a (p 0) * P.u p +
      P.a (p 0) * ((deriv P.r (p 0))^2 + P.r (p 0)*deriv (deriv P.r) (p 0)) *
        σ (p 2) (p 3)^2)

lemma mixed_derivative (p : Point) :
    HasDerivAt (fun t => -P.a t * (P.r t * deriv P.r t * σ (p 2) (p 3)^2))
      (P.radialMixed p) (p 0) := by
  have hr := (P.smooth_r.differentiable (by simp) (p 0)).hasDerivAt
  have hd := ((contDiff_infty_iff_deriv.mp P.smooth_r).2.differentiable (by simp) (p 0)).hasDerivAt
  have ha := (P.smooth_a.differentiable (by simp) (p 0)).hasDerivAt
  convert ha.neg.fun_mul ((hr.fun_mul hd).mul_const (σ (p 2) (p 3)^2)) using 1
  simp only [Pi.neg_apply,radialMixed,u]
  ring


def divergenceTable (p : Point) : Mat :=
  let x := p 2
  let z := p 3
  let a := P.a (p 0)
  let d := deriv P.a (p 0)
  let e := deriv (deriv P.a) (p 0)
  !![0,e/2,0,0; e/2,(d*d+a*e)/2,0,0;
     0,0,P.radialMixed p + xx x z - zz x z,2*xz x z;
     0,0,2*xz x z,P.radialMixed p - xx x z + zz x z]

set_option maxHeartbeats 1800000 in
theorem divergence_eq (p : Point) :
    divergence (christoffel P.metric) p = P.divergenceTable p := by
  obtain ⟨hx,hz,hxz,hzx⟩ := logarithmic (p 2) (p 3)
  have ha := (P.smooth_a.differentiable (by simp) (p 0)).hasDerivAt
  have hd := ((contDiff_infty_iff_deriv.mp P.smooth_a).2.differentiable (by simp) (p 0)).hasDerivAt
  have he := (hd.div_const 2).deriv
  have hf := ((ha.fun_mul hd).div_const 2).deriv
  have hu := (P.mixed_derivative p).deriv
  have hn := hx.neg.deriv
  have hm := hz.neg.deriv
  simp only [Pi.neg_def] at hn hm
  ext i j
  simp only [divergence,of_apply,P.connection,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [divergenceTable,gammaTable,pd,-neg_mul,u,he,hf,hu,hx.deriv,hz.deriv,hxz.deriv,hzx.deriv,hn,hm] <;>
    ring


def tidal (p : Point) := -2 * deriv (deriv P.r) (p 0) / P.r (p 0)

def longitudinal (p : Point) :=
  deriv (deriv P.a) (p 0) / 2 + deriv P.a (p 0) * P.w (p 0)

def angular (p : Point) :=
  1 - (deriv P.a (p 0) * (P.r (p 0) * deriv P.r (p 0)) +
    P.a (p 0) * (deriv P.r (p 0)^2 + P.r (p 0) * deriv (deriv P.r) (p 0)))

lemma angular_eq (p : Point) :
    P.radialMixed p - xx (p 2) (p 3) - zz (p 2) (p 3) =
      P.angular p * σ (p 2) (p 3)^2 := by
  unfold radialMixed angular u
  linear_combination spherical (p 2) (p 3)

theorem ricci_eq (p : Point) :
    ricci P.metric p =
      let f := P.angular p * σ (p 2) (p 3)^2
      !![P.tidal p,P.longitudinal p,0,0;
        P.longitudinal p,P.a (p 0) * P.longitudinal p,0,0;
        0,0,f,0; 0,0,0,f] := by
  simp only [ricci,P.gradient_eq,P.divergence_eq,P.connection,quadratic_eq,← P.angular_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [divergenceTable,traceTable,tidal,longitudinal] <;> ring


end Profile

def scalar (g : Point → Mat) (p : Point) : ℝ := ∑ i, ∑ j, (g p)⁻¹ i j * ricci g p i j

/-- Einstein tensor with cosmological constant Λ = −3ν. -/
def einstein (g : Point → Mat) (ν : ℝ) (p : Point) : Mat :=
  ricci g p - (scalar g p / 2 + 3*ν) • g p

namespace Profile

variable (P : Profile)

theorem scalar_eq (p : Point) :
    scalar P.metric p =
      P.a (p 0) * P.tidal p - 2 * P.longitudinal p + 2 * P.angular p / P.r (p 0)^2 := by
  have hp := P.pos (p 0)
  have hc := scale_pos (p 2) (p 3)
  rw [scalar,P.dual,P.ricci_eq]
  simp [Fin.sum_univ_four,dualTable,height]
  field_simp
  ring

def mixed (ν : ℝ) (p : Point) :=
  P.a (p 0) * P.tidal p / 2 + (P.angular p / P.r (p 0)^2 + 3*ν)

def tangential (ν : ℝ) (p : Point) :=
  P.longitudinal p - P.a (p 0) * P.tidal p / 2 - 3 * ν

theorem einstein_eq (ν : ℝ) (p : Point) :
    einstein P.metric ν p =
      let f := P.tangential ν p * P.height p
      !![P.tidal p,P.mixed ν p,0,0;
        P.mixed ν p,P.a (p 0) * P.mixed ν p,0,0;
        0,0,f,0; 0,0,0,f] := by
  have hp := P.pos (p 0)
  rw [einstein,P.scalar_eq,P.ricci_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric,metricTable,tangential,mixed,height] <;> field_simp <;> ring

end Profile

end

end NullPenrose.ShearedFit.RN.RadialChart
