module

public import NullPenrose.Uniformization.SobolevTargetCurvature

/-!
# Curvature in generator coordinates

Differentiating the transported coordinate frame yields the round
curvature and the usual first and second degree terms in the
connection difference. The projected frame bracket accounts for
the radial terms in the covariant derivative.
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


open AngularFrame

namespace SkyChart

variable {p : Ex} (C : SkyChart p)

lemma Γ_normal (i j : Idx) (x : Sph) : ∑ l, pt x l * C.Γ l i j x = 0 := by
  let s := Sobolev.scale p
  exact gamma_normal_first (classical_sobolev p) (C.extendsMetric.sub extends_sphere)
    (perturbation C.covariant) x i j

lemma Γ_project (i j k : Idx) (x : Sph) :
    ∑ l, sphere i l (pt x) * C.Γ l j k x = C.Γ i j k x := by
  simp only [sphere,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum,
    C.Γ_normal,mul_zero,sub_zero]

def B (i j : Idx) (x : Sph) : V3 := ∑ l, C.Γ l i j x • C.b l x

lemma B_symm (i j : Idx) (x : Sph) : C.B i j x = C.B j i x :=
  Finset.sum_congr rfl fun l _ => by rw [C.Γ_symm l i j]

lemma B_smooth (i j : Idx) : Smooth 1 (C.B i j) :=
  Smooth.sum (u := fun l x => C.Γ l i j x • C.b l x)
    fun l => (C.smooth_Γ l i j).smul (C.smooth_b l).first

lemma pull_coefficient (i j k l : Idx) (x : Sph) :
    C.pull i (fun t => C.Γ l j k t • C.b l t) x =
      D i (C.Γ l j k) x • C.b l x + C.Γ l j k x • C.B i l x -
        (pt x l * C.Γ l j k x) • C.b i x := by
  rw [pull_smul _ i x (C.smooth_Γ l j k) (C.smooth_b l).first (C.b_tangent l x),
    transport_frame,smul_sub,mul_comm,mul_smul,← add_sub_assoc]
  rfl

def ΓΓ (i j k l : Idx) (x : Sph) : ℝ := ∑ m, C.Γ l i m x * C.Γ m j k x

lemma ΓΓ_sum (i j k : Idx) (x : Sph) :
    ∑ l, C.Γ l j k x • C.B i l x = ∑ m, C.ΓΓ i j k m x • C.b m x := by
  simp only [B, ΓΓ, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => smul_comm _ _ _

lemma pull_B (i j k : Idx) (x : Sph) :
    C.pull i (C.B j k) x =
      ∑ l, (D i (C.Γ l j k) x + C.ΓΓ i j k l x) • C.b l x := by
  rw [show C.B j k = fun y => ∑ l, C.Γ l j k y • C.b l y from rfl,
    C.pull_sum i x (u := fun l y => C.Γ l j k y • C.b l y)
      (fun l => (C.smooth_Γ l j k).smul (C.smooth_b l).first)]
  simp only [pull_coefficient, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_smul, C.Γ_normal, zero_smul, sub_zero, ΓΓ_sum, add_smul]

def Q (i j k l : Idx) (x : Sph) : ℝ :=
  deriv3 (gamma (C.G - sphere)) i l j k (pt x) + C.ΓΓ i j k l x

lemma Q_eq (i j k l : Idx) (x : Sph) :
    C.Q i j k l x = D i (C.Γ l j k) x + C.ΓΓ i j k l x +
      pt x l * C.Γ i j k x + pt x j * C.Γ l i k x + pt x k * C.Γ l j i x := by
  rw [D_Γ, Q, deriv3]
  unfold Γ
  ring

lemma Q_sum (i j k : Idx) (x : Sph) :
    ∑ l, C.Q i j k l x • C.b l x =
      C.pull i (C.B j k) x + pt x j • C.B i k x + pt x k • C.B j i x := by
  have h (l : Idx) : (pt x l * C.Γ i j k x) • C.b l x =
      C.Γ i j k x • pt x l • C.b l x := by rw [mul_comm,mul_smul]
  simp only [Q_eq,add_smul,Finset.sum_add_distrib,h,← Finset.smul_sum,b_normal,
    smul_zero,add_zero, pull_B, B]
  simp only [Finset.smul_sum, mul_smul]

lemma transported (i j : Idx) : C.pull i (C.b j) = fun x => C.B i j x - pt x j • C.b i x :=
  funext fun x => C.transport_frame i j x

lemma frame_second (i j k : Idx) (x : Sph) :
    C.pull i (C.pull j (C.b k)) x =
      C.pull i (C.B j k) x -
        (sphere i k (pt x) • C.b j x + pt x k • C.pull i (C.b j) x) := by
  rw [C.transported j k,
    C.pull_sub i x (C.B_smooth j k) ((smooth_coord k 1).smul (C.smooth_b j).first),
    C.pull_smul i x (smooth_coord k 1) (C.smooth_b j).first (C.b_tangent j x), D_coord]

def curvature (i j k : Idx) (x : Sph) : V3 := fun l =>
  sphere j k (pt x) * sphere i l (pt x) - sphere i k (pt x) * sphere j l (pt x) +
    (C.Q i j k l x - C.Q j i k l x)

lemma curvature_sum (i j k : Idx) (x : Sph) :
    ∑ l, C.curvature i j k x l • C.b l x =
      sphere j k (pt x) • C.b i x - sphere i k (pt x) • C.b j x +
        ((∑ l, C.Q i j k l x • C.b l x) - (∑ l, C.Q j i k l x • C.b l x)) := by
  simp only [curvature, add_smul,sub_smul,mul_smul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.smul_sum, b_project]

theorem source_commutator (i j k : Idx) (x : Sph) :
    C.commutator i j (C.b k) x = ∑ l, C.curvature i j k x l • C.b l x := by
  rw [commutator, frame_second, frame_second, curvature_sum,Q_sum,Q_sum,
    C.transported i j, C.transported j i, C.transported j k, C.transported i k]
  dsimp only
  rw [C.B_symm j i]
  module

lemma ΓΓ_normal (i j k : Idx) (x : Sph) : ∑ l, pt x l * C.ΓΓ i j k l x = 0 := by
  simp only [ΓΓ,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, C.Γ_normal,zero_mul,Finset.sum_const_zero]

lemma DΓ_normal (i j k : Idx) (x : Sph) :
    ∑ l, pt x l * D i (C.Γ l j k) x = -(C.Γ i j k x) := by
  have he : (fun y => ∑ l, pt y l * C.Γ l j k y) = fun _ => 0 := funext (C.Γ_normal j k)
  have h := D_sum i x (u := fun l y => pt y l * C.Γ l j k y)
    (fun l => (smooth_coord l 1).mul (C.smooth_Γ l j k))
  rw [he,D_const] at h
  have hd (l : Idx) : D i (fun y => pt y l * C.Γ l j k y) x =
      sphere i l (pt x) * C.Γ l j k x + pt x l * D i (C.Γ l j k) x := by
    rw [D_mul i x (smooth_coord l 1) (C.smooth_Γ l j k),D_coord]
  simp only [hd,Finset.sum_add_distrib,Γ_project] at h
  linarith only [h]

lemma Q_normal (i j k : Idx) (x : Sph) : ∑ l, pt x l * C.Q i j k l x = 0 := by
  have h (l j k : Idx) : pt x l * (pt x j * C.Γ l i k x) =
      pt x j * (pt x l * C.Γ l i k x) := by ring
  have h' (l j k : Idx) : pt x l * (pt x k * C.Γ l j i x) =
      pt x k * (pt x l * C.Γ l j i x) := by ring
  have hs (l : Idx) : pt x l * (pt x l * C.Γ i j k x) =
      pt x l * pt x l * C.Γ i j k x := by ring
  have hu : ∑ l, pt x l * pt x l = 1 := pt_dot_self x
  simp only [Q_eq,mul_add,Finset.sum_add_distrib,DΓ_normal,ΓΓ_normal,h,h',hs,
    ← Finset.mul_sum, ← Finset.sum_mul, Γ_normal,hu]
  ring

lemma sphere_entry (x : Sph) (i l : Idx) :
    sphere i l (pt x) = project (pt x) (basis i) l := by
  rw [project_apply, Sobolev.ContinuousGradient.coordinate_dot]
  simp [sphere, basis, Pi.single_apply,eq_comm]

theorem curvature_tangent (i j k : Idx) (x : Sph) :
    pt x ⬝ᵥ C.curvature i j k x = 0 := by
  have h (l : Idx) : ∑ m, pt x m * sphere l m (pt x) = 0 := by
    simp only [sphere_entry]
    exact project_tan x _
  simp only [dotProduct,curvature,mul_add, mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_left_comm (pt x _) (sphere _ _ _),← Finset.mul_sum,h,C.Q_normal,mul_zero,sub_zero,add_zero]

end SkyChart

end

end NullPenrose.Uniformization.Bondi.Luminosity
