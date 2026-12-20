module

public import NullPenrose.Uniformization.BondiCompleteEnergy

/-!
# Transformation of the angular Codazzi covector

On a tilted section, the angular derivative acquires a multiple of the
radial derivative. The induced connection changes by a tensor determined
by the section gradient and the optical tensor. Terms from changing the
angular coordinates cancel from the covariant derivative.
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

def tilt (g B : M2) (a : Plane) : Momentum.Jet := fun i => Matrix.of fun j k =>
  a i * B j k + B j i * a k - (inverse g *ᵥ a) j * (g * B) i k

lemma torsion {g B : M2} (hs : (g*B)ᵀ = g*B) (a : Plane) :
    Parallel.torsionFree (tilt g B a) := by
  intro i j k
  have he := congrArg (fun M : M2 => M k i) hs
  simp only [Matrix.transpose_apply] at he
  simp only [tilt,Matrix.of_apply,he]
  ring

lemma lower {g : M2} (hg : g.det ≠ 0) (B : M2) (a : Plane) (i j k : Fin 2) :
    (g * tilt g B a i) j k =
      a i * (g*B) j k + (g*B) j i * a k - a j * (g * B) i k := by
  have he : g *ᵥ (inverse g *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec,inverse_right _ hg,Matrix.one_mulVec]
  have he' := congrFun he j
  change ∑ b, g j b * (inverse g *ᵥ a) b = a j at he'
  simp only [Matrix.mul_apply,tilt,Matrix.of_apply,mul_sub,mul_add]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  conv_rhs =>
    rw [Finset.mul_sum,Finset.sum_mul,← he',Finset.sum_mul]
  congr 1
  · congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  · apply Finset.sum_congr rfl
    intros
    ring

lemma compatible {g B v : M2} (hg : g.det ≠ 0) (ht : gᵀ = g)
    (hs : (g*B)ᵀ = g*B) (hv : v = (2:ℝ) • (g*B)) (a : Plane) (i : Fin 2) :
    a i • v = (tilt g B a i)ᵀ * g + g * tilt g B a i := by
  have ht' : (tilt g B a i)ᵀ * g = (g * tilt g B a i)ᵀ := by
    rw [Matrix.transpose_mul,ht]
  have hsym (j k : Fin 2) : (g*B) j k = (g*B) k j :=
    congrArg (fun M : M2 => M k j) hs
  rw [ht',hv]
  ext j k
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.transpose_apply,lower hg]
  rw [hsym k j,hsym k i,hsym j i]
  ring

lemma lower_shape {g B : M2} (hg : g.det ≠ 0) (ht : gᵀ = g)
    (hs : (g*B)ᵀ = g*B) (a : Plane) :
    (g*B) *ᵥ (inverse g *ᵥ a) = a ᵥ* B := by
  rw [← hs, Matrix.transpose_mul,ht,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec a g _,
      inverse_right _ hg,Matrix.one_mulVec,Matrix.mulVec_transpose]

lemma contract {g B : M2} (hg : g.det ≠ 0) (ht : gᵀ = g)
    (hs : (g*B)ᵀ = g*B) (a : Plane) (k : Fin 2) :
    ∑ i, tilt g B a i i k = B.trace * a k := by
  have he := congrFun (lower_shape hg ht hs a) k
  have hsym (j l : Fin 2) : (g*B) j l = (g*B) l j :=
    congrArg (fun M : M2 => M l j) hs
  simp only [Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at he
  simp only [Fin.sum_univ_two,Matrix.mulVec,dotProduct,tilt,Matrix.of_apply,Matrix.trace,Matrix.diag_apply]
  rw [hsym 0 k,hsym 1 k]
  linarith only [he]

lemma contract_left {g B : M2} (hg : g.det ≠ 0) (ht : gᵀ = g)
    (hs : (g*B)ᵀ = g*B) (a : Plane) (j : Fin 2) :
    ∑ i, (tilt g B a i * B) i j = B.trace * (a ᵥ* B) j := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,contract hg ht hs]
  simp only [Matrix.vecMul,dotProduct,mul_assoc,Finset.mul_sum]

lemma contract_right {g B : M2} (hg : g.det ≠ 0) (ht : gᵀ = g)
    (hs : (g*B)ᵀ = g*B) (a : Plane) (j : Fin 2) :
    ∑ i, (B * tilt g B a i) i j = (B*B).trace * a j := by
  have hs' : Bᵀ * g = g*B := by simpa only [Matrix.transpose_mul,ht] using hs
  have he : (g*B) *ᵥ (B *ᵥ (inverse g *ᵥ a)) = (a ᵥ* B) ᵥ* B := by
    rw [Matrix.mulVec_mulVec _ _ B,← hs',Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec,lower_shape hg ht hs,Matrix.mulVec_transpose]
  have he' := congrFun he j
  have hsym (k l : Fin 2) : (g*B) k l = (g*B) l k :=
    congrArg (fun M : M2 => M l k) hs
  simp only [Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at he'
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [tilt,Matrix.of_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rw [hsym 0 j,hsym 1 j]
  linarith only [he']

lemma inverse_smul {g : M2} (hg : g.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    inverse (c • g) = c⁻¹ • inverse g := by
  have hcs : (c • g).det ≠ 0 := by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) hg
  have hid : (c • g) * (c⁻¹ • inverse g) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hc,one_smul,inverse_right _ hg]
  calc
    _ = inverse (c • g) * ((c • g) * (c⁻¹ • inverse g)) := by rw [hid,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, inverse_left _ hcs,Matrix.one_mul]

lemma levi_add (g : M2) (dg dh : Momentum.Jet) :
    leviCivita g (fun i => dg i + dh i) = fun i => leviCivita g dg i + leviCivita g dh i := by
  funext i
  ext j k
  simp only [leviCivita,Matrix.of_apply,Matrix.add_apply,Fin.sum_univ_two]
  ring

lemma levi_scale {g : M2} (hg : g.det ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (dg : Momentum.Jet) :
    leviCivita ((c^2) • g) (fun i => (c^3) • dg i) = fun i => c • leviCivita g dg i := by
  funext i
  ext j k
  simp only [leviCivita,Matrix.of_apply,inverse_smul hg (pow_ne_zero _ hc),
    Matrix.smul_apply,smul_eq_mul, Fin.sum_univ_two]
  field_simp

def metricGradient (g v : M2) (dg C : Momentum.Jet) (a : Plane) : Momentum.Jet :=
  fun i => dg i + a i • v + (C i)ᵀ * g + g * C i

def velocityGradient (v w : M2) (dv C : Momentum.Jet) (a l : Plane) : Momentum.Jet :=
  fun i => metricGradient v w dv C a i + l i • v

def radialShape (g v w : M2) := inverse g * ((1/2:ℝ) • w - v * metricShape g v)

lemma connection_transform {g B v : M2} (hg : g.det ≠ 0) (ht : gᵀ = g)
    (hs : (g*B)ᵀ = g*B) (hv : v = (2:ℝ) • (g*B)) {c : ℝ} (hc : c ≠ 0)
    (dg : Momentum.Jet) {C : Momentum.Jet} (hC : Parallel.torsionFree C) (a : Plane) :
    leviCivita ((c^2) • g) (fun i => (c^3) • metricGradient g v dg C a i) =
      fun i => c • (leviCivita g dg i + tilt g B a i + C i) := by
  have hD := Parallel.levi_unique hg ht (torsion hs a) (compatible hg ht hs hv a)
  have hE := Parallel.levi_unique hg ht hC
    (dg := fun i => (C i)ᵀ * g + g * C i) (fun _ => rfl)
  rw [levi_scale hg hc]
  have he : metricGradient g v dg C a =
      fun i => (dg i + a i • v) + ((C i)ᵀ * g + g * C i) := by
    funext i
    rw [metricGradient,add_assoc]
  rw [he,levi_add,levi_add,hD,hE]

lemma shape_transform {g : M2} (hg : g.det ≠ 0) {c : ℝ} (hc : c ≠ 0) (v : M2)
    (n : ℝ) : metricShape ((c^2) • g) ((c^2 * n) • v) = n • metricShape g v := by
  rw [metricShape,metricShape,inverse_smul hg (pow_ne_zero _ hc),Matrix.smul_mul,
    Matrix.mul_smul,smul_smul (c^2)⁻¹,inv_mul_cancel_left₀ (pow_ne_zero 2 hc),smul_comm]

lemma shape_scale {g : M2} (hg : g.det ≠ 0) {c : ℝ} (hc : c ≠ 0) (v : M2)
    (n : ℝ) (dg dv : Momentum.Jet) (i : Fin 2) :
    shapeJet ((c^2) • g) ((c^2 * n) • v) (fun k => (c^3) • dg k)
      (fun k => (c^3*n) • dv k) i = (c*n) • shapeJet g v dg dv i := by
  have he : (c^2)⁻¹ * (c^3*n) = c*n := by field_simp
  rw [shapeJet,shapeJet,shape_transform hg hc, inverse_smul hg (pow_ne_zero _ hc),
    Matrix.smul_mul (c^3),Matrix.mul_smul,smul_smul (c^3),smul_comm (1/2 : ℝ),
    ← smul_sub, Matrix.smul_mul,Matrix.mul_smul,smul_smul,he]

lemma lower_metricShape {g : M2} (hg : g.det ≠ 0) (v : M2) :
    g * metricShape g v = (1/2 : ℝ) • v := by
  rw [metricShape,Matrix.mul_smul,← Matrix.mul_assoc,inverse_right _ hg,Matrix.one_mul]

lemma shape_transform_jet {g : M2} (hg : g.det ≠ 0) (v w : M2) (dg dv C : Momentum.Jet)
    (a l : Plane) (i : Fin 2) :
    shapeJet g v (metricGradient g v dg C a) (velocityGradient v w dv C a l) i =
      shapeJet g v dg dv i + a i • radialShape g v w + metricShape g v * C i -
        C i * metricShape g v + l i • metricShape g v := by
  have hinj : Function.Injective (fun M : M2 => g * M) := by
    intro M N h
    have he := congrArg (fun X : M2 => inverse g * X) h
    simpa only [← Matrix.mul_assoc,inverse_left _ hg,Matrix.one_mul] using he
  apply hinj
  simp only [shapeJet,radialShape,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul]
  simp only [← Matrix.mul_assoc,inverse_right _ hg,Matrix.one_mul,lower_metricShape hg]
  simp only [velocityGradient,metricGradient,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc]
  rw [lower_metricShape hg]
  simp only [Matrix.mul_smul]
  module

def tiltedJet (B Br : M2) (dB C : Momentum.Jet) (a l : Plane) : Momentum.Jet :=
  fun i => dB i + a i • Br + B * C i - C i * B + l i • B

lemma tilted_trace (B Br : M2) (dB C : Momentum.Jet) (a l : Plane) (i : Fin 2) :
    (tiltedJet B Br dB C a l i).trace =
      (dB i).trace + a i * Br.trace + l i * B.trace := by
  simp only [tiltedJet, Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm B]
  ring

lemma tilted_covariant (B Br : M2) (dB Γ C D : Momentum.Jet)
    (a l : Plane) (i : Fin 2) :
    covariantShape B (tiltedJet B Br dB C a l) (fun k => Γ k + D k + C k) i =
      covariantShape B dB Γ i + a i • Br + D i * B - B * D i + l i • B := by
  simp only [tiltedJet,covariantShape,Matrix.add_mul,Matrix.mul_add]
  abel

lemma codazzi_scale (B : M2) (dB Γ : Momentum.Jet) (c n : ℝ) (j : Fin 2) :
    codazzi (n • B) (fun i => (c*n) • dB i) (fun i => c • Γ i) j =
      c * n * codazzi B dB Γ j := by
  simp only [codazzi,covariantShape,Fin.sum_univ_two,Matrix.trace_smul,smul_eq_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]
  ring

lemma tilted_codazzi {g B : M2} (hg : g.det ≠ 0) (ht : gᵀ = g)
    (hs : (g*B)ᵀ = g*B) (Br : M2) (dB Γ C : Momentum.Jet) (a l : Plane) (j : Fin 2) :
    codazzi B (tiltedJet B Br dB C a l) (fun i => Γ i + tilt g B a i + C i) j =
      codazzi B dB Γ j + (a ᵥ* Br) j - Br.trace * a j + (l ᵥ* B) j - B.trace * l j +
        B.trace * (a ᵥ* B) j - (B*B).trace * a j := by
  simp only [codazzi,tilted_covariant,tilted_trace,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    contract_left hg ht hs,contract_right hg ht hs]
  simp only [Matrix.vecMul,dotProduct]
  ring

/-- The change of a metric Codazzi covector under a conformal relabelling
of generators, a tilted section, and the radial rescaling by `n`. -/
theorem transformation {g v : M2} (hg : g.det ≠ 0) (ht : gᵀ = g)
    (hv : vᵀ = v) {c : ℝ} (hc : c ≠ 0) (n : ℝ) (w : M2)
    (dg dv : Momentum.Jet) {C : Momentum.Jet} (hC : Parallel.torsionFree C)
    (a l : Plane) (j : Fin 2) :
    let B := metricShape g v
    let Br := radialShape g v w
    let G := (c^2) • g
    let V := (c^2*n) • v
    let dG := fun i => (c^3) • metricGradient g v dg C a i
    let dV := fun i => (c^3*n) • velocityGradient v w dv C a l i
    codazzi (metricShape G V) (shapeJet G V dG dV) (leviCivita G dG) j =
      c * n * (codazzi B (shapeJet g v dg dv) (leviCivita g dg) j +
        (a ᵥ* Br) j - Br.trace * a j + (l ᵥ* B) j - B.trace * l j +
        B.trace * (a ᵥ* B) j - (B*B).trace * a j) := by
  have hs : (g * metricShape g v)ᵀ = g * metricShape g v := by
    rw [lower_metricShape hg, Matrix.transpose_smul,hv]
  have hev : v = (2:ℝ) • (g * metricShape g v) := by
    rw [lower_metricShape hg,smul_smul]
    norm_num
  dsimp only
  have he :
      shapeJet ((c^2) • g) ((c^2*n) • v) (fun i => (c^3) • metricGradient g v dg C a i)
        (fun i => (c^3*n) • velocityGradient v w dv C a l i) =
      fun i => (c*n) • tiltedJet (metricShape g v) (radialShape g v w)
        (shapeJet g v dg dv) C a l i := by
    funext i
    rw [shape_scale hg hc,shape_transform_jet hg]
    rfl
  rw [he,connection_transform hg ht hs hev hc _ hC,shape_transform hg hc,codazzi_scale,
    tilted_codazzi hg ht hs]

end Mixed

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
