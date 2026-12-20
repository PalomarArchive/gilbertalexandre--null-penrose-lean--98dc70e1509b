module

public import NullPenrose.Restart.CornerActualCongrGeodesic

/-!
# Completing a transverse null frame by the normalized opposite direction
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Chart.TransverseFamily

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Reduction Quasilinear Quasilinear.Wave
open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat pair)
open Matrix
open scoped Matrix.Norms.Operator

/-- The conditions fixing the second null direction in a regular cut. -/
structure IsOpposite (G : Mat) (v : Spacetime) (A : Plane →L[ℝ] Spacetime)
    (l : Spacetime) : Prop where
  null : pair G l l = 0
  normalized : pair G l v = -1
  orthogonal : ∀ w, pair G l (A w) = 0

def screenMap (Γ : ℝ × Plane → Spacetime) (q : ℝ × Plane) : Plane →L[ℝ] Spacetime :=
  (fderiv ℝ Γ q).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

/-- A two-sided smooth family and the uniqueness of the opposite
direction at each point of the compact cut. -/
structure Opposite (g : Spacetime → Mat) (Γ V : ℝ × Plane → Spacetime)
    (T : Plane → Spacetime) (K : Set Plane) (L : ℝ × Plane → Spacetime) (δ : ℝ) : Prop where
  initial : ∀ x ∈ K, L (0,x) = T x
  smooth : ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ K, ContDiffAt ℝ ∞ L (t,x)
  normal : ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ K,
    IsOpposite (g (Γ (t,x))) (V (t,x)) (screenMap Γ (t,x)) (L (t,x))
  unique : ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ K, ∀ l,
    IsOpposite (g (Γ (t,x))) (V (t,x)) (screenMap Γ (t,x)) l → l = L (t,x)

namespace Normal

variable {G : Mat} {v T l : Spacetime} {A : Plane →L[ℝ] Spacetime}

def frame (v T : Spacetime) (A : Plane →L[ℝ] Spacetime) : Mat :=
  (Matrix.of ![v,T,A ![1,0],A ![0,1]])ᵀ

def dual (G : Mat) (v T : Spacetime) (A : Plane →L[ℝ] Spacetime) : Mat :=
  (frame v T A)ᵀ * G

theorem pair_symm (hs : Gᵀ = G) (v w : Spacetime) : pair G v w = pair G w v := by
  rw [RadialChart.pair,RadialChart.pair,Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose,hs,dotProduct_comm]

theorem split (x : Plane) :
    A x = x 0 • A ![1,0] + x 1 • A ![0,1] := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  funext i
  fin_cases i <;> simp

theorem frame_mul (z : Spacetime) :
    frame v T A *ᵥ z = z 0 • v + z 1 • T + A ![z 2,z 3] := by
  rw [split]
  funext i
  simp [Matrix.mulVec,dotProduct,frame,Fin.sum_univ_four]
  ring

theorem dual_mul (z : Spacetime) :
    dual G v T A *ᵥ z =
      ![pair G v z,pair G T z,pair G (A ![1,0]) z,pair G (A ![0,1]) z] := by
  rw [dual,← mulVec_mulVec,frame,transpose_transpose]
  funext i
  fin_cases i <;> rfl

theorem pair_add (G : Mat) (v w z : Spacetime) (a b : ℝ) :
    pair G v (a • w + b • z) = a * pair G v w + b * pair G v z := by
  simp only [RadialChart.pair,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem dual_unit (hs : Gᵀ = G) (hu : IsUnit G) (hv : pair G v v = 0)
    (hn : ∀ w, pair G v (A w) = 0) (hT : IsOpposite G v A T)
    (hi : Injective A) : IsUnit (dual G v T A) := by
  apply IsUnit.mul _ hu
  rw [isUnit_transpose,← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  rw [frame_mul,frame_mul] at he
  have hg : pair G v T = -1 := (pair_symm hs v T).trans hT.normalized
  have h₀ := congrArg (pair G T) he
  have h₁ := congrArg (pair G v) he
  have hsum (u w z : Spacetime) : pair G u (w+z) = pair G u w + pair G u z := by
    rw [RadialChart.pair,mulVec_add,dotProduct_add]
    rfl
  rw [hsum _ _ (A _),hsum _ _ (A _),pair_add,pair_add,hT.normalized,hT.null,hT.orthogonal,
    hT.orthogonal] at h₀
  rw [hsum _ _ (A _),hsum _ _ (A _),pair_add,pair_add,hg,hv,hn,hn] at h₁
  have he₀ : x 0 = y 0 := by linarith
  have he₁ : x 1 = y 1 := by linarith
  rw [he₀,he₁] at he
  have h₂ := hi (add_left_cancel he)
  funext i
  fin_cases i
  · exact he₀
  · exact he₁
  · exact congrFun h₂ 0
  · exact congrFun h₂ 1

def auxiliary (G : Mat) (v T : Spacetime) (A : Plane →L[ℝ] Spacetime) : Spacetime :=
  (dual G v T A)⁻¹ *ᵥ ![-1,0,0,0]

def opposite (G : Mat) (v T : Spacetime) (A : Plane →L[ℝ] Spacetime) : Spacetime :=
  let w := auxiliary G v T A
  w + (pair G w w / 2) • v

theorem linear_conditions (hs : Gᵀ = G) (hu : IsUnit (dual G v T A)) :
    pair G (auxiliary G v T A) v = -1 ∧
      ∀ x, pair G (auxiliary G v T A) (A x) = 0 := by
  have he : dual G v T A *ᵥ auxiliary G v T A = ![-1,0,0,0] := by
    rw [auxiliary,mulVec_mulVec,mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hu),one_mulVec]
  rw [dual_mul] at he
  refine ⟨(pair_symm hs _ _).trans (congrFun he 0),?_⟩
  intro x
  have h₂ : pair G (A ![1,0]) (auxiliary G v T A) = 0 := congrFun he 2
  have h₃ : pair G (A ![0,1]) (auxiliary G v T A) = 0 := congrFun he 3
  rw [split,pair_add,pair_symm hs _ (A _),pair_symm hs _ (A ![0,1]),h₂,h₃]
  ring

theorem normal (hs : Gᵀ = G) (hu : IsUnit (dual G v T A))
    (hv : pair G v v = 0) (hn : ∀ x, pair G v (A x) = 0) :
    IsOpposite G v A (opposite G v T A) := by
  let w := auxiliary G v T A
  obtain ⟨he,hf⟩ := linear_conditions hs hu
  have ht := (pair_symm hs v w).trans he
  constructor
  · simp only [opposite,RadialChart.pair,mulVec_add,mulVec_smul,add_dotProduct,
      smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul]
    unfold w at ht
    unfold RadialChart.pair at he ht hv
    rw [he,ht,hv]
    ring
  · simp only [opposite,RadialChart.pair,add_dotProduct,smul_dotProduct,smul_eq_mul]
    unfold RadialChart.pair at he hv
    rw [he,hv,mul_zero,add_zero]
  intro x
  simp only [opposite,RadialChart.pair,add_dotProduct,smul_dotProduct,smul_eq_mul]
  unfold RadialChart.pair at hf hn
  rw [hf,hn,mul_zero,add_zero]

theorem unique {y : Spacetime} (hs : Gᵀ = G) (hu : IsUnit (dual G v T A))
    (hv : pair G v v = 0) (hn : ∀ x, pair G v (A x) = 0)
    (hl : IsOpposite G v A l) (hy : IsOpposite G v A y) : l = y := by
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hu
  have hv' : dual G v T A *ᵥ v = ![0,pair G T v,0,0] := by
    rw [dual_mul,hv,pair_symm hs (A _) v,pair_symm hs (A ![0,1]) v,hn,hn]
  have hp : pair G T v ≠ 0 := by
    intro he
    have h0 : v = 0 := by
      apply hi
      rw [hv',he,mulVec_zero]
      funext i
      fin_cases i <;> rfl
    have ht := hl.normalized
    simp [RadialChart.pair,h0] at ht
  have hd (x : Spacetime) (hx : IsOpposite G v A x) :
      dual G v T A *ᵥ x = ![-1,pair G T x,0,0] := by
    rw [dual_mul,pair_symm hs v x,pair_symm hs (A _) x,pair_symm hs (A ![0,1]) x,
      hx.normalized,hx.orthogonal,hx.orthogonal]
  let r := (pair G T l - pair G T y) / pair G T v
  have hr : r * pair G T v = pair G T l - pair G T y := div_mul_cancel₀ _ hp
  have he : l = y + r • v := by
    apply hi
    rw [mulVec_add,mulVec_smul,hv',hd l hl,hd y hy]
    funext i
    fin_cases i <;> simp [hr]
  have hz := hl.null
  have hh := hy.null
  have hh' := hy.normalized
  have h₀ := (pair_symm hs v y).trans hh'
  rw [he] at hz
  unfold RadialChart.pair at hz hh hh' h₀ hv
  simp only [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,
    dotProduct_smul,smul_eq_mul,hh,hh',h₀,hv] at hz
  have : r = 0 := by linarith
  rw [he,this,zero_smul,add_zero]

end Normal

end

end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
