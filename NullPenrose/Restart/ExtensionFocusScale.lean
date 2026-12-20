module

public import NullPenrose.Restart.ExtensionFocusRay

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData GaugeData.Leg

namespace ExtensionFocus

set_option maxHeartbeats 500000

variable {u v i j : Index} {G : Mat} {H : Index → Mat}
  {g : Coord → Mat} {p : Coord} {Ω : Set Coord} {f : Coord → ℝ}

def scale (u v : Index) (c : ℝ) (G : Mat) : Mat :=
  Matrix.of fun i j => if i ∈ screen u v ∧ j ∈ screen u v then c * G i j else G i j

lemma scale_eq (c : ℝ) (G : Mat) (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    scale u v c G i j = c * G i j := ite_eq_left ⟨hi,hj⟩

lemma scale_fixed (c : ℝ) (G : Mat) (h : ¬(i ∈ screen u v ∧ j ∈ screen u v)) :
    scale u v c G i j = G i j := ite_eq_right h

lemma scale_symm (u v : Index) (c : ℝ) (hs : G.IsSymm) : (scale u v c G).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply,scale,Matrix.of_apply,Matrix.of_apply,hs.apply i j]
  simp only [and_comm]

variable (L : NullBlock u v G) {c : ℝ} (hc : c ≠ 0)
include L hc

theorem scale_product :
    scale u v c G * scale u v c⁻¹ G⁻¹ = 1 := by
  refine Eq.trans ?_ L.inverse
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ screen u v
  · by_cases hi : i ∈ screen u v
    · by_cases hj : j ∈ screen u v
      · rw [scale_eq _ _ hi hk,scale_eq _ _ hk hj]
        field_simp
      have hz : G⁻¹ k j = 0 := by
        by_cases h : j = u
        · rw [h,L.screen_u hk]
        rw [show j = v from by_contradiction fun he => hj (mem_screen.mpr ⟨h,he⟩),
          L.screen_v hk]
      simp [scale,hz]
    simp [scale,L.normal_zero hi hk]
  simp [scale,hk]

theorem scale_inv : (scale u v c G)⁻¹ = scale u v c⁻¹ G⁻¹ :=
  Matrix.inv_eq_right_inv (scale_product L hc)

theorem scale_block : NullBlock u v (scale u v c G) where
  distinct := L.distinct
  unit := isUnit_of_mul_isUnit_left (y := scale u v c⁻¹ G⁻¹)
    (by rw [scale_product L hc]; exact isUnit_one)
  symm := scale_symm _ _ _ L.symm
  transverse i := by simp [scale,not_u,L.transverse]
  generator i := by simp [scale,not_v,L.generator]

theorem scale_stress (F : Mat) (hf : F v v = 0) :
    stress (scale u v c G) F v v = c⁻¹ * stress G F v v := by
  rw [null_stress (scale_block L hc) _ hf,null_stress L _ hf,angularTrace,scale_inv L hc,
    angularTrace,mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [scale_eq _ _ hi hj,mul_assoc]

omit hc in
lemma raised_metric (hi : i ∈ screen u v) (j : Index) :
    (∑ k ∈ screen u v, G⁻¹ i k * G k j) = (1:Mat) i j := by
  rw [← L.sum_screen hi (fun k => G k j),← Matrix.mul_apply,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp L.unit)]

omit L hc

/-- Scaling the screen block by c and differentiating it in v gives
a scalar shift of the null second fundamental form. -/
theorem gamma_shift {b : ℝ} {J : Index → Mat}
    (L : BlockJet u v G H) (hc : c ≠ 0)
    (N : BlockJet u v (scale u v c G) J)
    (hd : ∀ k ∈ screen u v, ∀ l ∈ screen u v,
      J v k l = c * (H v k l + 2*b*G k l))
    (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    gamma (scale u v c G)⁻¹ J i v j = gamma G⁻¹ H i v j + b * (1:Mat) i j := by
  rw [raised_form N hi hj,raised_form L hi hj,← raised_metric L.toNullBlock hi j,
    scale_inv L.toNullBlock hc,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [scale_eq _ _ hi hk,hd k hk j hj]
  field_simp

end ExtensionFocus

end NullPenrose.ShearedFit.RN.Pulse.Development
