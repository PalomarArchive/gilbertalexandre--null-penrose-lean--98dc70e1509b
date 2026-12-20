module

public import NullPenrose.Characteristic.QuasilinearSystem

/-!
# First-order symbol and symmetrizer for the reduced wave equations
-/

@[expose] public section

namespace NullPenrose.Characteristic.Quasilinear.Wave

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Bundle (F : Type) := F × F × (Axis → F)
abbrev Coeff := Axis → Axis → ℝ

def value : Bundle F →L[ℝ] F := ContinuousLinearMap.fst ℝ F _

def speed : Bundle F →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ F _).comp (ContinuousLinearMap.snd ℝ F _)

def spatial (j : Axis) : Bundle F →L[ℝ] F :=
  (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.snd ℝ F _).comp (ContinuousLinearMap.snd ℝ F _))

def spatialRow (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Axis) :
    Bundle F →L[ℝ] Axis → F :=
  ContinuousLinearMap.pi (fun j => if i = j then speed else 0)

def symbol (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Space) (C : Coeff) (i : Axis) : Bundle F →L[ℝ] Bundle F :=
  (0 : Bundle F →L[ℝ] F).prod ((B i • speed + ∑ j, C i j • spatial j : Bundle F →L[ℝ] F).prod (spatialRow F i))

theorem symbol_apply (B : Space) (C : Coeff) (i : Axis) (x : Bundle F) :
    symbol F B C i x =
      (0,B i • x.2.1 + ∑ j, C i j • x.2.2 j, fun j => if i = j then x.2.1 else 0) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (B i • speed + ∑ j, C i j • spatial j : Bundle F →L[ℝ] F) x = _
    rw [add_apply, sum_apply]
    rfl
  · funext j
    change (if i = j then speed else (0 : Bundle F →L[ℝ] F)) x = _
    by_cases h : i = j <;> simp [h,speed]

theorem symbol_smooth (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : E → Space} {C : E → Coeff}
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) (i : Axis) :
    ContDiff ℝ ∞ (fun x => symbol F (B x) (C x) i) := by
  let K : Bundle F →L[ℝ] Bundle F :=
    (0 : Bundle F →L[ℝ] F).prod ((0 : Bundle F →L[ℝ] F).prod (spatialRow F i))
  let L : F →L[ℝ] Bundle F :=
    (ContinuousLinearMap.inr ℝ F _).comp (ContinuousLinearMap.inl ℝ F _)
  let R := fun x => (B x i • speed + ∑ j, C x i j • spatial j : Bundle F →L[ℝ] F)
  have he : (fun x => symbol F (B x) (C x) i) = fun x => K + L.comp (R x) := by
    funext x
    apply ContinuousLinearMap.ext
    intro y
    change ((0:F),R x y,spatialRow F i y) =
      ((0:F),0,spatialRow F i y) + (0,R x y,0)
    simp [Prod.mk_add_mk]
  rw [he]
  have hr : ContDiff ℝ ∞ R := by unfold R; fun_prop
  exact contDiff_const.add (contDiff_const.clm_comp hr)

variable [FiniteDimensional ℝ F]

abbrev Index (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := Fin (Module.finrank ℝ F)

def component (k : Index F) : F →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord k)

def pairing (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    Bilinear F :=
  ∑ k : Index F, (component k).smulRight (component k)

def pullPair (X Y : Bundle F →L[ℝ] F) : Bilinear (Bundle F) :=
  (Y.precomp ℝ).comp ((pairing F).comp X)

def energy (C : Coeff) : Bilinear (Bundle F) :=
  pullPair value value + pullPair speed speed +
    ∑ i, ∑ j, C i j • pullPair (spatial i) (spatial j)

theorem energy_smooth : ContDiff ℝ ∞ (energy (F := F)) := by
  unfold energy
  fun_prop

theorem pairing_apply (x y : F) :
    pairing F x y = ∑ k : Index F, component k x * component k y := by
  rw [pairing, sum_apply, sum_apply]
  rfl

theorem pairing_symm (x y : F) : pairing F x y = pairing F y x := by
  rw [pairing_apply, pairing_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem component_separates {x : F} (hx : x ≠ 0) :
    ∃ k : Index F, component k x ≠ 0 := by
  by_contra! h
  apply hx
  let β := Module.finBasis ℝ F
  apply β.repr.injective
  ext i
  rw [map_zero]
  exact h i

theorem pairing_nonneg (x : F) : 0 ≤ pairing F x x := by
  rw [pairing_apply]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem pairing_pos {x : F} (hx : x ≠ 0) : 0 < pairing F x x := by
  obtain ⟨k,hk⟩ := component_separates hx
  rw [pairing_apply]
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨k,Finset.mem_univ _,mul_self_pos.mpr hk⟩

theorem energy_apply (C : Coeff) (x y : Bundle F) :
    energy C x y = pairing F x.1 y.1 + pairing F x.2.1 y.2.1 +
      ∑ i, ∑ j, C i j * pairing F (x.2.2 i) (y.2.2 j) := by
  simp only [energy, add_apply, sum_apply,
    smul_apply]
  rfl

def Positive (C : Coeff) :=
  ∀ w : Space, w ≠ 0 → 0 < ∑ i, ∑ j, C i j * w i * w j

def Symmetric (C : Coeff) := ∀ i j, C i j = C j i

def gradientForm (C : Coeff) (w : Axis → F) :=
  ∑ i, ∑ j, C i j * pairing F (w i) (w j)

theorem gradient_components (C : Coeff) (w : Axis → F) :
    gradientForm C w = ∑ k : Index F, ∑ i, ∑ j, C i j * component k (w i) *
      component k (w j) := by
  unfold gradientForm
  simp only [pairing_apply, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Index F)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {C : Coeff}

omit [FiniteDimensional ℝ F] in
theorem Positive.nonneg (hp : Positive C) (w : Space) :
    0 ≤ ∑ i, ∑ j, C i j * w i * w j := by
  by_cases h : w = 0
  · simp [h]
  exact (hp w h).le

theorem gradient_nonneg (hp : Positive C) (w : Axis → F) : 0 ≤ gradientForm C w := by
  rw [gradient_components]
  exact Finset.sum_nonneg fun k _ => hp.nonneg (fun i => component k (w i))

theorem gradient_pos (hp : Positive C) {w : Axis → F} (hw : w ≠ 0) :
    0 < gradientForm C w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  obtain ⟨k,hk⟩ := component_separates (show w i ≠ 0 from hi)
  rw [gradient_components]
  refine Finset.sum_pos' (fun l _ => hp.nonneg (fun j => component l (w j)))
    ⟨k,Finset.mem_univ _,hp (fun j => component k (w j)) ?_⟩
  intro h
  exact hk (congrFun h i)

theorem energy_pos (hp : Positive C) {x : Bundle F} (hx : x ≠ 0) :
    0 < energy C x x := by
  rw [energy_apply]
  change 0 < _ + gradientForm C x.2.2
  have ha := pairing_nonneg x.1
  have hb := pairing_nonneg x.2.1
  have hc := gradient_nonneg hp x.2.2
  by_cases h₁ : x.1 = 0
  · by_cases h₂ : x.2.1 = 0
    · have h₃ : x.2.2 ≠ 0 := fun he => hx (Prod.ext h₁ (Prod.ext h₂ he))
      exact add_pos_of_nonneg_of_pos (add_nonneg ha hb) (gradient_pos hp h₃)
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos ha (pairing_pos h₂)) hc
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (pairing_pos h₁) hb) hc

theorem energy_symm (hc : Symmetric C) (x y : Bundle F) : energy C x y = energy C y x := by
  rw [energy_apply, energy_apply, pairing_symm x.1, pairing_symm x.2.1]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hc, pairing_symm]

theorem energy_symbol (B : Space) (C : Coeff) (i : Axis) (x y : Bundle F) :
    energy C (symbol F B C i x) y = B i * pairing F x.2.1 y.2.1 +
      ∑ j, C i j * (pairing F (x.2.2 j) y.2.1 + pairing F (y.2.2 j) x.2.1) := by
  rw [energy_apply, symbol_apply]
  dsimp only
  have h (y : Axis → F) (a : F) : (∑ j, ∑ k, C j k *
      pairing F (if i = j then a else 0) (y k)) =
      ∑ k, C i k * pairing F (y k) a := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [ite_true]
      exact Finset.sum_congr rfl fun _ _ => by rw [pairing_symm]
    intro j _ hj
    simp [Ne.symm hj]
  rw [h]
  simp only [map_zero,zero_apply,zero_add,map_add,map_smul,map_sum,sum_apply,
    smul_apply,add_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,add_assoc]

theorem energy_principal (B : Space) (C : Coeff) (i : Axis) (x y : Bundle F) :
    energy C (symbol F B C i x) y = energy C (symbol F B C i y) x := by
  rw [energy_symbol, energy_symbol, pairing_symm x.2.1]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [add_comm]

theorem gradient_shift (hc : Symmetric C) (s : ℝ) (n : Space) (v : F) (w : Axis → F) :
    gradientForm C (fun i => s • w i + n i • v) = s^2 * gradientForm C w +
      2*s * (∑ i, ∑ j, n i * (C i j * pairing F (w j) v)) +
      (∑ i, ∑ j, C i j * n i * n j) * pairing F v v := by
  have he (i j : Axis) :
      C i j * pairing F (s • w i + n i • v) (s • w j + n j • v) =
        s^2 * (C i j * pairing F (w i) (w j)) +
        (s * (n i * (C i j * pairing F (w j) v)) +
         s * (n j * (C j i * pairing F (w i) v))) +
        C i j * n i * n j * pairing F v v := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    rw [hc j i, pairing_symm v (w j)]
    ring
  unfold gradientForm
  simp only [he, Finset.sum_add_distrib]
  have hm : (∑ i, ∑ j, s * (n j * (C j i * pairing F (w i) v))) =
      (∑ i, ∑ j, s * (n i * (C i j * pairing F (w j) v))) := Finset.sum_comm
  rw [hm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem energy_symbol_sum (B : Space) (C : Coeff) (n : Space) (x : Bundle F) :
    (∑ i, n i * energy C (symbol F B C i x) x) =
      (∑ i, B i * n i) * pairing F x.2.1 x.2.1 +
        2 * (∑ i, ∑ j, n i * (C i j * pairing F (x.2.2 j) x.2.1)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [energy_symbol, mul_add]
  congr 1
  · ring
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The incoming multiplier flux is positive semidefinite up to and including
characteristic normals. The completing square works for arbitrary shifts. -/
theorem flux_nonnegative {B : Space} {s : ℝ} {n : Space}
    (hc : Symmetric C) (hp : Positive C) (hs : 0 < s)
    (h : (∑ i, ∑ j, C i j * n i * n j) ≤ s * (s + ∑ i, B i * n i)) (x : Bundle F) :
    0 ≤ s * energy C x x + ∑ i, n i * energy C (symbol F B C i x) x := by
  have h₁ := gradient_nonneg hp (fun i => s • x.2.2 i + n i • x.2.1)
  rw [gradient_shift hc] at h₁
  have h₂ := mul_nonneg (sub_nonneg.mpr h) (pairing_nonneg x.2.1)
  have h₃ := mul_nonneg (sq_nonneg s) (pairing_nonneg x.1)
  apply nonneg_of_mul_nonneg_right _ hs
  rw [energy_symbol_sum, energy_apply]
  unfold gradientForm at h₁
  linarith

end

end NullPenrose.Characteristic.Quasilinear.Wave
