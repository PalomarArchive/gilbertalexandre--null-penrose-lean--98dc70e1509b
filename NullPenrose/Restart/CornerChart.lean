module

public import NullPenrose.Restart.CornerApproximation
public import NullPenrose.Restart.CornerBox

/-!
# The spacelike Cauchy chart and its affine null coordinates
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Plane := Fin 2 → ℝ
abbrev Slice := Tube Plane
abbrev Slot := Fin 4
abbrev Spacetime := Slot → ℝ

/-- T is time and the spatial coordinates are (Z,x¹,x²)/L. -/
def decode (L : ℝ) : Point →L[ℝ] Slice :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ((p.1-L*p.2 0)/2,(p.1+L*p.2 0)/2,fun i => L * p.2 i.succ)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }

def encode (L : ℝ) : Slice →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p.1+p.2.1,
        ![(p.2.1-p.1)/L,p.2.2 0/L,p.2.2 1/L])
      map_add' := by
        intros
        apply Prod.ext
        · simp; ring
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intros
        apply Prod.ext
        · simp; ring
        funext i
        fin_cases i <;> simp <;> ring }

theorem decode_apply (L : ℝ) (p : Point) :
    decode L p = ((p.1-L*p.2 0)/2,(p.1+L*p.2 0)/2,fun i => L*p.2 i.succ) := rfl

theorem encode_apply (L : ℝ) (p : Slice) :
    encode L p = (p.1+p.2.1,![(p.2.1-p.1)/L,p.2.2 0/L,p.2.2 1/L]) := rfl

variable {L : ℝ}

theorem decode_encode (hl : 0 < L) (p : Slice) : decode L (encode L p) = p := by
  rw [decode_apply,encode_apply]
  ext i
  · simp; field_simp; ring
  · simp; field_simp; ring
  · fin_cases i <;> simp <;> field_simp

theorem encode_decode (hl : 0 < L) (p : Point) : encode L (decode L p) = p := by
  rw [encode_apply,decode_apply]
  ext i
  · simp; ring
  · fin_cases i <;> simp <;> field_simp; ring

def fromChart : Spacetime →L[ℝ] Slice :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (x 1,x 0,fun i => x i.succ.succ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def toChart : Slice →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ![p.2.1,p.1,p.2.2 0,p.2.2 1]
      map_add' := by intros; funext i; fin_cases i <;> rfl
      map_smul' := by intros; funext i; fin_cases i <;> rfl }

theorem from_to (p : Slice) : fromChart (toChart p) = p := by
  ext i
  · rfl
  · rfl
  · fin_cases i <;> rfl

theorem to_from (p : Spacetime) : toChart (fromChart p) = p := by
  funext i
  fin_cases i <;> rfl

def planeAxis (i : Fin 2) : Plane := Pi.single i 1

def axis : Slot → Slice :=
  ![eV Plane,eU Plane,angular (planeAxis 0),angular (planeAxis 1)]

theorem axisX (i : Fin 2) : axis i.succ.succ = angular (planeAxis i) := by
  fin_cases i <;> rfl

theorem chart_axis (i : Slot) : fromChart (Pi.single i 1) = axis i := by
  ext j
  · fin_cases i <;> simp [fromChart,axis,eU,eV,angular]
  · fin_cases i <;> simp [fromChart,axis,eU,eV,angular]
  · fin_cases i <;> fin_cases j <;> simp [fromChart,axis,eU,eV,angular,planeAxis]

def slope (L : ℝ) (i : Slot) := encode L (axis i)

theorem slopeV (L : ℝ) : slope L 0 = time + L⁻¹ • step 0 := by
  rw [slope,encode_apply]
  ext i
  · simp [axis,time,eV,step]
  · fin_cases i <;> simp [axis,time,eV,step,one_div]

theorem slopeU (L : ℝ) : slope L 1 = time - L⁻¹ • step 0 := by
  rw [slope,encode_apply]
  ext i
  · simp [axis,time,eU,step]
  · fin_cases i <;> simp [axis,time,eU,step,div_eq_mul_inv]

theorem slopeX (L : ℝ) (i : Fin 2) :
    slope L i.succ.succ = L⁻¹ • step i.succ := by
  rw [slope,encode_apply]
  ext j
  · simp [axisX,angular,step]
  · fin_cases i <;> fin_cases j <;> simp [axis,angular,step,planeAxis,one_div]

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → F} (A : E →L[ℝ] G) {p : E}

theorem first_comp (h : DifferentiableAt ℝ f (A p)) (v : E) :
    D v (f ∘ A) p = D (A v) f (A p) := by
  unfold D
  rw [fderiv_comp p h A.differentiableAt,A.fderiv]
  rfl

theorem second_comp (h : ContDiffAt ℝ ∞ f (A p)) (v w : E) :
    D v (D w (f ∘ A)) p = D (A v) (D (A w) f) (A p) := by
  have he : D w (f ∘ A) =ᶠ[𝓝 p] D (A w) f ∘ A := by
    have hm := (h.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
    filter_upwards [(A.continuous.tendsto p).eventually hm] with q hq
    exact first_comp A (hq.differentiableAt one_ne_zero) w
  have hs : ContDiffAt ℝ ∞ (D (A w) f) (A p) :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (congrArg (fun M : E →L[ℝ] F => M v) he.fderiv_eq).trans
    (first_comp A (hs.differentiableAt (by simp)) v)

end

end Chart

end

end NullPenrose.Characteristic.Goursat
