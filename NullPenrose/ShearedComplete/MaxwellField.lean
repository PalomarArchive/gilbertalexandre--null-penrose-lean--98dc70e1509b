module

public import NullPenrose.ShearedComplete.MaxwellFrame

public import NullPenrose.ShearedComplete.MaxwellVoltage
public import NullPenrose.Characteristic.SpinSphere
public import NullPenrose.ShearedComplete.PolarCurrent

/-!
# Maxwell data and the dominant energy condition for the remaining matter
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

/-- The two radial field components and the tangential covector on the
finite sheet. No exterior data are prescribed. -/
structure Field where
  p : Screen.Base → ℝ
  b : Screen.Base → ℝ
  t : Screen.Base → V3
  hp : Continuous p
  hb : Continuous b
  ht : ContDiff ℝ 2 t
  tangent : ∀ z, z.2 ∈ S2 → t z ⬝ᵥ z.2 = 0

namespace Field

variable (D : Field) (S : Physical)

/-- Hodge star in the physical section metric. -/
def star (z : Screen.Base) := crossProduct z.2 (S.hInv z (D.t z))
def density (p : Screen.Base → ℝ) (s : ℝ) (x : V3) := S.q (s,x) * p (s,x)
def normSq (z : Screen.Base) (v : V3) := S.hInv z v ⬝ᵥ v / S.q z

def remainingJ (z : Screen.Base) :=
  S.Jm z.1 z.2 - (2:ℝ) • (D.p z • D.t z - D.b z • D.star S z)

def matterDEC (ω : Angle) (s : ℝ) : Prop :=
  let z := (s,sky ω)
  let j := (S.X ω).j s - normSq S z (D.t z)
  let e := S.e s (sky ω) - (D.p z ^ 2 + D.b z ^ 2)
  0 ≤ j ∧ 0 ≤ e ∧ normSq S z (D.remainingJ S z) ≤ 4 * j * e

/-- Closure of the restrictions of the Maxwell two-form and its dual, and
the energy condition after subtracting the Maxwell tensor. -/
structure Equations : Prop where
  electric : ∀ ω s, 0 < s → s < S.T (sky ω) →
    HasDerivAt (fun t => density S D.p t (sky ω))
      (divZS (current (D.star S)) s ω) s
  magnetic : ∀ ω s, 0 < s → s < S.T (sky ω) →
    HasDerivAt (fun t => density S D.b t (sky ω))
      (divZS (current D.t) s ω) s
  dec : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, D.matterDEC S ω s

theorem smooth_star : ContDiff ℝ 2 (D.star S) :=
  Horizon.cross_smooth contDiff_snd (S.hInv_C2.clm_apply D.ht)

theorem raised (s : ℝ) {x : V3} (hx : x ∈ S2) :
    current (D.star S) s x = S.hInv (s,x) (D.t (s,x)) := by
  unfold current star
  rw [← cross_anticomm x _,Horizon.turn_turn hx (S.hInv_tan hx _ _),neg_neg]

theorem flux {p : Screen.Base → ℝ} {v : Screen.Base → V3} (hp : Continuous p)
    (hv : ContDiff ℝ 2 v)
    (hd : ∀ ω s, 0 < s → s < S.T (sky ω) →
      HasDerivAt (fun t => density S p t (sky ω)) (divZS (current v) s ω) s) :
    Flux S.T (density S p) (current v) := by
  refine ⟨S.time.of_le (by norm_num),fun ω => (S.positive _ (nVec_dot_self _ _)).le,
    S.q_C2.continuous.mul hp,?_,fun s _ ω _ => current_tan _ _ _,hd⟩
  exact regular_of_smooth (ψ := current v) (r := id) continuous_id
    (fun _ _ _ => (Horizon.cross_smooth hv contDiff_snd).contDiffAt)

theorem electric_flux (h : D.Equations S) :
    Flux S.T (density S D.p) (current (D.star S)) :=
  flux S D.hp (D.smooth_star S) h.electric

theorem magnetic_flux (h : D.Equations S) :
    Flux S.T (density S D.b) (current D.t) :=
  flux S D.hb D.ht h.magnetic

theorem project_star (ω : Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let M := E (S.X ω) s
    let v := project (axes ω) (D.t (s,sky ω))
    P M (project (axes ω) (D.star S (s,sky ω))) = ![-P M v 1,P M v 0] := by
  let M := E (S.X ω) s
  let v := project (axes ω) (D.t (s,sky ω))
  let W := S.hInv (s,sky ω) (D.t (s,sky ω))
  let u := project (axes ω) W
  have he : project (axes ω) (D.star S (s,sky ω)) = ![-u 1,u 0] := by
    ext i
    fin_cases i
    · exact Horizon.turn_left (axes_frame ω) W
    · exact Horizon.turn_right (axes_frame ω) W
  dsimp only
  rw [he]
  change P M ![-u 1,u 0] = ![-P M v 1,P M v 0]
  have hu : u = ((1 / M.det) • (adj M * (adj M)ᵀ)) *ᵥ v := S.hInv_project ω hs _
  have hd : M.det ≠ 0 := (det_E_pos _ hs.1).ne'
  rw [hu]
  ext i
  fin_cases i <;> simp only [P,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp [adj] <;>
    field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem normSq_eq (ω : Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) (v : V3) :
    let M := E (S.X ω) s
    normSq S (s,sky ω) v = sq (P M (project (axes ω) v)) / M.det ^ 2 := by
  dsimp only [normSq,sky]
  rw [S.hInv_square ω hs]
  simp only [sq,P,NullConstraints.evF,NullConstraints.tinv]
  simp [cof]
  ring

lemma residual_eq (ω : Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let M := E (S.X ω) s
    let z := (s,sky ω)
    residual M (project (axes ω) (D.star S z)) (components S.Jm ω s) (D.p z) (D.b z) =
      P M (project (axes ω) (D.remainingJ S z)) := by
  let M := E (S.X ω) s
  let z := (s,sky ω)
  have hd : M.det ≠ 0 := (det_E_pos _ hs.1).ne'
  have hv := D.project_star S ω hs
  dsimp only at hv ⊢
  have hsub (a b : Plane) : P M (a-b) = P M a - P M b := by
    simp only [P_eq,mulVec_sub]
  have hsm (c : ℝ) (v : Plane) : P M (c • v) = c • P M v := by
    simp only [P_eq,mulVec_smul]
  unfold residual remainingJ epsilon
  simp only [project_sub,project_smul,← show M = E (S.X ω) s from rfl,hsub,hsm]
  change P M (project (axes ω) (D.star S z)) = _ at hv
  dsimp only [z] at hv
  rw [hv]
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [components,sky,momentum] <;> field_simp <;> ring

/-- The frame inequality is exactly the remaining-matter DEC after Hodge
rotation and raising indices with the section metric. -/
theorem dominant (h : D.Equations S) (ω : Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let z := (s,sky ω)
    Dominant (E (S.X ω) s) (project (axes ω) (D.star S z)) (components S.Jm ω s)
      ((S.X ω).j s) (S.e s (sky ω)) (D.p z) (D.b z) := by
  let M := E (S.X ω) s
  let z := (s,sky ω)
  have hd : 0 < (E (S.X ω) s).det := det_E_pos _ hs.1
  have he : Complex.normSq (epsilon M (project (axes ω) (D.star S z))) =
      normSq S z (D.t z) := by
    dsimp only [epsilon,M,z]
    rw [D.project_star S ω hs,normSq_eq S ω hs]
    simp [Complex.normSq_apply,sq]
    ring
  obtain ⟨hn,hp,hb⟩ := h.dec ω s hs
  dsimp only at hn hp hb ⊢
  dsimp only [M,z] at he
  rw [normSq_eq S ω hs,div_le_iff₀ (sq_pos_of_pos hd)] at hb
  refine ⟨by rw [he]; exact hn,hp,?_⟩
  rw [he,D.residual_eq S ω hs]
  exact hb.trans_eq (by ring)

end Field

end Maxwell

end RN


end

end NullPenrose.ShearedFit
