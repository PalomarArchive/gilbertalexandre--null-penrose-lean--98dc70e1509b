module

public import NullPenrose.Uniformization.BondiRNSheet

/-!
# Charged RN measurements in an arbitrary basis

Express the Coulomb trace through the pulled-back metric, oriented area
and a single tangent evaluation of the exterior two-form. The residual
dominant condition makes the mixed components automatic when the two
null fluxes are pure electromagnetic.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open NullPenrose.Characteristic.Momentum (Plane P)

/-- The direct Coulomb and pure-stress equations for angular metric M,
Killing projection P and measured transverse field v. -/
def CoulombTrace (θ a y r : ℝ) (L : Coordinates) (T : Fin 2 → Coordinates)
    (M : M2) (P v : Plane) (E B j e : ℝ) : Prop :=
  let F (u w : Coordinates) := θ * a / r^2 * (u.2.1 * w.1 - u.1 * w.2.1)
  let α (i : Fin 2) := F L (T i)
  ∃ V d : Plane, M *ᵥ V = P ∧ M *ᵥ d = α ∧
    v = √(M.det) • ![-d 1,d 0] ∧ E = F L (1,0,0) + (V ⬝ᵥ α) ∧
    B = F (T 0) (T 1) / √(M.det) ∧
    j = (θ * a * √y / r^3)^2 ∧ e = E^2 + B^2

def raiseAxis (M : M2) (c : ℝ) : Plane :=
  (c / M.det) • ![M 1 1,-M 1 0]

lemma raiseAxis_mul {M : M2} (hm : M.det ≠ 0) (c : ℝ) :
    (Mᵀ*M) *ᵥ raiseAxis M c = c • M 0 := by
  have he : M *ᵥ raiseAxis M c = ![c,0] := by
    ext i
    fin_cases i <;> simp [raiseAxis,mulVec,dotProduct,Fin.sum_univ_two,det_fin_two] <;>
      rw [det_fin_two] at hm <;> field_simp <;> ring
  rw [←mulVec_mulVec,he]
  ext i
  simp [mulVec,dotProduct,Fin.sum_univ_two,mul_comm]

lemma axis_rotation {M : M2} (hm : M.det ≠ 0) (c : ℝ) :
    M.det • ![-(raiseAxis M c) 1,raiseAxis M c 0] = c • M 1 := by
  ext i
  fin_cases i <;> simp [raiseAxis] <;> field_simp

lemma normal_coulomb (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) :
    let r := Z.radius s (sky ω)
    maxwell θ Z.a r (generator Z ω r) (normal Z p ω s) =
      maxwell θ Z.a r (generator Z ω r) timeField + (shift Z p ω s ⬝ᵥ waveTrace Z p ω s) := by
  dsimp only
  rw [normal,maxwell_shift,maxwell_shift,maxwell_shift,maxwell_self,mul_zero,add_zero,add_assoc]
  simp [dotProduct,Fin.sum_univ_two,waveTrace]

variable {M : M2} {v J : Plane} {E B j e : ℝ}

lemma pure_iff (hd : M.det ≠ 0) (hh : Maxwell.Dominant M v J j e E B)
    {c : ℝ} (hv : v = c • M 1) :
    PureStress M v J j e E B ↔ j = c^2 ∧ e = E^2+B^2 := by
  have hu := (Maxwell.epsilon_iff (v := v) (C := c) hd).mpr hv
  have he : Complex.normSq (epsilon M v) = c ^ 2 := by
    rw [hu,Complex.normSq_ofReal]
    ring
  rw [pureStress_iff,he]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  rintro ⟨hj,h₀⟩
  refine ⟨hj,h₀,?_⟩
  have hb := hh.bound
  rw [he,←hj,sub_self,mul_zero,zero_mul] at hb
  have hi : ∀ i, Maxwell.residual M v J E B i = 0 := by
    intro i
    unfold sq at hb
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (Maxwell.residual M v J E B 0),
      sq_nonneg (Maxwell.residual M v J E B 1)]
  exact funext hi

variable {p : V3 → ℝ} (hp : Generates Z p) (h : Realized S Z)
  (ω : Angle) (hs : 0 ≤ s)

include hp h hs in
theorem trace_iff
    (hh : Maxwell.Dominant (coframe Z ω (Z.radius s (sky ω))) v J j e E B) :
    let r := Z.radius s (sky ω)
    let M := coframe Z ω r
    CoulombTrace θ Z.a (Z.y (sky ω)) r (deriv (fun u => sheet Z p u (sky ω)) s)
        (angular Z p ω s) (screenMetric Z p ω s) (projection Z p ω s) v E B j e ↔
      Coulomb Z p ω s v E B ∧ PureStress M v J j e E B := by
  let r := Z.radius s (sky ω)
  let M := coframe Z ω r
  let c := C₀ θ Z.a (Z.d ω) r
  let Q := screenMetric Z p ω s
  let P := projection Z p ω s
  let α := waveTrace Z p ω s
  let V := shift Z p ω s
  let d := raiseAxis M c
  have hd : 0 < M.det := h.positive ω ((Z.domain ω).ge hs)
  have hm : Q = Mᵀ * M := screen_eq hp ω hs
  have hu : √Q.det = M.det := by
    rw [hm,det_mul,det_transpose,←pow_two,Real.sqrt_sq hd.le]
  have hi : Function.Injective Q.mulVec := by
    rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,hm,det_mul,det_transpose]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hd.ne' hd.ne')
  have hv : Q *ᵥ V = P := shift_dual hp h ω hs
  have ht : Q *ᵥ d = α := by
    rw [hm,raiseAxis_mul hd.ne']
    exact (funext (maxwell_outgoing hp ω hs)).symm

  have hw : √Q.det • ![-d 1,d 0] = c • M 1 := by
    rw [hu]; exact axis_rotation hd.ne' _
  have he : screenStar M α = c • M 1 := maxwell_dual hp h ω hs
  have hE := normal_coulomb Z p ω s
  dsimp only
  rw [(generator_eq Z p ω hs).deriv]
  let F := maxwell θ Z.a r
  let T := angular Z p ω s
  change (∃ V' d' : Plane, Q *ᵥ V' = P ∧ Q *ᵥ d' = α ∧
    v = √Q.det • ![-d' 1,d' 0] ∧ E = F (generator Z ω r) timeField + (V' ⬝ᵥ α) ∧
    B = F (T 0) (T 1) / √Q.det ∧
    j = c^2 ∧ e = E^2+B^2) ↔ _
  constructor
  · rintro ⟨V',d',hv',hd',hw',hE',hB,hj,h₀⟩
    rw [hi (hv'.trans hv.symm)] at hE'
    rw [hi (hd'.trans ht.symm),hw] at hw'
    rw [hu] at hB
    exact ⟨⟨hw'.trans he.symm,hE'.trans hE.symm,hB⟩,(pure_iff hd.ne' hh hw').mpr ⟨hj,h₀⟩⟩
  rintro ⟨hC,hP⟩
  have he' := hC.wave.trans he
  exact ⟨V,d,hv,ht,he'.trans hw.symm,hC.electric.trans hE,
    by rw [hu]; exact hC.magnetic,(pure_iff hd.ne' hh he').mp hP⟩

def Trace (S : Complete) (A : Radiation) (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) :=
  CoulombTrace θ Z.a (Z.y (sky ω)) (Z.radius s (sky ω))
    (deriv (fun u => sheet Z p u (sky ω)) s)
    (angular Z p ω s) (screenMetric Z p ω s) (projection Z p ω s)
    (components Z ω (A.star (s,sky ω))) (A.electric (s,sky ω))
    (A.magnetic (s,sky ω)) ((S.X ω).j s) (S.e (s,sky ω))

lemma trace_observation {A : Radiation} {p : V3 → ℝ}
    (h : Sheet S Z p) (ω : Angle) (hs : 0 < s) (hd : A.Cone S ω s) :
    Trace S A Z p ω s ↔
      Coulomb Z p ω s (components Z ω (A.star (s,sky ω)))
        (A.electric (s,sky ω)) (A.magnetic (s,sky ω)) ∧
      PureStress (coframe Z ω (Z.radius s (sky ω)))
        (components Z ω (A.star (s,sky ω))) (components Z ω (S.Jm (s,sky ω)))
        ((S.X ω).j s) (S.e (s,sky ω)) (A.electric (s,sky ω)) (A.magnetic (s,sky ω)) := by
  apply trace_iff h.potential h.rows ω hs.le
  rw [←h.rows ω s hs.le,D3Ray.rotated_M,components_eq Z ω (S.Jm _)]
  exact A.dominant S Z ω s hd

theorem rn_trace_iff {A : Radiation} {p : V3 → ℝ}
    (hd : ∀ ω s, 0 < s → A.Cone S ω s) :
    ReissnerNordstrom S A Z p ↔ Sheet S Z p ∧ ∀ ω s, 0 < s → Trace S A Z p ω s := by
  constructor
  · intro he
    exact ⟨he.toSheet,fun ω s hs =>
      (trace_observation he.toSheet ω hs (hd ω s hs)).mpr
        ⟨he.maxwell ω s hs,he.electrovac ω s hs⟩⟩
  rintro ⟨h,ht⟩
  have he := fun ω s hs => (trace_observation h ω hs (hd ω s hs)).mp (ht ω s hs)
  exact ⟨h,fun ω s hs => (he ω s hs).1,fun ω s hs => (he ω s hs).2⟩

end Exterior

end NullPenrose.ShearedFit.RN
