module

public import NullPenrose.Uniformization.BondiRNNormal
public import NullPenrose.ShearedComplete.RadiationState

/-!
# The electromagnetic field measured by the reconstructed screen

Compute all three characteristic traces of the radial Maxwell
two-form. Its electric and magnetic parts are measured in the
moving null frame. Both displacement terms are retained.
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

lemma maxwell_shift (θ : Voltage) (a r : ℝ) (u v w : Coordinates) (c : ℝ) :
    maxwell θ a r u (v + c • w) = maxwell θ a r u v + c * maxwell θ a r u w := by
  simp only [maxwell,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma maxwell_self (θ : Voltage) (a r : ℝ) (u : Coordinates) :
    maxwell θ a r u u = 0 := by unfold maxwell; ring

lemma maxwell_wedge (Z : Test θ) (ω : Angle) (hr : Z.a ≤ r)
    (u v : Coordinates) :
    maxwell θ Z.a r u v =
      (-metric θ Z.a r timeField u) * maxwell θ Z.a r (generator Z ω r) v -
      (-metric θ Z.a r timeField v) * maxwell θ Z.a r (generator Z ω r) u := by
  simp only [metric,timeField,generator,maxwell,zero_dotProduct]
  linear_combination -(q₀ θ Z.a r * (u.2.1 * v.1 - u.1 * v.2.1)) *
    conservation (subcritical Z ω) hr

lemma wedge_magnetic {M : M2} (hd : M.det ≠ 0) (w : Plane) :
    w 0 * M 0 1 - w 1 * M 0 0 = -M.det * displacement M w 1 := by
  simp only [displacement,P,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  field_simp
  ring

variable {p : V3 → ℝ} (hp : Generates Z p) (h : Realized S Z) (ω : Angle) (hs : 0 ≤ s)

include hp hs

lemma maxwell_outgoing (i : Fin 2) :
    let r := Z.radius s (sky ω)
    maxwell θ Z.a r (generator Z ω r) (angular Z p ω s i) =
      C₀ θ Z.a (Z.d ω) r * coframe Z ω r 0 i := by
  have hr : Z.a ≤ Z.radius s (sky ω) := (Z.domain ω).ge hs
  have hn := (Z.ha.trans_le hr).ne'
  dsimp only
  rw [angular,screenJet_eq hp ω hs,maxwell_shift,maxwell_self,mul_zero,add_zero,
    fixedJet_eq hp ω hr,maxwell,retarded_parallel hp ω hr (basis_tangent Z ω i),first_eq Z ω hr]
  simp only [generator,g,C₀,q₀]
  field_simp
  ring

def displacementComponents (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) :=
  displacement (coframe Z ω (Z.radius s (sky ω))) (projection Z p ω s)

include h

theorem maxwell_electric :
    let r := Z.radius s (sky ω)
    maxwell θ Z.a r (generator Z ω r) (normal Z p ω s) =
      Z.φ₁ s (sky ω) + C₀ θ Z.a (Z.d ω) r * displacementComponents Z p ω s 0 := by
  have hr : Z.a ≤ Z.radius s (sky ω) := (Z.domain ω).ge hs
  have hk : maxwell θ Z.a (Z.radius s (sky ω))
      (generator Z ω (Z.radius s (sky ω))) timeField = Z.φ₁ s (sky ω) := by
    simp only [maxwell,generator,timeField,Test.φ₁,Z.d_sq,mul_one,mul_zero,sub_zero]
  dsimp only
  rw [normal,maxwell_shift,maxwell_shift,maxwell_shift,maxwell_self,
    maxwell_outgoing hp ω hs,maxwell_outgoing hp ω hs,hk,displacementComponents,
    ←frame_raise (h.positive ω hr).ne']
  simp only [mulVec,dotProduct,Fin.sum_univ_two,shift]
  ring

theorem maxwell_magnetic :
    let r := Z.radius s (sky ω)
    maxwell θ Z.a r (angular Z p ω s 0) (angular Z p ω s 1) /
      (coframe Z ω r).det =
      -(C₀ θ Z.a (Z.d ω) r * displacementComponents Z p ω s 1) := by
  have hr : Z.a ≤ Z.radius s (sky ω) := (Z.domain ω).ge hs
  have hd := (h.positive ω hr).ne'
  dsimp only
  rw [maxwell_wedge Z ω hr,maxwell_outgoing hp ω hs,maxwell_outgoing hp ω hs]
  let r := Z.radius s (sky ω)
  change (projection Z p ω s 0 * (C₀ θ Z.a (Z.d ω) r * coframe Z ω r 0 1) -
      projection Z p ω s 1 * (C₀ θ Z.a (Z.d ω) r * coframe Z ω r 0 0)) /
      (coframe Z ω r).det = _
  rw [div_eq_iff hd,displacementComponents]
  linear_combination C₀ θ Z.a (Z.d ω) r *
    wedge_magnetic hd (projection Z p ω s)

def screenStar (M : M2) (w : Plane) : Plane :=
  let c := displacement M w
  Mᵀ *ᵥ ![-c 1,c 0]

omit hp hs h in
lemma screenStar_axis {M : M2} (hm : M.det ≠ 0) (C : ℝ) :
    screenStar M (C • M 0) = C • M 1 := by
  have hc : displacement M (C • M 0) = ![C,0] := by
    ext i
    fin_cases i <;> simp [displacement,P,det_fin_two] <;>
      rw [det_fin_two] at hm <;> field_simp
    ring_nf
    simp
  rw [screenStar,hc]
  ext i
  simp [mulVec,dotProduct,Fin.sum_univ_two,mul_comm]

def waveTrace (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ) : Plane :=
  let r := Z.radius s (sky ω)
  fun i => maxwell θ Z.a r (generator Z ω r) (angular Z p ω s i)

theorem maxwell_dual :
    let r := Z.radius s (sky ω)
    screenStar (coframe Z ω r) (waveTrace Z p ω s) =
      C₀ θ Z.a (Z.d ω) r • coframe Z ω r 1 := by
  have hr : Z.a ≤ Z.radius s (sky ω) := (Z.domain ω).ge hs
  have ht : waveTrace Z p ω s =
      C₀ θ Z.a (Z.d ω) (Z.radius s (sky ω)) • coframe Z ω (Z.radius s (sky ω)) 0 :=
    funext (maxwell_outgoing hp ω hs)
  dsimp only
  rw [ht,screenStar_axis (h.positive ω hr).ne']

/-- Maxwell agreement measured using the actual null frame and the
oriented area of the actual affine screen. -/
structure Coulomb (Z : Test θ) (p : V3 → ℝ) (ω : Angle) (s : ℝ)
    (v : Plane) (E B : ℝ) : Prop where
  wave : v = screenStar (coframe Z ω (Z.radius s (sky ω))) (waveTrace Z p ω s)
  electric : E = maxwell θ Z.a (Z.radius s (sky ω))
    (generator Z ω (Z.radius s (sky ω))) (normal Z p ω s)
  magnetic : B = maxwell θ Z.a (Z.radius s (sky ω))
    (angular Z p ω s 0) (angular Z p ω s 1) / (coframe Z ω (Z.radius s (sky ω))).det

/-- Vanishing of the non-Maxwell stress contracted against the null generator. -/
@[mk_iff] structure PureStress (M : M2) (v Jm : Plane) (j e E B : ℝ) : Prop where
  focusing : j = Complex.normSq (epsilon M v)
  energy : e = E^2+B^2
  current : Maxwell.residual M v Jm E B = 0

theorem coulomb_iff (v Jm : Plane) (j e E B : ℝ) :
    let r := Z.radius s (sky ω)
    let M := coframe Z ω r
    Coulomb Z p ω s v E B ∧ PureStress M v Jm j e E B ↔
      Maxwell.RNState M v Jm (displacementComponents Z p ω s)
        j e E B (Z.φ₁ s (sky ω)) (C₀ θ Z.a (Z.d ω) r) := by
  let r := Z.radius s (sky ω)
  let M := coframe Z ω r
  let c := C₀ θ Z.a (Z.d ω) r
  have hd : M.det ≠ 0 := (h.positive ω ((Z.domain ω).ge hs)).ne'
  have ht : v = screenStar M (waveTrace Z p ω s) ↔ v = c • M 1 := by
    rw [maxwell_dual hp h ω hs]
  have he : E = maxwell θ Z.a r (generator Z ω r) (normal Z p ω s) ↔
      E - c * displacementComponents Z p ω s 0 = Z.φ₁ s (sky ω) := by
    rw [maxwell_electric hp h ω hs,sub_eq_iff_eq_add]
  have hb : B = maxwell θ Z.a r (angular Z p ω s 0) (angular Z p ω s 1) / M.det ↔
      B + c * displacementComponents Z p ω s 1 = 0 := by
    rw [maxwell_magnetic hp h ω hs,eq_neg_iff_add_eq_zero]
  have hm (hv : v = c • M 1) :
      PureStress M v Jm j e E B ↔
        j = c^2 ∧ e = E^2+B^2 ∧ P M Jm = M.det • Maxwell.momentum c E B := by
    have hε := (Maxwell.epsilon_iff (v := v) (C := c) hd).mpr hv
    rw [pureStress_iff,Maxwell.residual,hε,sub_eq_zero,Complex.normSq_ofReal]
    ring_nf
  dsimp only
  constructor
  · rintro ⟨⟨hv,hE,hB⟩,hu⟩
    obtain ⟨hj,ha,hJ⟩ := (hm (ht.mp hv)).mp hu
    exact ⟨ht.mp hv,hj,ha,hJ,he.mp hE,hb.mp hB⟩
  · intro ht'
    exact ⟨⟨ht.mpr ht'.transverse,he.mpr ht'.electric,hb.mpr ht'.magnetic⟩,
      (hm ht'.transverse).mpr ⟨ht'.focusing,ht'.energy,ht'.mixed⟩⟩

end Exterior

end NullPenrose.ShearedFit.RN
