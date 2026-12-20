module

public import NullPenrose.ShearedComplete.MaxwellCoulomb

/-!
# From the physical two-forms to the charged comparison laws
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

namespace Field

variable (D : Field) (S : Physical)
  {τ : ℝ} {θ : Voltage} (Z : Test θ)

theorem active_pos (ω : Angle) {s : ℝ} (hs : 0 ≤ τ+s) :
    0 < (Current.active S τ ω Z s).det := by
  rw [active_det S τ ω Z hs]
  exact sq_pos_of_pos ((S.X ω).r_pos hs)

theorem basis_project (ω : Angle) (v : V3) :
    project (Z.basis ω) v = Turn.vec (Z.angle ω) (project (axes ω) v) :=
  Turn.project_basis (Z.angle ω) (axes ω) v

theorem work (hτ : 0 ≤ τ) :
    Work S.T (density S D.p) (potential Z) Z.φ₁ (current (D.star S)) τ
      (fun ω s => (D.A S).payment S τ ω Z s / 2) := by
  constructor
  · intro ω s hs ht
    have ht' : τ+s < (S.X ω).T := by rw [S.graph]; exact ht
    have hx := add_nonneg hτ hs.le
    have hd : S.q (τ+s,sky ω) = (S.X ω).r (τ+s) ^ 2 := S.q_eq ω ⟨hx,ht'.le⟩
    rw [Current.payment,work_eq _ (active_pos S Z ω hx).ne',active_det S τ ω Z hx,
      Current.rotated,ite_eq_left ht',interior,angular_eq,density,hd,potential,max_eq_left hs.le,
      basis_project,basis_project,vec_wedge]
    simp only [A,ite_eq_left ht]
    ring
  · intro ω s hs ht
    have ht' : (S.X ω).T < τ+s := by rw [S.graph]; exact ht
    have hx := add_nonneg hτ hs.le
    have he := D.level_eq S ω hx
    rw [closedLevel,ite_eq_right ht.asymm] at he
    rw [Current.payment,work_eq _ (active_pos S Z ω hx).ne',active_det S τ ω Z hx,
      Current.rotated,ite_eq_right ht'.asymm,← he]
    simp only [wedge,Pi.zero_apply]
    ring

theorem on_tail (ω : Angle) {s : ℝ} (hs : (S.X ω).T < τ+s) :
    Dominant (Current.active S τ ω Z s) ((D.A S).rotated S τ ω Z s)
      (Turn.vec (Z.angle ω) (mixed S τ ω s)) ((S.X ω).j (τ+s))
      ((D.A S).e S τ ω s) ((D.A S).electric (τ+s,sky ω)) (D.B S (τ+s,sky ω)) := by
  rw [Current.rotated,mixed,Current.e,ite_eq_right hs.asymm,ite_eq_right hs.asymm,
    ite_eq_right hs.asymm,(S.X ω).hjtail _ hs,D.outside_energy S ω _ hs.le]
  constructor <;> simp [epsilon,P,sq,residual,momentum,Turn.vec]

theorem rotated (h : D.Equations S) (ω : Angle) {s : ℝ} (hs : 0 ≤ τ+s)
    (hne : τ+s ≠ (S.X ω).T) :
    Dominant (Current.active S τ ω Z s) ((D.A S).rotated S τ ω Z s)
      (Turn.vec (Z.angle ω) (mixed S τ ω s)) ((S.X ω).j (τ+s))
      ((D.A S).e S τ ω s) ((D.A S).electric (τ+s,sky ω)) (D.B S (τ+s,sky ω)) := by
  rcases lt_or_gt_of_ne hne with ht|ht
  · have ht' : τ+s < S.T (sky ω) := by rw [S.graph] at ht; exact ht
    simp only [Current.rotated,mixed,Current.e,A,B,ite_eq_left ht,ite_eq_left ht',basis_project]
    exact (D.dominant S h ω ⟨hs,ht.le⟩).rotate _
  · exact D.on_tail S Z ω ht

lemma voltage_identities (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    let x := sky ω
    let r := Z.radius s x
    let c := C₀ θ Z.a (Z.d ω) r
    c * g θ Z.a (Z.y x) r = Z.d ω * Z.φ₁ s x ∧
      q₀ θ Z.a r ^ 2 = Z.φ₁ s x ^ 2 + RN.f θ Z.a r * c ^ 2 := by
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  have hd : Z.d ω ^ 2 = Z.y (sky ω) := Real.sq_sqrt (Z.domain ω).hy
  have hr := Z.radius_pos hs hx
  dsimp only [Test.φ₁]
  constructor
  · unfold C₀ g q₀
    field_simp
  · rw [mul_pow,Z.D_sq hs hx]
    unfold C₀ q₀
    rw [div_pow (charge θ Z.a * Z.d ω),mul_pow,hd]
    field_simp
    ring

theorem cone (h : D.Equations S) (hτ : 0 ≤ τ) (ω : Angle) (s : ℝ) (hs : 0 < s)
    (hne : τ+s ≠ (S.X ω).T) (I : Plane) (π₀ : ℂ) :
    0 ≤ (D.A S).excess S τ ω Z s I π₀ := by
  have hx := add_nonneg hτ hs.le
  obtain ⟨hc,hq⟩ := voltage_identities Z ω hs.le
  exact (D.rotated S Z h ω hx hne).excess_nonneg (active_pos S Z ω hx)
    (Z.H ω) I _ _ _ (lker θ Z.a (Z.y (sky ω)) (Z.radius s (sky ω))) _ _ _ π₀
    (Z.f_pos hs (show sky ω ∈ S2 from nVec_dot_self _ _)) hc hq

/-- The charged comparison assumptions follow from the two Maxwell
constraints and the remaining-matter DEC, for every restart time and
every subcritical comparison field. -/
theorem laws (h : D.Equations S) (hτ : 0 ≤ τ) : (D.A S).Laws S τ Z (D.Q S) := by
  obtain ⟨hi,hg,hc⟩ := (D.electric_flux S h).gauss (voltage_weight Z) (D.work S Z hτ) hτ
  have he : (fun ω => ∫ s in Ioi (0:ℝ), (D.A S).payment S τ ω Z s) =
      fun ω => 2 * (∫ s in Ioi (0:ℝ), (D.A S).payment S τ ω Z s / 2) := by
    funext ω
    rw [MeasureTheory.integral_div]
    ring
  refine ⟨(D.coulomb S).cost τ hτ,(D.coulomb S).angular τ hτ,?_,?_,?_,D.cone S Z h hτ⟩
  · intro ω
    exact ((hi ω).const_mul (2:ℝ)).congr (Eventually.of_forall fun s => by ring)
  · rw [he]
    exact hg.const_mul _
  · rw [he,integral_const_mul,hc,Q]
    ring

end Field

end Maxwell

end RN


end

end NullPenrose.ShearedFit
