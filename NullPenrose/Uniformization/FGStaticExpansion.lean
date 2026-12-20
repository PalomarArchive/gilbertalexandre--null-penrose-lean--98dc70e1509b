module

public import NullPenrose.Uniformization.FGStaticODE

/-!
# Cubic metric coefficients for the static exterior

The ODE fixes both the quadratic background term and the cubic mass term.
The remainder has a smooth extension through the wall, providing the
actual tensor coefficient needed by the FG construction.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
namespace Static

lemma first_regular {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    Regular (fun p => f p.1) := fun x => hf.comp (wall x) contDiffAt_fst

lemma first_event {P : ℝ → Prop} (h : ∀ᶠ z in 𝓝 (0 : ℝ), P z) :
    ∀ᶠ p in collar, P p.1 :=
  eventually_collar.mpr ((h.filter_mono nhdsWithin_le_nhds).mono (fun _ hz _ => hz))

namespace Solution

variable {γ β : ℝ} (U : Solution γ β)

lemma qReg : Regular (fun p => U.q p.1) := first_regular U.smooth
lemma dReg : Regular (fun p => U.D p.1) := first_regular U.D_smooth

lemma qNe (x : Sph) : U.q (wall x).1 ≠ 0 := by simp [wall,cut,U.q₀]
lemma dNe (x : Sph) : U.D (wall x).1 ≠ 0 := by simp [wall,cut]
lemma qdNe (x : Sph) : U.q (wall x).1 + U.D (wall x).1 ≠ 0 := by
  norm_num [wall,cut,U.q₀]

lemma charge_correction (j : ℕ) : Flat j (fun p => β * p.1^j/U.q p.1^2) :=
  ((Flat.zpow j).mul_left (Regular.const β)).div (U.qReg.pow 2)
    (fun x => pow_ne_zero _ (U.qNe x))

lemma q_second : Flat 2 (fun p => U.q p.1 - 1) := by
  have hf := U.qReg.sub (Regular.const 1)
  apply Flat.of_dz (k := 1) hf (by simp [wall,cut,U.q₀])
  have hv : Flat 1 (fun p => speed γ p.1 (U.q p.1) β) :=
    ((Flat.z.neg.add ((((Flat.zpow 2).lower (by decide : 1 ≤ 2)).mul_left
      (Regular.const γ)).div U.qReg U.qNe)).sub ((U.charge_correction 3).lower (by decide : 1 ≤ 3))).div (U.qReg.add U.dReg) U.qdNe
  apply hv.congr hf.dz
  filter_upwards [first_event U.ode, hf.differentiable] with p hy hp
  exact ((hy.1.sub_const 1).unique (hasDerivAt_radial_slice hp))

lemma d_second : Flat 2 (fun p => U.D p.1 - 1) := by
  have hq := U.q_second.mul_right (U.qReg.add (Regular.const 1))
  have hm := (((Flat.zpow 3).lower (by decide : 2 ≤ 3)).mul_left
    (Regular.const γ)).div U.qReg U.qNe
  have h := (((hq.add (Flat.zpow 2)).sub hm).add
      ((U.charge_correction 4).lower (by decide : 2 ≤ 4))).div (U.dReg.add (Regular.const 1))
    (by intro x; norm_num [wall,cut])
  apply h.congr (U.dReg.sub (Regular.const 1))
  filter_upwards [first_event U.valid] with p hv
  rw [div_eq_iff (by linarith [hv.2.1] : U.D p.1 + 1 ≠ 0)]
  linear_combination -hv.2.2

/-- The speed jet follows from the rationalized formula, without differentiating
a singular square-root expression at the wall. -/
lemma speed_jet : Flat 3 (fun p => speed γ p.1 (U.q p.1) β + p.1 / 2 - γ * p.1 ^ 2 / 2) := by
  have hi := U.q_second.neg.div U.qReg U.qNe
  have ha := ((((Flat.zpow 2).mul_left (Regular.const (2 * γ))).mul hi).lower
    (by decide : 3 ≤ 2 + 2))
  have hb := (Flat.z.sub (((Flat.zpow 2).lower (by decide : 1 ≤ 2)).mul_left
    (Regular.const γ))).mul (U.q_second.add U.d_second)
  have h := (ha.add hb).div ((U.qReg.add U.dReg).mul (Regular.const 2))
    (fun x => mul_ne_zero (U.qdNe x) (by norm_num))
  have hr := (Regular.const γ).mul (Regular.z.pow 2)
  have hb := U.charge_correction 3
  apply (h.sub (hb.div (U.qReg.add U.dReg) U.qdNe)).congr
    (((((Regular.z.neg.add (hr.div U.qReg U.qNe)).sub hb.reg).div
    (U.qReg.add U.dReg) U.qdNe).add (Regular.z.div_const 2)).sub (hr.div_const 2))
  filter_upwards [first_event U.valid] with p hv
  have hq := hv.1.ne'
  have hd := (add_pos hv.1 hv.2.1).ne'
  field_simp
  ring

lemma q_jet : Flat 4 (fun p => U.q p.1 - (minus p.1 + γ * p.1 ^ 3 / 6)) := by
  have hf := U.qReg.sub (regular_minus.add
    (((Regular.const γ).mul (Regular.z.pow 3)).div_const 6))
  apply Flat.of_dz (k := 3) hf (by simp [wall,cut,minus,U.q₀])
  apply U.speed_jet.congr hf.dz
  filter_upwards [first_event U.ode, hf.differentiable] with p hy hp
  have hz := hasDerivAt_id' p.1
  have hm := (hasDerivAt_const p.1 (1 : ℝ)).sub (((hz.pow 2).div_const 4))
  have hw := hy.1.sub (hm.add (((hz.pow 3).const_mul γ).div_const 6))
  have hx := hw.unique (hasDerivAt_radial_slice hp)
  rw [← hx]
  norm_num
  ring

/-- The angular tensor coefficient extends smoothly through z = 0. -/
theorem angular_coefficient : ∃ d : ℝ → ℝ, ContDiffAt ℝ ∞ d 0 ∧ d 0 = γ / 3 ∧
    ∀ᶠ z in 𝓝[>] 0, U.q z ^ 2 = minus z ^ 2 + z ^ 3 * d z := by
  obtain ⟨a, ha, hj⟩ := U.q_jet.factor
  let x : Sph := skyPt (0,0)
  let b (z : ℝ) := γ / 6 + z * a (cut z x)
  have hs : ContDiffAt ℝ ∞ (fun z => a (cut z x)) 0 :=
    (ha x).comp 0 (by unfold cut; fun_prop)
  have hb : ContDiffAt ℝ ∞ b 0 := contDiffAt_const.add (contDiffAt_id.mul hs)
  refine ⟨fun z => b z * (2 * minus z + z ^ 3 * b z), ?_, ?_, ?_⟩
  · unfold minus
    fun_prop
  · simp [b,minus]; ring
  filter_upwards [eventually_collar.mp hj] with z hz
  have he : U.q z = minus z + z ^ 3 * b z := by
    unfold b
    have h := hz x
    simp only [cut] at h ⊢
    linear_combination h
  rw [he]
  ring

end Solution

end Static

end NullPenrose.Uniformization.FG
end
