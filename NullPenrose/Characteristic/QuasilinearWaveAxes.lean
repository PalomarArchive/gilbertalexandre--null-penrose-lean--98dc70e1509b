module

public import NullPenrose.Characteristic.QuasilinearWaveDomains
public import NullPenrose.Characteristic.QuasilinearWaveRecover

/-!
# Preservation of the null faces under periodization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.Characteristic.Goursat
open Chart Reduction NullPenrose.Characteristic.Quasilinear.Wave.Lattice
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u w z : Point → F} {p : Point} {a b : ℝ}

variable {P : Principal F} {L t : ℝ} {g : Slice → F}
variable {R : Reduced Plane F} {f : Slice → F} {B : ℝ → Slice → F}
variable {U V ε : ℝ} {K : Set Plane} {φ : Point → ℝ}

theorem center_longitudinal (hp : p.2 0 ∈ Icc (-(1/2) : ℝ) (1/2))
    (hx : ‖(center p).2‖ < 1/3) : (center p).2 0 = p.2 0 := by
  have hn : |(center p).2 0| < 1/3 := (norm_le_pi_norm _ 0).trans_lt hx
  have hz : Lattice.shift p 0 = 0 := by
    by_contra h
    have hh : (1:ℝ) ≤ |(Lattice.shift p 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have h' := abs_lt.mp hn
    change -(1/3) < p.2 0 + (Lattice.shift p 0 : ℝ) ∧ p.2 0 + (Lattice.shift p 0 : ℝ) < 1/3 at h'
    exact (not_lt_of_ge hh) (abs_lt.mpr ⟨by linarith [hp.2],by linarith [hp.1]⟩)
  simp [Lattice.center,translate,hz]

theorem quadrant_pullback (h : Approximation R f g B U V K)
    (hε : 0 < ε) (hx : ∀ p : Point, B ε (decode L p) ≠ 0 → ‖p.2‖ < 1/3)
    (φ : Point → ℝ) (t : ℝ) :
    QuadrantSupport (fun p => φ (center p) • B ε (decode L (center p))) L t := by
  intro p _ hz hp
  suffices B ε (decode L (center p)) = 0 by simp only [this,smul_zero]
  by_contra hn
  have he := corner_future h hε hn
  rw [center_longitudinal hz (hx _ hn)] at he
  change |L * p.2 0| ≤ p.1 at he
  rcases hp with hp | hp
  · exact hp.not_ge (abs_le.mp he).2
  rw [neg_mul] at hp
  exact hp.not_ge (neg_le.mp (abs_le.mp he).1)

private theorem axis_data {V : Type} {Q : Equation F V}
    (hh : ‖(center p).2‖ < 1/3 →
      Q.B (center p,0) = 0 ∧ Q.C (center p,0) 0 0 = (L^2)⁻¹) :
    (Q.periodize L).B (p,0) = 0 ∧ (Q.periodize L).C (p,0) 0 0 = (L^2)⁻¹ := by
  by_cases hx : ‖(center p).2‖ < 1/3
  · have he := hh hx
    simp [Equation.periodize,wrap,blend,he.1,he.2,baseline]
    ring
  simp [Equation.periodize,wrap,blend,cutoff_zero (le_of_not_gt hx),baseline]

private theorem axis_sign {M : Coeff} {D : Space} (hL : 0 < L)
    (h : D = 0 ∧ M 0 0 = (L^2)⁻¹) {k : ℝ} (hk : k^2 = L^2) :
    Nonspacelike D M k := by
  simp [Nonspacelike,h.1,h.2,hk,inv_mul_cancel₀ (pow_ne_zero 2 hL.ne')]

theorem causal_normalized (hL : 0 < L) (ht : t ≤ L/2)
    (hc : ∀ q : Slice, q.1 = 0 ∨ q.2.1 = 0 → Canonical (P.metric (q,g q))) :
    (((P.normalized L).perturbation (g ∘ decode L)).periodize L).CausalAxes L t := by
  intro p hp
  have haxis (hx : ‖(center p).2‖ < 1/3)
      (he : p.1 = L * p.2 0 ∨ p.1 = -L * p.2 0) :
      ((P.normalized L).perturbation (g ∘ decode L)).B (center p,0) = 0 ∧
      ((P.normalized L).perturbation (g ∘ decode L)).C (center p,0) 0 0 = (L^2)⁻¹ := by
    have hz : p.2 0 ∈ Icc (-(1/2) : ℝ) (1/2) := by
      have he' := hp.2.trans ht
      constructor <;> apply (mul_le_mul_iff_right₀ hL).mp <;>
        rcases he with he | he <;> linarith [hp.1]
    have hd : (decode L (center p)).1 = 0 ∨ (decode L (center p)).2.1 = 0 := by
      rw [decode_apply]
      simp only [center_longitudinal hz hx]
      change (p.1-L*p.2 0)/2 = 0 ∨ (p.1+L*p.2 0)/2 = 0
      rcases he with he | he
      · left; linarith
      right; linarith
    have he' := P.normalized_axis (L := L) (p := center p)
      (u := g (decode L (center p))) (hc _ hd)
    simpa only [Operator.perturbation,Function.comp_apply,add_zero] using ⟨he'.1,he'.2.1⟩
  exact ⟨fun e => axis_sign hL (axis_data fun hx => haxis hx (.inl e)) (neg_sq L),
    fun e => axis_sign hL (axis_data fun hx => haxis hx (.inr e)) rfl⟩

end NullPenrose.Characteristic.Quasilinear.Wave
