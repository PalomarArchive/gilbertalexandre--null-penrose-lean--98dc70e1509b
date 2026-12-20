module

public import NullPenrose.Characteristic.MaxwellForm

/-!
# Source-free Maxwell constraints from the two closed pullbacks

The angular flux terms are differentiated before any specialization to
zero null flux. Vanishing of the outgoing Maxwell components on a
moving open cap is sufficient, since the differentiated directions are
tangent to that cap.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

namespace Maxwell

variable (M : Maxwell) (F : Fields)

lemma form_C1 (a b : E) : ContDiff ℝ 1 (fun z => M.form F z a b) :=
  let ht : ContDiff ℝ 1 (fun z : ℝ × V3 => triple z.2 a.2.2 b.2.2) :=
    contDiff_dot contDiff_snd contDiff_const
  let H (G : ℝ × V3 → V3) (hG : ContDiff ℝ 1 G) (r s : ℝ) :
      ContDiff ℝ 1 (fun z => r * (G z ⬝ᵥ b.2.2) - s * (G z ⬝ᵥ a.2.2)) :=
    (contDiff_const.mul (contDiff_dot hG contDiff_const)).sub
      (contDiff_const.mul (contDiff_dot hG contDiff_const))
  (((M.hP.mul contDiff_const).add ((F.hq1.mul M.hB).mul ht)).add (H M.t M.ht _ _)).add
    (H M.j M.hj _ _)

/-- Exterior derivative, using constant ambient extensions of the three
vectors. The chosen extension is evaluated only on horizon directions. -/
def exterior (z : ℝ × V3) (a b c : E) : ℝ :=
  fderiv ℝ (fun y => M.form F y b c) z (foot a) -
    fderiv ℝ (fun y => M.form F y a c) z (foot b) +
    fderiv ℝ (fun y => M.form F y a b) z (foot c)

def closed (s θ φ : ℝ) : Prop :=
  M.exterior F (s, nVec θ φ) ell (horizontal (eθ θ φ)) (horizontal (eφ θ φ)) = 0

lemma transverse_zero {T : V3 → ℝ} (hT : Continuous T) {s θ φ : ℝ}
    (h : ∀ θ φ, s < T (nVec θ φ) → M.t (s, nVec θ φ) = 0)
    (hs : s < T (nVec θ φ)) {e : V3} (he : e ⬝ᵥ e = 1)
    (hx : nVec θ φ ⬝ᵥ e = 0) (f : V3) :
    fderiv ℝ (fun y => M.form F y ell (horizontal f)) (s, nVec θ φ) (0, e) = 0 := by
  have hc := M.form_C1 F ell (horizontal f)
  rw [← fderiv_slice ((hc.differentiable one_ne_zero) _),
    fderiv_cap (contDiff_slice hc s) (g := fun _ => 0) contDiff_const hT
      (fun θ φ hn => by rw [M.form_ell, h θ φ hn, zero_dotProduct]) hs he hx]
  simp

lemma closure_iff {T : V3 → ℝ} (hT : Continuous T) {s θ φ : ℝ}
    (h : ∀ θ φ, s < T (nVec θ φ) → M.t (s, nVec θ φ) = 0)
    (hs : s < T (nVec θ φ)) :
    M.closed F s θ φ ↔
      HasDerivAt (fun t => F.q (t, nVec θ φ) * M.B (t, nVec θ φ)) 0 s := by
  have hd := hasDerivAt_ds
    ((M.form_C1 F (horizontal (eθ θ φ)) (horizontal (eφ θ φ))).differentiable one_ne_zero)
    s (nVec θ φ)
  simp only [M.form_area] at hd
  rw [closed, exterior, Fields.foot_ell, Fields.foot_horizontal, Fields.foot_horizontal,
    M.transverse_zero F hT h hs (eθ_dot_self θ φ) (nVec_dot_eθ θ φ),
    M.transverse_zero F hT h hs (eφ_dot_self θ φ) (nVec_dot_eφ θ φ), sub_zero, add_zero]
  constructor
  · intro h0
    unfold ds at hd
    rw [h0] at hd
    exact hd
  · exact hd.unique

/-- The two Maxwell equations and a remainder nonnegative in the two
null contractions. The uncharged geometric hypotheses are independent. -/
structure SourceFree (ν : ℝ) (T : V3 → ℝ) : Prop where
  faraday : ∀ θ φ, ∀ s ∈ Ioo 0 (T (nVec θ φ)), M.closed F s θ φ
  gauss : ∀ θ φ, ∀ s ∈ Ioo 0 (T (nVec θ φ)), M.dual.closed F s θ φ
  ll : ∀ θ φ, ∀ s ∈ Ioo 0 (T (nVec θ φ)), M.stress F s θ φ ell ell ≤ F.RicLL s θ φ
  ln : ∀ θ φ, ∀ s ∈ Icc 0 (T (nVec θ φ)),
    M.stress F s θ φ ell other ≤ F.EinsteinLN s θ φ + 3 * ν

namespace SourceFree

variable {M F} {ν : ℝ} {T : V3 → ℝ} (H : F.Physical ν T) (D : M.SourceFree F ν T)
include H D

theorem noOutgoing (θ φ : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (T (nVec θ φ))) :
    M.t (s, nVec θ φ) = 0 := by
  have h := D.ll θ φ s hs
  rw [M.stress_null, H.null θ φ s hs, div_le_iff₀ (F.q_pos _), zero_mul] at h
  exact eq_zero_of_dot_self_le (by linarith)

theorem magnetic (θ φ : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (T (nVec θ φ))) :
    HasDerivAt (fun t => F.q (t, nVec θ φ) * M.B (t, nVec θ φ)) 0 s :=
  (M.closure_iff F H.smooth.continuous
    (fun θ φ ht => D.noOutgoing H θ φ ⟨hs.1, ht⟩) hs.2).mp (D.faraday θ φ s hs)

theorem electric (θ φ : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (T (nVec θ φ))) :
    HasDerivAt (fun t => F.q (t, nVec θ φ) * M.P (t, nVec θ φ)) 0 s := by
  have h := (M.dual.closure_iff F H.smooth.continuous
    (fun θ φ ht => by simp [dual, D.noOutgoing H θ φ ⟨hs.1, ht⟩]) hs.2).mp (D.gauss θ φ s hs)
  simpa [dual, Pi.neg_def] using h.neg

def sheet : ChargedSheet where
  toSmoothBalanceSheet := H.sheet
  P := M.P
  B := M.B
  hP := M.hP.continuous
  hB := M.hB.continuous
  gaussE := fun θ φ _ hs => D.electric H θ φ hs
  gaussB := fun θ φ _ hs => D.magnetic H θ φ hs
  energy θ φ s hs := by
    change _ ≤ F.energy ν (s, nVec θ φ)
    rw [F.energy_eq]
    have h := D.ln θ φ s hs
    rw [M.stress_cross] at h
    exact h
  hp0nn := H.admissible.p_nonneg

end SourceFree
end Maxwell

end Collar

end

end NullPenrose.Characteristic
