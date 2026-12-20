module

public import NullPenrose.Characteristic.ReducedQuadratic

/-!
# A calculus of boost weights for the lower-order terms of (E2)
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

/-- A component of weight `r` along a path in the first jets. Lower weights
are fixed and the current weight `K` is affine. The components above `K` are
arbitrary functions of the parameter, with no regularity assumptions. -/
structure Weight (K r : ℤ) (f : ℝ → ℝ) : Prop where
  low : r < -1 → ∀ t, f t = 0
  fixed : r < K → ∀ t, f t = f 0
  linear : r = K → LinearAlong f

/-- The corresponding condition on the grouped right hand side. Its
component of weight `r` determines the transverse jet of weight `r+1`. -/
structure SourceWeight (K r : ℤ) (f : ℝ → ℝ) : Prop where
  fixed : r + 1 < K → ∀ t, f t = f 0
  linear : r + 1 = K → LinearAlong f

variable {K r s : ℤ} {f g : ℝ → ℝ}

lemma LinearAlong.of_fixed (h : ∀ t, f t = f 0) : LinearAlong f := by
  intro t
  rw [h t, h 1]
  ring

namespace SourceWeight

lemma affine (hf : SourceWeight K r f) (h : r + 1 ≤ K) : LinearAlong f :=
  h.eq_or_lt.elim hf.linear (fun h' => LinearAlong.of_fixed (hf.fixed h'))

lemma reweight (hf : SourceWeight K r f) (he : r = s) : SourceWeight K s f :=
  he ▸ hf

lemma const (c : ℝ) : SourceWeight K r (fun _ => c) :=
  ⟨fun _ _ => rfl, fun _ => LinearAlong.const c⟩

lemma add (hf : SourceWeight K r f) (hg : SourceWeight K r g) :
    SourceWeight K r (fun t => f t + g t) :=
  ⟨fun h t => congrArg₂ (·+·) (hf.fixed h t) (hg.fixed h t),
    fun h => (hf.linear h).add (hg.linear h)⟩

lemma sub (hf : SourceWeight K r f) (hg : SourceWeight K r g) :
    SourceWeight K r (fun t => f t - g t) :=
  ⟨fun h t => congrArg₂ (·-·) (hf.fixed h t) (hg.fixed h t),
    fun h => (hf.linear h).sub (hg.linear h)⟩

lemma neg (hf : SourceWeight K r f) : SourceWeight K r (fun t => -f t) :=
  ⟨fun h t => congrArg Neg.neg (hf.fixed h t), fun h => (hf.linear h).neg⟩

lemma smul (hf : SourceWeight K r f) (c : ℝ) : SourceWeight K r (fun t => c * f t) :=
  ⟨fun h t => congrArg (c * ·) (hf.fixed h t), fun h => (hf.linear h).smul c⟩

lemma mul_const (hf : SourceWeight K r f) (c : ℝ) : SourceWeight K r (fun t => f t * c) :=
  ⟨fun h t => congrArg (· * c) (hf.fixed h t), fun h => (hf.linear h).mul_const c⟩

lemma div (hf : SourceWeight K r f) (c : ℝ) : SourceWeight K r (fun t => f t / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_const _

lemma sum {F : Index → ℝ → ℝ} (h : ∀ i, SourceWeight K r (F i)) :
    SourceWeight K r (fun t => ∑ i, F i t) :=
  ⟨fun h' t => Finset.sum_congr rfl fun i _ => (h i).fixed h' t,
    fun h' => LinearAlong.sum fun i => (h i).linear h'⟩

lemma restrictL {c : ℝ} (h : c ≠ 0 → SourceWeight K r f) :
    SourceWeight K r (fun t => c * f t) := by
  by_cases hc : c = 0
  · simpa only [hc, zero_mul] using (const (K := K) (r := r) 0)
  · exact (h hc).smul _

lemma restrictR {c : ℝ} (h : c ≠ 0 → SourceWeight K r f) :
    SourceWeight K r (fun t => f t * c) := by
  by_cases hc : c = 0
  · simpa only [hc, mul_zero] using (const (K := K) (r := r) 0)
  · exact (h hc).mul_const _

end SourceWeight

namespace Weight

lemma affine (hf : Weight K r f) (h : r ≤ K) : LinearAlong f :=
  h.eq_or_lt.elim hf.linear (fun h' => LinearAlong.of_fixed (hf.fixed h'))

lemma reweight (hf : Weight K r f) (he : r = s) : Weight K s f :=
  he ▸ hf

lemma source (hf : Weight K r f) : SourceWeight K r f :=
  ⟨fun h => hf.fixed (by omega), fun h => hf.affine (by omega)⟩

lemma zero : Weight K r (fun _ => 0) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => LinearAlong.const _⟩

lemma const (c : ℝ) (hr : -1 ≤ r) : Weight K r (fun _ => c) :=
  ⟨fun h => (h.not_ge hr).elim, fun _ _ => rfl, fun _ => LinearAlong.const c⟩

lemma add (hf : Weight K r f) (hg : Weight K r g) :
    Weight K r (fun t => f t + g t) :=
  ⟨fun h t => by simp only [hf.low h t, hg.low h t, zero_add],
    fun h t => congrArg₂ (·+·) (hf.fixed h t) (hg.fixed h t),
    fun h => (hf.linear h).add (hg.linear h)⟩

lemma sub (hf : Weight K r f) (hg : Weight K r g) :
    Weight K r (fun t => f t - g t) :=
  ⟨fun h t => by simp only [hf.low h t, hg.low h t, sub_self],
    fun h t => congrArg₂ (·-·) (hf.fixed h t) (hg.fixed h t),
    fun h => (hf.linear h).sub (hg.linear h)⟩

lemma neg (hf : Weight K r f) : Weight K r (fun t => -f t) :=
  ⟨fun h t => by simp only [hf.low h t, neg_zero],
    fun h t => congrArg Neg.neg (hf.fixed h t), fun h => (hf.linear h).neg⟩

lemma smul (hf : Weight K r f) (c : ℝ) : Weight K r (fun t => c * f t) :=
  ⟨fun h t => by simp only [hf.low h t, mul_zero],
    fun h t => congrArg (c * ·) (hf.fixed h t), fun h => (hf.linear h).smul c⟩

lemma mul_const (hf : Weight K r f) (c : ℝ) : Weight K r (fun t => f t * c) :=
  ⟨fun h t => by simp only [hf.low h t, zero_mul],
    fun h t => congrArg (· * c) (hf.fixed h t), fun h => (hf.linear h).mul_const c⟩

lemma div (hf : Weight K r f) (c : ℝ) : Weight K r (fun t => f t / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_const _

lemma sum {F : Index → ℝ → ℝ} (h : ∀ i, Weight K r (F i)) :
    Weight K r (fun t => ∑ i, F i t) :=
  ⟨fun h' t => Finset.sum_eq_zero fun i _ => (h i).low h' t,
    fun h' t => Finset.sum_congr rfl fun i _ => (h i).fixed h' t,
    fun h' => LinearAlong.sum fun i => (h i).linear h'⟩

lemma restrictL {c : ℝ} (h : c ≠ 0 → Weight K r f) :
    Weight K r (fun t => c * f t) := by
  by_cases hc : c = 0
  · simpa only [hc, zero_mul] using (zero (K := K) (r := r))
  · exact (h hc).smul _

lemma restrictR {c : ℝ} (h : c ≠ 0 → Weight K r f) :
    Weight K r (fun t => f t * c) := by
  by_cases hc : c = 0
  · simpa only [hc, mul_zero] using (zero (K := K) (r := r))
  · exact (h hc).mul_const _

/-- Each differentiated factor has weight at least `−1`. At the top
weight the other factor is therefore a known lower component. -/
lemma mul (hf : Weight K r f) (hg : Weight K s g) (hK : 0 ≤ K) :
    SourceWeight K (r+s) (fun t => f t * g t) := by
  by_cases hr : r < -1
  · simp only [hf.low hr, zero_mul]
    exact SourceWeight.const _
  by_cases hs : s < -1
  · simp only [hg.low hs, mul_zero]
    exact SourceWeight.const _
  refine ⟨fun h t => congrArg₂ (·*·) (hf.fixed (by omega) t) (hg.fixed (by omega) t), ?_⟩
  intro he
  by_cases hf' : r < K
  · have h : f = fun _ => f 0 := funext (hf.fixed hf')
    rw [h]
    exact (hg.affine (by omega)).smul _
  · have h : g = fun _ => g 0 := funext (hg.fixed (by omega))
    rw [h]
    exact (hf.affine (by omega)).mul_const _

end Weight

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
