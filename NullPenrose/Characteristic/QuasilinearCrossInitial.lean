module

public import NullPenrose.Characteristic.QuasilinearCrossTrace
public import NullPenrose.Characteristic.QuasilinearCrossSolution

/-!
# The reduced equations for a corrected short-leg jet
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Reduction Chart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Formula F} {f g : Slice → F} {K Ω : Set Plane}
  {a b V : ℝ} {q : Slice} {z : ℝ × Plane}

theorem second_restrict (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ p : Slice, p.2.1 = 0 → fderiv ℝ f p = fderiv ℝ g p)
    (hq : q.2.1 = 0) (i j : Slot) (hi : i ≠ 0) :
    second f q i j = second g q i j := by
  have hv : resetV q = q := by rw [resetV_apply,← hq]
  have ht : resetV (axis i) = axis i := by
    fin_cases i
    · exact (hi rfl).elim
    all_goals rw [resetV_apply]; rfl
  have hs (w : Slice → F) (hw : ContDiff ℝ ∞ w) :
      D (axis i) (D (axis j) w ∘ resetV) q = second w q i j := by
    have hd : ContDiff ℝ ∞ (D (axis j) w) :=
      (hw.fderiv_right (by simp)).clm_apply contDiff_const
    rw [first_comp resetV (hd.differentiable (by simp) _) _,ht,hv]
    rfl
  have hp : D (axis j) f ∘ resetV = D (axis j) g ∘ resetV := by
    funext y
    rw [Function.comp_apply,Function.comp_apply,D,D,he _ (by rw [resetV_apply])]
  rw [← hs f hf,← hs g hg,hp]

theorem op_restrict (P : Formula F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ p : Slice, p.2.1 = 0 → f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p)
    (hq : q.2.1 = 0) (hc : (P.metric (q,g q)) 0 0 = 0) :
    P.op f q = P.op g q := by
  have h₁ : first f q = first g q := by
    funext i
    rw [first,first,D,D,(he q hq).2]
  rw [Formula.op,Formula.op,(he q hq).1,h₁]
  congr 1
  unfold contract
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · rw [hi,hj,hc,zero_smul,zero_smul]
    have h₀ : second f q i j = second f q j i := congrFun (D_comm hf (axis i) (axis j)) q
    have h₂ : second g q i j = second g q j i := congrFun (D_comm hg (axis i) (axis j)) q
    rw [h₀,h₂,second_restrict hf hg (fun p hp => (he p hp).2) hq _ _ hj]
  rw [second_restrict hf hg (fun p hp => (he p hp).2) hq _ _ hi]

def TraceMatch (f g : Slice → F) (a : ℝ) (Ω : Set Plane) : Prop :=
  ∀ s ∈ Ioo a 0, ∀ x ∈ Ω,
    f (s,0,x) = g (s,0,x) ∧ fderiv ℝ f (s,0,x) (eV Plane) =
      fderiv ℝ g (s,0,x) (eV Plane)

theorem TraceMatch.jets (h : TraceMatch f g a Ω) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hΩ : IsOpen Ω) (ha : a < q.1) (hq : q.1 ≤ 0) (hx : q.2.2 ∈ Ω) (n : ℕ) :
    iteratedFDeriv ℝ n (correct f g) q = iteratedFDeriv ℝ n f q := by
  apply correct_jets hf hg hq _ n
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds ha),
    (continuous_snd.comp continuous_snd).continuousAt.eventually (hΩ.eventually_mem hx)]
    with y hy hy'
  intro hv
  rw [resetV_apply]
  exact h y.1 ⟨hy,hv⟩ y.2.2 hy'

theorem TraceMatch.first (h : TraceMatch f g a Ω) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hΩ : IsOpen Ω) (ha : a < q.1) (hq : q.1 ≤ 0) (hx : q.2.2 ∈ Ω) :
    correct f g q = f q ∧ fderiv ℝ (correct f g) q = fderiv ℝ f q := by
  have hj := h.jets hf hg hΩ ha hq hx
  refine ⟨?_,ContinuousLinearMap.ext fun v => ?_⟩
  · simpa only [iteratedFDeriv_zero_apply] using DFunLike.congr_fun (hj 0) (fun _ => 0)
  simpa only [iteratedFDeriv_one_apply] using DFunLike.congr_fun (hj 1) (fun _ => v)

def Admissible (P : Formula F) (f : Slice → F) (q : Slice) : Prop :=
  (q,f q) ∈ P.domain ∧ Canonical (P.metric (q,f q)) ∧ P.op f q = 0

/-- On the known side the entire jet persists. On the new short leg a
first jet suffices since the pure normal second derivative has zero
coefficient in the reduced equations. -/
theorem TraceMatch.initial {Z : Set Slice}
    (h : TraceMatch f g a Ω) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hΩ : IsOpen Ω) (hs : ∀ q ∈ Z, a < q.1 ∧ q.2.2 ∈ Ω)
    (hl : ∀ q ∈ Z, q ∈ axes → q.1 ≤ 0 → Admissible P f q)
    (hr : ∀ q ∈ Z, q.2.1 = 0 → 0 < q.1 → Admissible P g q) :
    P.Initial (correct f g) Z := by
  intro p hp hx
  rcases le_or_gt p.1 0 with h₀ | h₀
  · have hj := h.jets hf hg hΩ (hs _ hp).1 h₀ (hs _ hp).2
    obtain ⟨h₁,h₂⟩ := op_of_jets P (correct_smooth hf hg).contDiffAt hf.contDiffAt hj
    rw [h₁,h₂]
    exact hl p hp hx h₀
  have hv := (show p.1 = 0 ∨ p.2.1 = 0 from hx).resolve_left h₀.ne'
  have hu := hr p hp hv h₀
  rw [(correct_short hf hg hv).1,
    op_restrict P (correct_smooth hf hg) hg (fun _ hq => correct_short hf hg hq) hv hu.2.1.vv]
  exact hu

end NullPenrose.Characteristic.Goursat.Crossing
