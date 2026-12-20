module

public import NullPenrose.ShearedComplete.CutProfile

/-!
# # Uniform angular jets on the physical label set

A local version of the C² control calculus allows the initial field and
the compactified parameters to be formed only where their denominators
are positive.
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


namespace Radiation.Cut

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Tame (K : Set E) (f : ℝ → E → G) : Prop where
  smooth : ∀ s, 0 ≤ s → ∀ x ∈ K, ContDiffAt ℝ 2 (f s) x
  bounded : ∃ C, 1 ≤ C ∧ ∀ s, 0 ≤ s → ∀ x ∈ K, JetBound (f s) x C

namespace Tame

variable {K : Set E} {f : ℝ → E → G}

lemma of_controlled (hf : Controlled f) (hK : IsCompact K) : Tame K f :=
  ⟨fun s _ _ _ => (hf.fixed s).contDiffAt,hf.bound K hK⟩

lemma static {g : E → G} (hk : IsCompact K) (hg : ∀ x ∈ K, ContDiffAt ℝ 2 g x) :
    Tame K (fun _ => g) := by
  obtain ⟨C,hc,hC⟩ := JetBound.on_compactAt hk hg
  exact ⟨fun _ _ => hg,C,hc,fun _ _ => hC⟩

lemma pair {g : ℝ → E → H} (hf : Tame K f) (hg : Tame K g) :
    Tame K (fun t x => (f t x,g t x)) where
  smooth t ht x hx := (hf.smooth t ht x hx).prodMk (hg.smooth t ht x hx)
  bounded := by
    obtain ⟨C,hc,hC⟩ := hf.bounded
    obtain ⟨D,_,hD⟩ := hg.bounded
    refine ⟨max C D,hc.trans (le_max_left _ _),fun t ht x hx => ?_⟩
    exact ((hC t ht x hx).mono (le_max_left _ _)).prod
      ((hD t ht x hx).mono (le_max_right _ _)) (hf.smooth t ht x hx) (hg.smooth t ht x hx)


lemma compose {L : Set G} {g : ℝ → G → H} (hg : Tame L g)
    (hf : Tame K f) (hm : ∀ t, 0 ≤ t → MapsTo (f t) K L) :
    Tame K (fun t => g t ∘ f t) where
  smooth t ht x hx := (hg.smooth t ht _ (hm t ht hx)).comp x (hf.smooth t ht x hx)
  bounded := by
    obtain ⟨a,ha,hA⟩ := hf.bounded
    obtain ⟨b,hb,hB⟩ := hg.bounded
    have hp := zero_le_one.trans ha
    have hq := zero_le_one.trans hb
    refine ⟨b*a+b*a*a,hb.trans ((le_mul_of_one_le_right hq ha).trans
      (le_add_of_nonneg_right (by positivity))),fun t ht x hx => ?_⟩
    exact (hB t ht _ (hm t ht hx)).comp (hA t ht x hx) ha hb
      (hf.smooth t ht x hx) (hg.smooth t ht _ (hm t ht hx))

lemma apply [FiniteDimensional ℝ G] {g : G → H} (hf : Tame K f)
    (hg : ContDiff ℝ 2 g) : Tame K (fun t x => g (f t x)) := by
  let _ := FiniteDimensional.proper ℝ G
  obtain ⟨C,_,hC⟩ := hf.bounded
  exact (static (isCompact_closedBall (0:G) C) (fun _ _ => hg.contDiffAt)).compose hf
    (fun t ht x hx => by simpa using (hC t ht x hx).val)

lemma smul {r : ℝ → E → ℝ} (hr : Tame K r) [FiniteDimensional ℝ G] (hf : Tame K f) :
    Tame K (fun t x => r t x • f t x) :=
  (hr.pair hf).apply (g := fun p : ℝ × G => p.1 • p.2) (contDiff_fst.smul contDiff_snd)


lemma scalar {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ t → |r t| ≤ 1) :
    Tame K (fun t _ => r t) where
  smooth _ _ _ _ := contDiffAt_const
  bounded := by
    refine ⟨1,le_rfl,fun t ht x _ => ?_⟩
    apply JetBound.of_apply zero_le_one
    · exact hr t ht
    · simp
    intros
    simp

lemma congr {g : ℝ → E → G} (hf : Tame K f)
    (h : ∀ t, 0 ≤ t → ∀ x ∈ K, g t =ᶠ[𝓝 x] f t) : Tame K g where
  smooth t ht x hx := (hf.smooth t ht x hx).congr_of_eventuallyEq (h t ht x hx)
  bounded := by
    obtain ⟨C,hc,hC⟩ := hf.bounded
    refine ⟨C,hc,fun t ht x hx => ?_⟩
    have he := h t ht x hx
    exact ⟨by rw [he.eq_of_nhds]; exact (hC t ht x hx).val,
      by rw [he.fderiv_eq]; exact (hC t ht x hx).fst,
      by rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]; exact (hC t ht x hx).snd⟩


lemma gain {θ : Voltage} {a : ℝ} (hc : IsCompact K) {p : E → Arg}
    (hp : ∀ x ∈ K, ContDiffAt ℝ 2 p x) (hs : ∀ x ∈ K, Sub θ a (impact (p x))) :
    Tame K (fun t x => Compact.gain θ (Compact.params θ a t (p x))) := by
  have hi : IsCompact (p '' K) :=
    hc.image_of_continuousOn (fun _ hx => (hp _ hx).continuousAt.continuousWithinAt)
  have hm : ∀ y ∈ p '' K, Sub θ a (impact y) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hs x hx
  have hh := Compact.bounded_weights (G := Compact.gain θ)
    (fun _ h => Compact.smooth_gain h) ((isCompact_singleton (x := a)).prod hi)
    (fun q hq => by rw [show q.1 = a from hq.1]; exact hm _ hq.2)
  obtain ⟨C,hc',hC⟩ := hh
  have ht : Tame (p '' K) (fun t => Compact.gain θ ∘ Compact.params θ a t) := by
    refine ⟨fun t ht q hq => ?_,C,hc',fun t ht q hq => hC t ht (a,q) ⟨rfl,hq⟩⟩
    exact (Compact.smooth_gain (Compact.params_mem (hm q hq) ht)).comp q
      (Compact.smooth_params (hm q hq) ht)
  exact ht.compose (static hc hp) (fun _ _ _ h => mem_image_of_mem _ h)

end Tame

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
