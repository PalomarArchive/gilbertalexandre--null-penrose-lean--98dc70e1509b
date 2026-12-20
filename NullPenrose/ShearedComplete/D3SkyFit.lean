module

public import NullPenrose.ShearedComplete.D3SkySource

/-!
# Sky continuation from the adjugate coframe

The uncapped map on the full subcritical domain is jointly C¹. On
bounded subdomains away from zero scale and critical impact it has
relatively compact range. The uniform estimates apply to every
continuous fixed point at every homotopy parameter.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

variable (S : SkyInput)

lemma admissible_eq :
    admissible uncharged = {z : State | 0 < z.1 ∧
      ∀ x, ‖z.2 x‖ < 3 * Real.sqrt 3 / 2 * z.1} :=
  Set.ext admissible_zero

lemma continuous_length {z : State} (hz : z ∈ admissible uncharged) :
    Continuous (fun x => Schwarzschild.Lker z.1 ‖z.2 x‖) := by
  have he : (fun x => Schwarzschild.Lker z.1 ‖z.2 x‖) = (scaleLength z : Sph → ℝ) := by
    funext x
    rw [scaleLength,(length uncharged).field.eq _ hz,
      show impact (Window.arg z x) = ‖z.2 x‖^2 from Theorem12Fit.dot_ofLp _,
      terminal_length_zero (sub_at hz x) (norm_nonneg _)]
  rw [he]
  exact (scaleLength z).continuous

lemma initial_iff (z : State) (hz : z ∈ admissible uncharged) :
    hom S 0 z = z ↔ z = center S :=
  ⟨center_unique S hz, by rintro rfl; exact center_fixed S⟩

lemma compact {l A r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) (h : r < 27/4) :
    ∃ K, IsCompact K ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ z : State, z.1 ∈ Icc l A →
      (∀ x, ‖z.2 x‖^2 ≤ r*z.1^2) → hom S t z ∈ K := by
  obtain ⟨K,hK,he⟩ := compact_subcritical (A := A) S hl hr
    (show r < 1 / peak uncharged by rw [peak_uncharged]; linarith)
  exact ⟨K,hK,fun t ht z ha hb => (he t ht z ha hb).2⟩

lemma bounds :
    ∃ A r Z : ℝ, 0 < r ∧ r < 27/4 ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ admissible uncharged, hom S t z = z →
        z.1 ∈ Ico (mean S.u) A ∧ ‖z.2‖^2 ≤ r*z.1^2 ∧
          ‖shiftPair z (response S.u S.atlas.perturbation t z)‖ ≤ Z*t := by
  obtain ⟨K⟩ := exists_centered S
  obtain ⟨A,r,_,hr,hb,h⟩ := K.uniform_range
  obtain ⟨C,_,hc⟩ := uniform_shift
  rw [peak_uncharged] at hb
  refine ⟨A,r,C*K.M / mean S.u,hr,by linarith,fun t ht z hz hf => ?_⟩
  obtain ⟨ha,hd⟩ := h t ht z hz hf
  refine ⟨ha,hd,?_⟩
  rw [S.mean_shift t hz,Prod.norm_def]
  calc
    _ ≤ ‖shift S t z‖ := max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
    _ ≤ _ := (hc S K t ht.1 z hz hf).trans (le_of_eq (by ring))

/-- The full, untruncated continuation result in real coordinates. All
integral kernels, including those in the divergence and curl equations,
are computed from the unscaled one-sided perturbations. -/
theorem continuation :
    let U := ∫ x, S.u (pt x) ∂skyMeasure
    let Ω := {z : State | 0 < z.1 ∧ ∀ x, ‖z.2 x‖ < 3 * Real.sqrt 3 / 2 * z.1}
    ∃ F : ℝ → State → State, ContDiffOn ℝ 1 F.uncurry (univ ×ˢ Ω) ∧
      HasFDerivAt (F 0) (0 : State →L[ℝ] State) (U,0) ∧
      (∀ z ∈ Ω, F 0 z = z ↔ z = (U,0)) ∧
      (∀ l A r : ℝ, 0 < l → 0 ≤ r → r < 27/4 → ∃ K, IsCompact K ∧
        ∀ t ∈ Icc (0:ℝ) 1, ∀ z : State, z.1 ∈ Icc l A →
          (∀ x, ‖z.2 x‖^2 ≤ r*z.1^2) → F t z ∈ K) ∧
      ∃ A r Z : ℝ, 0 < r ∧ r < 27/4 ∧
        ∀ t ∈ Icc (0:ℝ) 1, (∃ z ∈ Ω, F t z = z) ∧ ∀ z ∈ Ω,
          let c := fun x => Schwarzschild.intercept z.1 ‖z.2 x‖
          let L := fun x => Schwarzschild.Lker z.1 ‖z.2 x‖
          let C := ∫ x, c x ∂skyMeasure
          let q := response S.u S.atlas.perturbation t z
          let g := centered z q
          let G := fun i : (ℝ × ℝ → ℝ) => acquire (i ∘ g)
          (∀ x, IntegrableOn (density S.atlas.perturbation z x) (Ioi 0) ∧ 0 < L x) ∧
          Continuous q ∧ Continuous c ∧ Continuous L ∧
          (F t z).1 = z.1 - C + U ∧
          (∀ x, (F t z).2 x = G Prod.fst x +
            WithLp.toLp 2 (pt x ⨯₃ WithLp.ofLp (G Prod.snd x))) ∧
          (F t z = z → z.1 ∈ Ico U A ∧ ‖z.2‖^2 ≤ r*z.1^2 ∧ ‖shiftPair z q‖ ≤ Z*t) ∧
          (F t z = z ↔ C = U ∧ ∃ b : V3 → V3, ContDiff ℝ 2 b ∧ ∀ x : Sph,
            WithLp.toLp 2 (b (pt x)) = z.2 x ∧ b (pt x) ⬝ᵥ pt x = 0 ∧
              (divA b (pt x),curlA b (pt x)) = g x) := by
  dsimp only
  rw [← admissible_eq,← S.mean_eq]
  obtain ⟨A,r,Z,hr,hb,h⟩ := S.bounds
  refine ⟨hom S,hom_contDiff S,hom_derivative S,S.initial_iff,
    fun _ _ _ => S.compact, A,r,Z,hr,hb,fun t ht => ⟨continued S t ht,fun z hz => ?_⟩⟩
  rw [S.mean_eq]
  obtain ⟨he,hf⟩ := S.hom_apply t hz
  have hh := h t ht z hz
  rw [S.mean_eq] at hh
  exact ⟨fun x => ⟨(S.integrated hz x).1,upper_length hz x⟩,
    S.continuous_response t hz,continuous_intercept hz,continuous_length hz,
    he,hf,hh,S.fixed_characterization t hz⟩

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
