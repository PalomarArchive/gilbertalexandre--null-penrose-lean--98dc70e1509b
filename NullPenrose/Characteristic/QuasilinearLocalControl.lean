module

public import NullPenrose.Characteristic.QuasilinearCausalProfile

/-!
# Uniform angular estimates from data on a compact slab

The characteristic defect and the angular drift vanish on the long
axis. Their first derivatives control them at interior points.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Propagation Goursat Goursat.Chart

namespace Rect

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : Point → F} {B : Point → Space} {C : Point → Coeff}
  {p : Point} {ε V r b t : ℝ} {x : Plane}

variable {K ρ : ℝ}

def defect (B : Point → Space) (C : Point → Coeff) (p : Point) : Space :=
  Fin.cons (1 + B p 0 - C p 0 0) fun i => B p i.succ - 2 * C p 0 i.succ

@[simp] theorem defect_zero (B : Point → Space) (C : Point → Coeff) (p : Point) :
    defect B C p 0 = 1 + B p 0 - C p 0 0 := Fin.cons_zero _ _

@[simp] theorem defect_succ (B : Point → Space) (C : Point → Coeff) (p : Point) (i : Fin 2) :
    defect B C p i.succ = B p i.succ - 2 * C p 0 i.succ := Fin.cons_succ _ _ _

theorem defect_axis (h : LocalProblem B C w ε V x r) (hp : p ∈ region ε V x r)
    (hu : U p = 0) : defect B C p = 0 := by
  obtain ⟨hz,ha⟩ := null_u h hp hu
  ext i
  cases i using Fin.cases with
  | zero =>
    unfold NullCovector at hz
    rw [defect_zero,Pi.zero_apply]
    linarith
  | succ i => simp [ha i]

theorem regular_defect (h : LocalProblem B C w ε V x r) (hp : p ∈ region ε V x r) :
    ContDiffAt ℝ 1 (defect B C) p := by
  obtain ⟨hB,hC⟩ := regular h hp
  rw [contDiffAt_pi]
  intro i
  cases i using Fin.cases with
  | zero => simp only [defect_zero]; fun_prop
  | succ i => simp only [defect_succ]; fun_prop

structure Control (B : Point → Space) (C : Point → Coeff)
    (ε V : ℝ) (x : Plane) (r K : ℝ) : Prop where
  one : 1 ≤ K
  Bbound : ∀ q ∈ region ε V x r, ‖B q‖ ≤ K
  Cbound : ∀ q ∈ region ε V x r, ‖C q‖ ≤ K
  gradient : ∀ q ∈ region ε V x r, ‖Rect.gradient x r q‖ ≤ K
  size : ∀ y ∈ closedBall x r, |profile x r y| ≤ K
  compare : ∀ q ∈ region ε V x r, ∀ p ∈ region ε V x r,
    dist (defect B C q) (defect B C p) ≤ K * dist q p

theorem control (h : LocalProblem B C w ε V x r) :
    ∃ K, Control B C ε V x r K := by
  have hc := compact ε V x r
  have hl : LocallyLipschitzOn (region ε V x r) (defect B C) := by
    intro q hq
    obtain ⟨K,D,hD,hK⟩ := (regular_defect h hq).exists_lipschitzOnWith
    exact ⟨K,D,mem_nhdsWithin_of_mem_nhds hD,hK⟩
  obtain ⟨D,hD⟩ := hl.exists_lipschitzOnWith_of_compact hc
  have hB : ContinuousOn B (region ε V x r) :=
    fun q hq => (regular h hq).1.continuousAt.continuousWithinAt
  have hC : ContinuousOn C (region ε V x r) :=
    fun q hq => (regular h hq).2.continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn
    (hB.prodMk (hC.prodMk (continuous_gradient x r).continuousOn))
  obtain ⟨P,hP⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (regular_profile x r).continuous.continuousOn
  let K := max (max 1 A) (max P (D : ℝ))
  have hq (q : Point) (hq : q ∈ region ε V x r) :
      max ‖B q‖ (max ‖C q‖ ‖gradient x r q‖) ≤ K :=
    (hA q hq).trans ((le_max_right _ _).trans (le_max_left _ _))
  exact ⟨K, (le_max_left _ _).trans (le_max_left _ _),
    fun q hq' => (le_max_left _ _).trans (hq q hq'),
    fun q hq' => (le_max_left _ _).trans ((le_max_right _ _).trans (hq q hq')),
    fun q hq' => (le_max_right _ _).trans ((le_max_right _ _).trans (hq q hq')),
    fun y hy => (hP y hy).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun q hq' p hp => (hD.dist_le_mul q hq' p hp).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        dist_nonneg)⟩

structure SmallAmplitude (K ε ρ : ℝ) : Prop where
  positive : 0 < ρ
  one : ρ ≤ 1
  slope : 8 * ρ * K^3 ≤ 1
  width : ρ * K^2 < ε

theorem small_amplitude (hK : 0 < K) (hε : 0 < ε) :
    ∃ ρ, SmallAmplitude K ε ρ := by
  let ρ := min 1 (min (1/(8*K^3)) (ε/(2*K^2)))
  have hp : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hp,min_le_left _ _,?_,?_⟩
  · have hs : ρ ≤ 1/(8*K^3) := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < 8*K^3)).mp hs]
  · have hs : ρ ≤ ε/(2*K^2) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hε,(le_div_iff₀ (by positivity : 0 < 2*K^2)).mp hs]

theorem amplitude_pos (hs : SmallAmplitude K ε ρ) (p : Point) : 0 < amplitude ρ (rate K) p :=
  mul_pos hs.positive (discount_pos _ _)

theorem amplitude_le (hK : 0 < K) (hs : SmallAmplitude K ε ρ) (hp : 0 ≤ p.1) :
    amplitude ρ (rate K) p ≤ ρ := shrink_le (rate_pos hK) hs.positive hp

theorem shape_narrow (hc : Control B C ε V x r K) (hs : SmallAmplitude K ε ρ)
    (hp : p ∈ sector V x r) (hw : 0 ≤ shape x r ρ (rate K) p) : U p < ε := by
  have hK := zero_lt_one.trans_le hc.one
  have h := amplitude_le hK hs hp.1.1
  have hχ : profile x r (ang p)^2 ≤ K^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc.size _ hp.2.2.2) 2
  have hm := (mul_le_mul h hχ (sq_nonneg _) hs.positive.le).trans_lt hs.width
  have hu := hp.2.1
  unfold U at hu ⊢
  unfold shape at hw
  linarith only [hw,hm,hu]

theorem local_bounds (h : LocalProblem B C w ε V x r)
    (hc : Control B C ε V x r K) (hs : SmallAmplitude K ε ρ)
    (hp : p ∈ sector V x r) (hw : 0 < shape x r ρ (rate K) p) :
    Bounds K (amplitude ρ (rate K) p) (profile x r (ang p))
      (gradient x r p) (B p) (C p) := by
  have hK := zero_lt_one.trans_le hc.one
  have ha := amplitude_le hK hs hp.1.1
  have hm := sector_region hp (shape_narrow hc hs hp hw.le).le
  obtain ⟨hq,h₀,hd⟩ := projection hp h.width
  have hstep : 2 * U p ≤ amplitude ρ (rate K) p * profile x r (ang p)^2 := by
    unfold U
    unfold shape at hw
    linarith only [hw]
  have he := (hc.compare _ hm _ hq).trans (mul_le_mul_of_nonneg_left
    (hd.trans hstep) hK.le)
  rw [defect_axis h hq h₀,dist_zero_right] at he
  have he' (i : Axis) : |defect B C p i| ≤ K * (amplitude ρ (rate K) p *
      profile x r (ang p)^2) := (norm_le_pi_norm _ i).trans he
  obtain ⟨hsym,hpos⟩ := spatial h hm
  refine ⟨hc.one,(amplitude_pos hs p).le,ha.trans hs.one,?_,hc.size _ hp.2.2.2,
    fun i => (norm_le_pi_norm _ i).trans (hc.gradient _ hm),
    fun i => (norm_le_pi_norm _ _).trans (hc.Bbound _ hm),
    fun i j => (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (hc.Cbound _ hm)),
    hsym,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 8))
      (pow_nonneg hK.le 3)).trans hs.slope
  · simpa [Pi.single_apply] using hpos.nonneg (Pi.single 0 1)
  · simpa only [defect_zero] using (abs_le.mp (he' 0)).1
  · intro i
    simpa only [defect_succ] using he' i.succ

end Rect

end Wave

end NullPenrose.Characteristic.Quasilinear
