module

public import NullPenrose.ShearedComplete.D3Finite
public import NullPenrose.Characteristic.ShearTrace

/-!
# A generator with a finite set of breaks and a general asymptotic intercept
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


open NullPenrose.GeneralCoframeReduction (plus_ofPM minus_ofPM hasDerivAt_conj hasDerivAt_re)

/-- The complex coframe and its first jet. `T` is a first break, with a
dummy break allowed on a smooth generator. The continuity of the complex
Wronskian is the area-derivative matching condition in the parallel gauge.
No condition is placed on the trace-free part of the intercept. -/
structure D3Ray where
  T : ℝ
  hT : 0 < T
  cuts : Set ℝ
  finite : cuts.Finite
  start : T ∈ cuts
  first : ∀ s ∈ cuts, T ≤ s
  α : ℝ → ℂ
  β : ℝ → ℂ
  α₁ : ℝ → ℂ
  β₁ : ℝ → ℂ
  j : ℝ → ℝ
  u : ℝ
  offset : ℂ
  continuousOn_α : ContinuousOn α (Ici 0)
  continuousOn_β : ContinuousOn β (Ici 0)
  hα₁c : ContinuousOn α₁ (Icc 0 T)
  hα : ∀ s, 0 < s → s ∉ cuts → HasDerivAt α (α₁ s) s
  hβ : ∀ s, 0 < s → s ∉ cuts → HasDerivAt β (β₁ s) s
  hdet : ∀ s, 0 ≤ s → Complex.normSq (β s) < Complex.normSq (α s)
  hj0 : ∀ s, 0 ≤ s → 0 ≤ j s
  flux : ContinuousOn (fun s => (starRingEnd ℂ) (α s) * α₁ s -
    (starRingEnd ℂ) (β s) * β₁ s) (Ici 0)
  second_off : ∀ {s}, 0 < s → s ∉ cuts →
    ∃ A₂ B₂ : ℂ, HasDerivAt α₁ A₂ s ∧ HasDerivAt β₁ B₂ s ∧
      (starRingEnd ℂ) (α s) * A₂ - (starRingEnd ℂ) (β s) * B₂ =
        ((-(j s * (Complex.normSq (α s) - Complex.normSq (β s))) : ℝ) : ℂ) ∧
      ((starRingEnd ℂ) (α s) * α₁ s - (starRingEnd ℂ) (β s) * β₁ s).im = 0
  α_lim : Tendsto (fun s => α s - (s : ℂ)) atTop (𝓝 (u:ℂ))
  β_lim : Tendsto β atTop (𝓝 offset)
  α₁_lim : Tendsto (fun s : ℝ => (s:ℂ) * (α₁ s - 1)) atTop (𝓝 0)
  β₁_lim : Tendsto (fun s : ℝ => (s:ℂ) * β₁ s) atTop (𝓝 0)

namespace D3Ray

variable (X : D3Ray) {s : ℝ}

def ρ (s : ℝ) := Complex.normSq (X.α s) - Complex.normSq (X.β s)
def r (s : ℝ) := Real.sqrt (X.ρ s)
def W (s : ℝ) := (starRingEnd ℂ) (X.α s) * X.α₁ s - (starRingEnd ℂ) (X.β s) * X.β₁ s
def P (s : ℝ) := (X.W s).re
def M (s : ℝ) := ofPM (X.α s) (X.β s)
def Dm (s : ℝ) := ofPM (X.α₁ s) (X.β₁ s)
def A (s : ℝ) := (X.M s).det⁻¹ • (X.Dm s * adj (X.M s))
def intercept := ofPM (X.u : ℂ) X.offset

lemma continuousOn_ρ : ContinuousOn X.ρ (Ici 0) :=
  (Complex.continuous_normSq.comp_continuousOn X.continuousOn_α).sub
    (Complex.continuous_normSq.comp_continuousOn X.continuousOn_β)

lemma continuousOn_r : ContinuousOn X.r (Ici 0) := X.continuousOn_ρ.sqrt

lemma continuousOn_P : ContinuousOn X.P (Ici 0) :=
  Complex.continuous_re.comp_continuousOn X.flux

lemma ρ_pos (hs : 0 ≤ s) : 0 < X.ρ s := sub_pos.mpr (X.hdet s hs)
lemma r_pos (hs : 0 ≤ s) : 0 < X.r s := Real.sqrt_pos.mpr (X.ρ_pos hs)
lemma r_sq (hs : 0 ≤ s) : X.r s ^ 2 = X.ρ s := Real.sq_sqrt (X.ρ_pos hs).le

lemma α_ne (hs : 0 ≤ s) : X.α s ≠ 0 :=
  fun hz => (Complex.normSq_nonneg (X.β s)).not_gt (by
    simpa [hz] using X.hdet s hs)


lemma hasDerivAt_ρ (hs : 0 < s) (hn : s ∉ X.cuts) : HasDerivAt X.ρ (2 * X.P s) s := by
  refine ((Picone.hasDerivAt_normSq (X.hα s hs hn)).sub
    (Picone.hasDerivAt_normSq (X.hβ s hs hn))).congr_deriv ?_
  rw [P,W,Complex.sub_re,mul_sub]

lemma hasDerivAt_P (hs : 0 < s) (hn : s ∉ X.cuts) :
    HasDerivAt X.P (Complex.normSq (X.α₁ s) - Complex.normSq (X.β₁ s) - X.j s * X.ρ s) s := by
  obtain ⟨a,b,ha,hb,ht,-⟩ := X.second_off hs hn
  exact ShearRay.hasDerivAt_Pgen (X.hα s hs hn) ha (X.hβ s hs hn) hb
    (congrArg Complex.re ht)

lemma M_det (s : ℝ) : (X.M s).det = X.ρ s := by
  rw [M,Matrix2x2.det_eq,plus_ofPM,minus_ofPM]
  rfl

lemma trace (s : ℝ) : (X.A s).trace = 2 * X.P s / X.ρ s := by
  rw [A,Matrix.trace_smul,smul_eq_mul,X.M_det,Matrix.trace_fin_two,Dm,M,product_trace,
    div_eq_inv_mul]
  rfl

lemma velocity (hs : 0 ≤ s) : X.A s * X.M s = X.Dm s := by
  have he : X.A s = X.Dm s * inverse (X.M s) := by rw [inverse,Matrix.mul_smul]; rfl
  rw [he,Matrix.mul_assoc,inverse_left _ ((X.M_det s).trans_ne (X.ρ_pos hs).ne'),Matrix.mul_one]

lemma at_break_ne (hn : s ∉ X.cuts) : s ≠ X.T := fun h => hn (h.symm ▸ X.start)

lemma before (hs : s < X.T) : s ∉ X.cuts := fun h => hs.not_ge (X.first s h)

lemma past : ∀ᶠ s in atTop, s ∉ X.cuts := by
  obtain ⟨b,hb⟩ := X.finite.bddAbove
  filter_upwards [eventually_gt_atTop b] with t ht using fun hm => ht.not_ge (hb hm)


/-- The previously normalized affine completion has one break and zero
trace-free asymptotic intercept. -/
def appended (Y : ShearRay) : D3Ray where
  T := Y.T
  hT := Y.hT
  cuts := {Y.T}
  finite := finite_singleton _
  start := rfl
  first _ h := (mem_singleton_iff.mp h).symm.le
  α := Y.α
  β := Y.β
  α₁ := Y.α₁
  β₁ := Y.β₁
  j := Y.j
  u := Y.u
  offset := 0
  continuousOn_α := Y.continuousOn_α
  continuousOn_β := Y.continuousOn_β
  hα₁c := Y.hα₁c.mono Icc_subset_Ici_self
  hα s hs _ := Y.hα s hs.le
  hβ _ hs hn := Y.hasDerivAt_β' hs.le hn
  hdet := Y.hdet
  hj0 s _ := Y.hj0 s
  flux := by
    rw [← Icc_union_Ici_eq_Ici Y.hT.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · exact ((Complex.continuous_conj.comp_continuousOn
        (Y.continuousOn_α.mono Icc_subset_Ici_self)).mul
          (Y.hα₁c.mono Icc_subset_Ici_self)).sub
            ((Complex.continuous_conj.comp_continuousOn Y.hβc).mul Y.hβ₁c)
    · refine (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.add (continuousOn_const (c := Y.u)))).congr ?_
      intro t ht
      simp [Y.hαtail _ ht,Y.hβtail _ ht,Y.α₁_tail ht]
  second_off hs hn := Y.second_off hs hn
  α_lim := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop Y.T] with t ht
    simp [Y.hαtail _ ht]
  β_lim := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop Y.T] with t ht using (Y.hβtail _ ht).symm
  α₁_lim := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop Y.T] with t ht
    simp [Y.α₁_tail ht]
  β₁_lim := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop Y.T] with t ht
    simp [Y.hβ₁tail _ ht]

end D3Ray

end RN


end

end NullPenrose.ShearedFit
