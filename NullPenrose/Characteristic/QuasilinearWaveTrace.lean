module

public import NullPenrose.Characteristic.QuasilinearWaveDomains
public import NullPenrose.Characteristic.QuasilinearWedge

/-!
# The characteristic energy trace of a wave vanishing on a leg

Tangential derivatives of the trace vanish up to both endpoints.
The remaining normal derivative drops out of the null flux.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Propagation

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : Point → F} {B : Point → Space} {C : Point → Coeff}
  {p : Point} {k L a b c : ℝ}

theorem along_segment (hw : DifferentiableAt ℝ w p)
    (hab : a < b) (hc : c ∈ Icc a b) (v : Point)
    (hz : ∀ s ∈ Icc a b, w (p + (s-c) • v) = 0) :
    fderiv ℝ w p v = 0 := by
  let γ := fun s : ℝ => p + (s-c) • v
  have he : γ c = p := by simp [γ]
  have hd : HasDerivAt γ v c := by
    simpa only [one_smul] using (((hasDerivAt_id' c).sub_const c).smul_const v).const_add p
  have h' : DifferentiableAt ℝ w (γ c) := he.symm ▸ hw
  have hx := h'.hasFDerivAt.comp_hasDerivAt c hd
  rw [he] at hx
  have h₀ : HasDerivWithinAt (w ∘ γ) 0 (Icc a b) c :=
    (hasDerivAt_const c (0 : F)).hasDerivWithinAt.congr (fun _ hs => hz _ hs) (hz _ hc)
  have hu := uniqueDiffOn_Icc hab c hc
  exact (hx.hasDerivWithinAt.derivWithin hu).symm.trans (h₀.derivWithin hu)

def ZeroLeg (w : Point → F) (b k : ℝ) : Prop :=
  ∀ p : Point, p.1 ∈ Icc 0 b → p.1 + k * p.2 0 = 0 → w p = 0

theorem ZeroLeg.angular (h : ZeroLeg w b k) (hw : DifferentiableAt ℝ w p)
    (ht : p.1 ∈ Icc 0 b) (hp : p.1 + k * p.2 0 = 0) (i : Axis) (hi : i ≠ 0) :
    (firstJet w p).2.2 i = 0 := by
  change fderiv ℝ w p (step i) = 0
  refine along_segment hw zero_lt_one (left_mem_Icc.mpr zero_le_one) _ ?_
  intro s _
  apply h
  · simpa [step] using ht
  simp [step,Ne.symm hi,hp]

theorem ZeroLeg.mixed (h : ZeroLeg w b k) (hw : DifferentiableAt ℝ w p)
    (hb : 0 < b) (hk : k ≠ 0)
    (ht : p.1 ∈ Icc 0 b) (hp : p.1 + k * p.2 0 = 0) :
    (firstJet w p).2.2 0 = k • (firstJet w p).2.1 := by
  have he := along_segment hw hb ht (Wave.time - k⁻¹ • step 0) (by
    intro s hs
    apply h
    · simpa [Wave.time,step] using hs
    simp only [Wave.time,step,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same,
      Pi.zero_apply,smul_eq_mul]
    field_simp
    linarith only [congrArg (fun t => k*t) hp])
  rw [map_sub,map_smul] at he
  have hm := congrArg (fun x : F => k • x) (sub_eq_zero.mp he)
  rw [smul_inv_smul₀ hk] at hm
  exact hm.symm

variable [FiniteDimensional ℝ F]

def NullCovector (B : Space) (C : Coeff) (k : ℝ) : Prop :=
  C 0 0 * k^2 = 1 - k * B 0

theorem characteristic_flux {B : Space} {C : Coeff} (hc : NullCovector B C k)
    (x : Bundle F) (hx : x.1 = 0) (hy : x.2.2 0 = k • x.2.1)
    (hz : ∀ i, i ≠ 0 → x.2.2 i = 0) :
    energy C x x - k * energy C (symbol F B C 0 x) x = 0 := by
  rw [energy_apply,energy_symbol]
  have h₁ : (∑ i, ∑ j, C i j * pairing F (x.2.2 i) (x.2.2 j)) =
      C 0 0 * (k * (k * pairing F x.2.1 x.2.1)) := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
      · simp [hy]
      intro i _ hi
      simp [hz _ hi]
    intro i _ hi
    simp [hz _ hi]
  rw [h₁,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [hx,hy]
    unfold NullCovector at hc
    linear_combination -pairing F x.2.1 x.2.1 * hc
  intro i _ hi
  simp [hz _ hi]

theorem wave_null_trace (hL : 0 < L) (hb : 0 < b)
    (hw : ∀ q : Point, q.1 ∈ Icc 0 b → DifferentiableAt ℝ w q)
    (hz : ∀ k, k = -L ∨ k = L → ZeroLeg w b k)
    (hn : ∀ k, k = -L ∨ k = L → ∀ q : Point, q.1 ∈ Icc 0 b →
      q.1 + k * q.2 0 = 0 → NullCovector (B q) (C q) k) :
    NullTrace (quadratic (energyAt F C) (firstJet w))
      (spatialFlux (energyAt F C) (matrixAt F B C) (firstJet w)) L b := by
  intro q hq k hk haxis
  have h₀ : k ≠ 0 := by rcases hk with rfl | rfl <;> linarith
  have h := hz k hk
  have hs := hw q hq.1
  simp only [quadratic,spatialFlux,flux,energyAt,matrixAt,ContinuousLinearMap.comp_apply]
  exact characteristic_flux (hn k hk q hq.1 haxis) (firstJet w q)
    (h q hq.1 haxis) (h.mixed hs hb h₀ hq.1 haxis) (h.angular hs hq.1 haxis)

end Wave

end NullPenrose.Characteristic.Quasilinear
