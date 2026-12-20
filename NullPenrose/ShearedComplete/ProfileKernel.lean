module

public import NullPenrose.ShearedComplete.MovingDerivative
public import NullPenrose.ShearedComplete.AngularConfinement

/-!
# Normalized graph moments without a frame singularity

A conformal coframe moment splits into an isotropic term and a rank-one term.
With the singular frame removed, the second term is quadratic in the trial
impact. Both terms vanish at the moving break. The derivative in directions
orthogonal to the impact can therefore be taken at fixed squared impact and
fixed integration endpoint.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional



/-- Scaling in the trial impact only. -/
def dilate (d : ℝ) (p : Arg) : Arg := (p.1, d • p.2)

def impact (p : Arg) : ℝ := p.2 ⬝ᵥ p.2

lemma smooth_impact : ContDiff ℝ 2 impact :=
  (contDiff_dot_self (k := 2)).comp contDiff_snd

lemma impact_angular {p q : Arg} (ho : p.2 ⬝ᵥ q.2 = 0) :
    fderiv ℝ impact p q = 0 := by
  have h := (smooth_impact.differentiable (by norm_num) p).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0:ℝ) (line_deriv p q) (by simp)
  exact h.unique (orth_deriv ho)

lemma freeze_impact {p q : Arg} {F : ℝ × Arg → ℝ}
    (ho : p.2 ⬝ᵥ q.2 = 0) (hf : DifferentiableAt ℝ F (impact p,p)) :
    fderiv ℝ (fun r => F (impact r,r)) p q =
      fderiv ℝ (fun r => F (impact p,r)) p q := by
  have hi := ((smooth_impact.differentiable (by norm_num) p).hasFDerivAt.prodMk
    (hasFDerivAt_id (𝕜 := ℝ) p))
  have h₁ := (hf.hasFDerivAt.comp (f := fun r => (impact r,id r)) p hi).fderiv
  have h₂ := (hf.hasFDerivAt.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) (impact p) p)).fderiv
  change fderiv ℝ (F ∘ fun r => (impact r,id r)) p q = fderiv ℝ (F ∘ fun r => (impact p,r)) p q
  rw [h₁, h₂]
  change fderiv ℝ F (impact p,p) (fderiv ℝ impact p q,q) = _
  rw [impact_angular ho]
  rfl

lemma ly_pos (a y : ℝ) (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) :
    0 < LY a y := by
  have hs : Subcrit a (Real.sqrt y) := ⟨ha, Real.sqrt_nonneg _, RoundRay.sqrt_lt_dc ha hy⟩
  rw [LY_eq hy0]
  exact hs.Lker_pos

/-- The finite-radius coefficient data for one real component of the conformal moment.
The factors `T−s` are included in the two amplitudes. -/
structure Profile where
  T : V3 → ℝ
  hT : ContDiff ℝ 2 T
  pos : ∀ x, 0 < T x
  A : Arg → ℝ → ℝ
  B : Arg → ℝ → ℝ
  hA : ContDiff ℝ 2 A.uncurry
  hB : ContDiff ℝ 2 B.uncurry
  A_deg : ∀ d p s, A (dilate d p) s = A p s
  B_deg : ∀ d p s, B (dilate d p) s = d ^ 2 * B p s
  A_endpoint : ∀ p, A p (T p.1) = 0
  B_endpoint : ∀ p, B p (T p.1) = 0

namespace Profile

variable (P : Profile)

def density (a y : ℝ) (p : Arg) (s : ℝ) :=
  kY a y s * P.A p s + hY a y s * P.B p s

def numerator (a y : ℝ) (p : Arg) := ∫ s in (0:ℝ)..P.T p.1, P.density a y p s

def correction (a : ℝ) (p : Arg) :=
  P.numerator a (impact p) p / (2 * LY a (impact p))

variable {a y : ℝ} {p q : Arg}

lemma smooth_density (ha : 0 < a) (hy : y ∈ YD a) {s : ℝ} (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun z : (ℝ × ℝ × Arg) × ℝ => P.density z.1.1 z.1.2.1 z.1.2.2 z.2)
      ((a,y,p),s) := by
  have hr : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ × Arg) × ℝ => (z.1.1,z.1.2.1,z.2))
      ((a,y,p),s) := by fun_prop
  have hp : ContDiffAt ℝ 2 (fun z : (ℝ × ℝ × Arg) × ℝ => (z.1.2.2,z.2))
      ((a,y,p),s) := by fun_prop
  have hk := (smooth_kY ha hy hs).comp ((a,y,p),s) hr
  have h := (smooth_hY ha hy hs).comp ((a,y,p),s) hr
  exact (hk.mul (P.hA.contDiffAt.comp ((a,y,p),s) hp)).add (h.mul (P.hB.contDiffAt.comp ((a,y,p),s) hp))

lemma smooth_numerator (ha : 0 < a) (hy : y ∈ YD a) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ × Arg => P.numerator z.1 z.2.1 z.2.2) (a,y,p) := by
  apply smooth_primitive (E := ℝ × ℝ × Arg) (f := fun z s => P.density z.1 z.2.1 z.2.2 s) contDiffAt_const
    (P.hT.contDiffAt.comp (a,y,p) contDiffAt_snd.snd.fst)
  simp only [Function.comp_apply, uIcc_of_le (P.pos p.1).le]
  exact fun _ hs => P.smooth_density ha hy hs.1

lemma smooth_frozen (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) :
    ContDiffAt ℝ 2 (fun z : ℝ × Arg => P.numerator a z.1 z.2 / (2 * LY a z.1)) (y,p) := by
  have hy' := SkyTransport.YD_of_sub ha hy0 hy
  have h := (P.smooth_numerator (p := p) ha hy').comp (y,p) (contDiffAt_const.prodMk contDiffAt_id)
  have hL : ContDiffAt ℝ 2 (LY a) y := (contDiffOn_LY_two ha).contDiffAt ((isOpen_YD _).mem_nhds hy')
  have hL' := hL.comp (f := Prod.fst) (y,p) contDiffAt_fst
  exact h.div (contDiffAt_const.mul hL')
    (mul_ne_zero two_ne_zero (ly_pos _ _ ha hy0 hy).ne')

lemma smooth_correction (ha : 0 < a) :
    ContDiffOn ℝ 2 (P.correction a) (domain a) := by
  intro p hp
  exact ((P.smooth_frozen (p := p) ha (dot_self_nonneg' _) hp).comp (f := fun r => (impact r,id r)) p
    (smooth_impact.contDiffAt.prodMk contDiffAt_id)).contDiffWithinAt

lemma continuous_correction : ContinuousOn P.correction.uncurry parameters := by
  rintro ⟨a,p⟩ ⟨ha, hp⟩
  have h0 : 0 ≤ impact p := dot_self_nonneg' _
  have hy : impact p < dc a ^ 2 := hp
  have hn := P.smooth_numerator (p := p) ha (SkyTransport.YD_of_sub ha h0 hy)
  have hf : ContinuousAt (fun z : ℝ × Arg => (z.1,impact z.2,z.2)) (a,p) :=
    continuousAt_fst.prodMk ((smooth_impact.continuous.continuousAt.comp
      continuousAt_snd).prodMk continuousAt_snd)
  have hsub : (a,Real.sqrt (impact p)) ∈ Sub2 := by
    exact ⟨ha, by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using RoundRay.sqrt_lt_dc ha hy⟩
  have hL := continuousOn_Lker.continuousAt (isOpen_Sub2.mem_nhds hsub)
  have hg : ContinuousAt (fun z : ℝ × Arg => (z.1, Real.sqrt (impact z.2))) (a,p) :=
    continuousAt_fst.prodMk ((smooth_impact.continuous.continuousAt.comp continuousAt_snd).sqrt)
  have hl : ContinuousAt (fun z : ℝ × Arg => LY z.1 (impact z.2)) (a,p) := by
    refine (hL.comp_of_eq hg rfl).congr (Eventually.of_forall fun z => ?_)
    exact (LY_eq (dot_self_nonneg' _)).symm
  exact ((hn.continuousAt.comp_of_eq hf rfl).div (continuousAt_const.mul hl)
    (mul_ne_zero two_ne_zero (ly_pos _ _ ha h0 hy).ne')).continuousWithinAt


lemma density_slice (ha : 0 < a) (hy : y ∈ YD a) :
    ∀ s ∈ uIcc 0 (P.T p.1), ContDiffAt ℝ 2 (P.density a y).uncurry (p,s) := by
  rw [uIcc_of_le (P.pos _).le]
  intro s hs
  have hm : ContDiffAt ℝ 2 (fun z : Arg × ℝ => ((a,y,z.1),z.2)) (p,s) := by fun_prop
  exact (P.smooth_density (p := p) ha hy hs.1).comp (p,s) hm

lemma density_endpoint (a y : ℝ) (p : Arg) :
    P.density a y p (P.T p.1) = 0 := by simp [density, P.A_endpoint, P.B_endpoint]

lemma smooth_numerator_fixed (ha : 0 < a) (hy : y ∈ YD a) :
    ContDiffAt ℝ 2 (P.numerator a y) p := by
  have h := P.smooth_numerator (p := p) ha hy
  exact h.comp (f := fun z => (a,y,z)) p
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

lemma correction_angular (ha : 0 < a) (hp : p ∈ domain a) (ho : p.2 ⬝ᵥ q.2 = 0) :
    fderiv ℝ (P.correction a) p q =
      (∫ s in (0:ℝ)..P.T p.1, fderiv ℝ (fun z => P.density a (impact p) z s) p q) /
        (2 * LY a (impact p)) := by
  have hy : impact p ∈ YD a := SkyTransport.YD_of_sub ha (dot_self_nonneg' _) hp
  have hfr := freeze_impact ho
    ((P.smooth_frozen ha (dot_self_nonneg' _) hp).differentiableAt (by norm_num))
  have h1 := ((P.smooth_numerator_fixed (p := p) ha hy).differentiableAt
    (by norm_num)).hasFDerivAt.mul_const (2 * LY a (impact p))⁻¹
  have h2 := derivative_segment ((P.hT.comp contDiff_fst).differentiable (by norm_num) p)
    (P.density_slice ha hy) (P.density_endpoint _ _ _) q
  refine hfr.trans ?_
  change fderiv ℝ (fun r => P.numerator a (impact p) r * (2 * LY a (impact p))⁻¹) p q = _
  rw [h1.fderiv]
  change (2 * LY a (impact p))⁻¹ * fderiv ℝ (P.numerator a (impact p)) p q = _
  change fderiv ℝ (P.numerator a (impact p)) p q = _ at h2
  rw [h2, Function.comp_apply]
  ring

end Profile


end

end NullPenrose.ShearedFit
