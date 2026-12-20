module

public import NullPenrose.Characteristic.QuasilinearCrossJoin

/-!
# A smooth correction retaining the entire incoming transverse jet
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing

open Real Set Filter Topology Metric
open scoped ContDiff


theorem jets_of_negative {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (m : E →L[ℝ] ℝ) (v : E) (hv : m v = 1) {x : E} (hx : m x ≤ 0)
    (he : ∀ᶠ y in 𝓝 x, m y < 0 → f y = g y) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  let p (t : ℝ) := x - t • v
  have ht : Tendsto p (𝓝[>] 0) (𝓝 x) := by
    have hp : Continuous p := by unfold p; fun_prop
    simpa only [ContinuousWithinAt,p,zero_smul,sub_zero] using hp.continuousWithinAt (x := 0) (s := Ioi 0)
  refine tendsto_nhds_unique_of_eventuallyEq
    (((hf.continuous_iteratedFDeriv (by simp : (n : WithTop ℕ∞) ≤ ∞)).tendsto x).comp ht)
    (((hg.continuous_iteratedFDeriv (by simp : (n : WithTop ℕ∞) ≤ ∞)).tendsto x).comp ht) ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually he.eventually_nhds] with t hp he'
  have hh : m (p t) < 0 := by
    simp only [p,map_sub,map_smul,hv,smul_eq_mul,mul_one]
    exact sub_neg.mpr (lt_of_le_of_lt hx hp)
  have hz : f =ᶠ[𝓝 (p t)] g := by
    filter_upwards [he',m.continuous.continuousAt.eventually (gt_mem_nhds hh)] with y hy hy'
    exact hy hy'
  exact (hz.iteratedFDeriv ℝ n).eq_of_nhds

open Transverse

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Tube E → F} {p : Tube E}

def readV : Tube E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))

def resetV : Tube E →L[ℝ] Tube E :=
  (ContinuousLinearMap.id ℝ (Tube E)) - readV.smulRight (eV E)

theorem resetV_apply (q : Tube E) : resetV q = (q.1,0,q.2.2) := by
  ext <;> simp [resetV,readV,eV]

def affineV (f : Tube E → F) : Tube E → F :=
  f ∘ resetV + (⇑(readV (E := E))) • (fun q => fderiv ℝ f (resetV q) (eV E))

theorem affineV_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (affineV f) :=
  (hf.comp resetV.contDiff).add (readV.contDiff.smul
    (((hf.fderiv_right (by simp)).comp resetV.contDiff).clm_apply contDiff_const))

theorem affineV_first (hf : ContDiff ℝ ∞ f) (hp : p.2.1 = 0) :
    affineV f p = f p ∧ fderiv ℝ (affineV f) p = fderiv ℝ f p := by
  have hv : readV p = 0 := hp
  have hr : resetV p = p := by simp [resetV,hv]
  constructor
  · simp [affineV,hv,hr]
  have hd := hf.differentiable (by simp)
  have ht : DifferentiableAt ℝ (fun q => fderiv ℝ f (resetV q) (eV E)) p :=
    (show ContDiff ℝ ∞ (fun q => fderiv ℝ f (resetV q) (eV E)) from
      ((hf.fderiv_right (by simp)).comp resetV.contDiff).clm_apply contDiff_const).differentiable
        (by simp) p
  rw [affineV,fderiv_add ((hd _).comp _ resetV.differentiableAt)
      (readV.differentiableAt.smul ht),
    fderiv_comp p (hd _) resetV.differentiableAt,
    fderiv_smul readV.differentiableAt ht,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.fderiv,hr,hv,zero_smul,zero_add]
  exact ContinuousLinearMap.ext fun y => by simp [resetV]

/-- Install the prescribed short-leg jet while retaining the known solution
where those traces already agree. -/
def correct (f g : Tube E → F) := f + affineV (g - f)

theorem correct_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (correct f g) :=
  hf.add (affineV_smooth (hg.sub hf))

theorem correct_short (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hp : p.2.1 = 0) :
    correct f g p = g p ∧ fderiv ℝ (correct f g) p = fderiv ℝ g p := by
  have hd := affineV_first (f := g-f) (hg.sub hf) hp
  have hf' := hf.differentiable (by simp) p
  have hg' := hg.differentiable (by simp) p
  constructor
  · rw [correct,Pi.add_apply,hd.1,Pi.sub_apply]
    abel
  rw [correct,fderiv_add hf' ((affineV_smooth (f := g-f) (hg.sub hf)).differentiable (by simp) p),
    hd.2,fderiv_sub hg' hf']
  abel

theorem correct_known (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : f (resetV p) = g (resetV p))
    (hd : fderiv ℝ f (resetV p) (eV E) = fderiv ℝ g (resetV p) (eV E)) :
    correct f g p = f p := by
  change f p + ((g (resetV p) - f (resetV p)) +
    p.2.1 • fderiv ℝ (g-f) (resetV p) (eV E)) = f p
  rw [fderiv_sub (hg.differentiable (by simp) _) (hf.differentiable (by simp) _),
    sub_apply,hd,he,sub_self,sub_self,smul_zero,add_zero,add_zero]

theorem correct_jets (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hp : p.1 ≤ 0)
    (he : ∀ᶠ q in 𝓝 p, q.1 < 0 → f (resetV q) = g (resetV q) ∧
      fderiv ℝ f (resetV q) (eV E) = fderiv ℝ g (resetV q) (eV E)) (n : ℕ) :
    iteratedFDeriv ℝ n (correct f g) p = iteratedFDeriv ℝ n f p :=
  jets_of_negative (correct_smooth hf hg) hf (ContinuousLinearMap.fst ℝ ℝ (ℝ × E))
    (eU E) rfl hp (he.mono fun _ h hq => correct_known hf hg (h hq).1 (h hq).2) n

end NullPenrose.Characteristic.Goursat.Crossing
