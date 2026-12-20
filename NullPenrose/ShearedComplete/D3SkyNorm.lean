module

public import NullPenrose.ShearedComplete.D3SkySmooth
public import NullPenrose.ShearedComplete.ExteriorNormal

/-!
# Ambient extensions with intrinsic angular bounds

The angular derivatives used at a maximum preserve the impact magnitude.
Normalize position and rotate the impact along unit spheres to get the
required differential estimates from bounds on the actual sky. The
construction also applies at zero impact.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

open D2.Extension Unconditional

/-- Projection to the two unit spheres, extended smoothly across zero. -/
def normalizedPair (p : Arg) : Arg := (normal p.1,normal p.2)

def IsUnit (p : Arg) : Prop := p.1 ∈ S2 ∧ p.2 ∈ S2

theorem IsUnit.bound {p : Arg} (h : IsUnit p) : ‖p‖ ≤ 1 := by
  rw [Prod.norm_def]
  exact max_le (norm_le_one_of_dot h.1) (norm_le_one_of_dot h.2)

theorem IsUnit.normalized {p : Arg} (h : IsUnit p) : normalizedPair p = p := by
  rw [normalizedPair,normal_eq h.1,normal_eq h.2]

theorem IsUnit.impact_eq {p : Arg} (h : IsUnit p) (d : ℝ) :
    impact (dilate d p) = d^2 := by
  have hh : p.2 ⬝ᵥ p.2 = 1 := h.2
  simp [impact,dilate,smul_dotProduct,dotProduct_smul,hh,pow_two]

theorem unit_pair {p q : Arg} (hp : p.1 ∈ S2) (ho : p.2 ⬝ᵥ q.2 = 0)
    (hq : ‖q.1‖ ≤ 1) (hv : ‖q.2‖ ≤ Real.sqrt (impact p)) :
    ∃ u v : Arg, IsUnit u ∧ ‖v‖ ≤ 1 ∧ u.2 ⬝ᵥ v.2 = 0 ∧
      dilate (Real.sqrt (impact p)) u = p ∧ dilate (Real.sqrt (impact p)) v = q := by
  let d := Real.sqrt (impact p)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  by_cases hz : d = 0
  · have hx : p.2 = 0 := eq_zero_of_dot_self_le (Real.sqrt_eq_zero'.mp hz)
    have hy : q.2 = 0 := norm_le_zero_iff.mp (hv.trans hz.le)
    change Real.sqrt (impact p) = 0 at hz
    exact ⟨(p.1,p.1), (q.1,0),⟨hp,hp⟩,by simpa [Prod.norm_def] using hq,
      by simp,by simp [dilate,hz,Prod.ext_iff,hx],
      by simp [dilate,hz,Prod.ext_iff,hy]⟩
  obtain ⟨u,v,_,hb,hu,hv⟩ := unit_dilate hp hq hv
  change dilate d u = p at hu
  change dilate d v = q at hv
  have hsq : d^2 = impact p := Real.sq_sqrt (by
    rw [← hu,impact]
    exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  refine ⟨u,v,⟨(congrArg Prod.fst hu) ▸ hp,?_⟩,hb,?_,hu,hv⟩
  · rw [← hu] at hsq
    change d^2 = (d • u.2) ⬝ᵥ d • u.2 at hsq
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hsq
    change u.2 ⬝ᵥ u.2 = 1
    apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    linear_combination -hsq
  rw [← hu,← hv] at ho
  change (d • u.2) ⬝ᵥ d • v.2 = 0 at ho
  simpa [smul_dotProduct,dotProduct_smul,hz] using ho

lemma norm_near {x : V3} (hx : x ∈ S2) :
    ∀ᶠ y in 𝓝 x, 1/2 ≤ D2.Extension.radius y := by
  have he : D2.Extension.radius x = 1 := hx
  exact (radius_smooth.continuous.tendsto x).eventually
    (le_mem_nhds (by rw [he]; norm_num))

lemma tangent {x v : V3} (hx : x ∈ S2) (hv : x ⬝ᵥ v = 0) :
    fderiv ℝ normal x v = v := by
  have he : normal =ᶠ[𝓝 x] nrm := by
    filter_upwards [norm_near hx] with y hy
    rw [normal,Characteristic.Fid_eq hy,one_div]
    rfl
  rw [he.fderiv_eq,Exterior.nrm_on_tangent hx hv]

lemma normalizedLipschitz :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p r : Arg, ‖p‖ ≤ 1 → ‖r‖ ≤ 2 →
      ‖normalizedPair r - normalizedPair p‖ ≤ C * ‖r-p‖ := by
  have hc : ContDiff ℝ 3 normalizedPair :=
    (normal_smooth.comp contDiff_fst).prodMk (normal_smooth.comp contDiff_snd)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Arg) 2).exists_bound_of_continuousOn
    (hc.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max C 1,le_max_right _ _,fun p r hp hr => ?_⟩
  apply (convex_closedBall (0:Arg) 2).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hc.differentiable (by norm_num) x)
    (fun x hx => (hC x hx).trans (le_max_left _ _))
  · rw [Metric.mem_closedBall,dist_zero_right]
    linarith
  rwa [Metric.mem_closedBall,dist_zero_right]

def liftFirst (z : Arg) : Arg := (normal z.1,z.2)

def rayPath (d : ℝ) (p q : Arg) (t : ℝ) : Arg :=
  (p.1+t • q.1,d • normal (p.2+t • q.2))

lemma ray_deriv {d : ℝ} {p q : Arg} (hp : IsUnit p) (ho : p.2 ⬝ᵥ q.2 = 0) :
    HasDerivAt (rayPath d p q) (dilate d q) 0 := by
  have he := (normal_smooth.differentiable (by norm_num) p.2).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_deriv p.2 q.2) (by simp)
  rw [tangent hp.2 ho] at he
  exact (line_deriv p.1 q.1).prodMk (he.const_smul d)

lemma normalized_line {p q : Arg} (hp : IsUnit p) (hq : ‖q‖ ≤ 1) :
    ∀ᶠ t : ℝ in 𝓝 0, IsUnit (normalizedPair (p + t • q)) ∧
      ‖p + t • q‖ ≤ 2 ∧ ‖p + t • q - p‖ ≤ ‖t‖ := by
  have hc : Tendsto (fun t : ℝ => p + t • q) (𝓝 0) (𝓝 p) := by
    simpa using (line_deriv p q).continuousAt.tendsto
  filter_upwards [((continuous_fst.tendsto p).comp hc).eventually (norm_near hp.1),((continuous_snd.tendsto p).comp hc).eventually (norm_near hp.2),
    hc.norm.eventually (ge_mem_nhds (by linarith [hp.bound] : ‖p‖ < 2))] with t h₁ h₂ h₃
  refine ⟨⟨normal_mem h₁,normal_mem h₂⟩,h₃,?_⟩
  rw [add_sub_cancel_left,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) hq

structure ControlledProbe (f : ℝ → Arg → ℝ) (B : ℝ) : Prop where
  value : ∀ a d : ℝ, Sub uncharged a (d^2) → ∀ p, IsUnit p → |f a (dilate d p)| ≤ B
  diff : ∀ a d : ℝ, Sub uncharged a (d^2) → ∀ p r, IsUnit p → IsUnit r →
    |f a (dilate d r) - f a (dilate d p)| ≤ B * ‖r-p‖

theorem resize :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {l m B : ℝ} (K : Kernel uncharged l m), 0 ≤ B →
      ControlledProbe K.Q B → ∃ W : Kernel uncharged l (B*C),
        ∀ a p, p.1 ∈ S2 → W.Q a p = K.Q a p := by
  obtain ⟨C,hC,hc⟩ := normalizedLipschitz
  have hf : ContDiff ℝ 2 liftFirst :=
    ((normal_smooth.of_le (by norm_num)).comp contDiff_fst).prodMk contDiff_snd
  have he (r : Arg) (hr : r.1 ∈ S2) : liftFirst r = r := by
    rw [liftFirst,normal_eq hr]
  refine ⟨C,hC,?_⟩
  intro l m B K hB H
  have hp := mul_nonneg hB (zero_le_one.trans hC)
  have hd (a : ℝ) (p : Arg) (h : Sub uncharged a (impact p)) :
      ContDiffAt ℝ 2 (fun r => K.Q a (liftFirst r)) p :=
    (K.smooth a (liftFirst p) h).comp p hf.contDiffAt
  refine ⟨⟨fun a r => K.Q a (liftFirst r),?_,hd,?_,?_⟩,?_⟩
  · intro a p h
    exact ContinuousAt.comp (f := fun z : ℝ × Arg => (z.1,liftFirst z.2))
      (g := K.Q.uncurry) (K.continuous a (liftFirst p) h)
      (continuousAt_fst.prodMk (hf.continuous.continuousAt.comp continuousAt_snd))
  · intro a p _ h hx
    obtain ⟨u,_,hu,_,_,hu',_⟩ := unit_pair hx (q := 0) (by simp) (by simp) (by simp)
    let d := Real.sqrt (impact p)
    have h' : Sub uncharged a (d^2) := by rw [Real.sq_sqrt h.hy]; exact h
    have hh := H.value _ _ h' u hu
    rw [show dilate d u = p from hu'] at hh
    rw [he _ hx]
    exact hh.trans (le_mul_of_one_le_right hB hC)
  · intro a p _ h hx q ho hq hv
    obtain ⟨u,v,hu,hv',ho',hu',hv'₁⟩ := unit_pair hx ho hq hv
    let d := Real.sqrt (impact p)
    have hd' : Sub uncharged a (d^2) := by rw [Real.sq_sqrt h.hy]; exact h
    have hz : rayPath d u v 0 = p := by
      rw [rayPath,zero_smul,zero_smul,add_zero,add_zero,normal_eq hu.2]
      exact hu'
    have hq' : HasDerivAt (rayPath d u v) q 0 := hv'₁ ▸ ray_deriv hu ho'
    have ha := ((hd a p h).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hq' hz.symm
    rw [← Real.norm_eq_abs,← ha.deriv]
    apply norm_deriv_le_of_lip' hp
    filter_upwards [normalized_line hu hv'] with t ht
    rw [Function.comp_apply,Function.comp_apply,hz,he p hx,sub_zero,Real.norm_eq_abs]
    have ha' := H.diff _ _ hd' u (normalizedPair (u + t • v)) hu ht.1
    rw [show dilate d u = p from hu'] at ha'
    exact ha'.trans ((mul_le_mul_of_nonneg_left
      (by simpa [hu.normalized] using hc u _ hu.bound ht.2.1 :
        ‖normalizedPair (u+t • v)-u‖ ≤ C*‖u+t • v-u‖) hB).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left ht.2.2 hp))
  intro a p hx
  exact congrArg (K.Q a) (he p hx)

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
