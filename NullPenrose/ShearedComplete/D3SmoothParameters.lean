module

public import NullPenrose.ShearedComplete.D3JetEquation
public import NullPenrose.ShearedComplete.FitEquation
public import NullPenrose.ShearedComplete.D3Sensitivity

/-!
# Smooth compactification of the comparison parameters

Travel time gives a local smooth inverse even at the initial radius.  In
reciprocal radius the parameter equation is smooth on a fixed compact
interval including zero, so its derivatives stay bounded out to infinity.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN

open Filter Topology MeasureTheory Set
open scoped ContDiff

open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open Function

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {A B : E → ℝ} {f : E → ℝ → ℝ}

private theorem unit_smooth (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f.uncurry (x,t)) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, f y t) x := by
  apply contDiffAt_infty.mpr
  intro n
  let W := {q : E × ℝ | ContDiffAt ℝ n f.uncurry q}
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun q hq =>
    (show ContDiffAt ℝ n f.uncurry q from hq).eventually (by simp)
  have hsub : {x} ×ˢ Icc (0:ℝ) 1 ⊆ W := by
    rintro ⟨y,t⟩ ⟨rfl : y = x,ht⟩
    exact (hf t ht).of_le (m := n) (by simp)
  obtain ⟨U,V,hU,_,hx,ht,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hsub
  have hc : ContDiffOn ℝ n f.uncurry (U ×ˢ Icc (0:ℝ) 1) :=
    fun q hq => (show ContDiffAt ℝ n f.uncurry q from hUV ⟨hq.1,ht hq.2⟩).contDiffWithinAt
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  simpa only [WithTop.coe_natCast] using
    (ContDiffOn.parametric_integral (n := n) (μ := MeasureTheory.volume)
      hU isCompact_Icc Ioc_subset_Icc_self (by simpa using hc)
      measure_Ioc_lt_top.ne).contDiffAt (hU.mem_nhds (hx rfl))

/-- Smooth dependence on both endpoints of a finite interval, including a
degenerate interval and a reversal of the endpoint order. -/
theorem primitive_smooth_all (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x)
    (hf : ∀ t ∈ uIcc (A x) (B x), ContDiffAt ℝ ∞ f.uncurry (x,t)) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in A y..B y, f y t) x := by
  let F (y : E) (t : ℝ) := f y (A y + (B y - A y) * t)
  have hF : ContDiffAt ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, F y t) x := by
    apply unit_smooth
    intro t ht
    have hm : A x + (B x - A x) * t ∈ uIcc (A x) (B x) := by
      rcases le_total (A x) (B x) with h | h
      · rw [uIcc_of_le h]
        constructor <;> nlinarith [ht.1,ht.2]
      rw [uIcc_of_ge h]
      constructor <;> nlinarith [ht.1,ht.2]
    have hA := ha.comp (x,t) contDiffAt_fst
    have hB := hb.comp (x,t) contDiffAt_fst
    exact (hf _ hm).comp (x,t) (contDiffAt_fst.prodMk (hA.add ((hB.sub hA).mul contDiffAt_snd)))
  refine ((hb.sub ha).smul hF).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [F]

end Integral

namespace Compact

variable {θ : Voltage} {a t r : ℝ} {p : Arg}

theorem impact_smooth_all : ContDiff ℝ ∞ impact :=
  (contDiff_dot_self (k := ⊤)).comp contDiff_snd

private theorem travel_smooth (h : Sub θ a (impact p)) (hr : 20*a/21 ≤ r) :
    ContDiffAt ℝ ∞ (fun q : Arg × ℝ => travel θ a (impact q.1) q.2) (p,r) := by
  apply primitive_smooth_all (f := fun q t => 1 / D θ a (impact q.1) t)
    contDiffAt_const contDiffAt_snd
  intro z hz
  have hz' := (le_inf h.range.left.le hr).trans hz.1
  have hz0 : z ≠ 0 := (lt_of_lt_of_le (by linarith [h.ha] : 0 < 20*a/21) hz').ne'
  refine contDiffAt_const.div ?_ (D_pos h.range hz').ne'
  refine ContDiffAt.sqrt ?_ (Q_pos h.range hz').ne'
  have hi := impact_smooth_all
  unfold Q f factor
  fun_prop (disch := simp [hz0])

/-- Joint smoothness at the moving radius, even at the initial point where
the canonical inverse is defined using a truncated travel function. -/
theorem radius_smooth (h : Sub θ a (impact p)) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (fun z : Arg × ℝ => R θ a (impact z.1) z.2) (p,t) := by
  let x := (p,t)
  let r := R θ a (impact p) t
  let F (q : (Arg × ℝ) × ℝ) := travel θ a (impact q.1.1) q.2 - q.1.2
  have hr := h.above ht
  have hF : ContDiffAt ℝ ∞ F (x,r) :=
    ((travel_smooth h hr.le).comp (x,r) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub
      contDiffAt_fst.snd
  have hd : HasDerivAt (fun z => F (x,z)) (1 / D θ a (impact p) r) r :=
    (h.range.travel_diff hr).sub_const t
  have hi := partial_invertible (hF.of_le (by simp)) hd (one_div_ne_zero (D_pos h.range hr.le).ne')
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let G := hF.implicitFunction hn hi
  have hG : ContDiffAt ℝ ∞ G x := hF.contDiffAt_implicitFunction hn hi
  have hx : G x = r := hF.implicitFunction_apply_self hn hi
  have hR : ∀ᶠ q in 𝓝 x, 20*a/21 < G q :=
    hG.continuousAt.eventually (lt_mem_nhds (by rw [hx]; exact hr))
  have hY : ∀ᶠ q in 𝓝 x, Sub θ a (impact q.1) :=
    continuousAt_fst.eventually (Term.subnear_fixed h)
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [hR,hY,hF.eventually_apply_implicitFunction hn hi] with q hq hq' he
  have heq : travel θ a (impact q.1) (G q) = q.2 := by
    change travel θ a (impact q.1) (G q) - q.2 = travel θ a (impact p) r - t at he
    rw [(h.spec ht).2,sub_self] at he
    exact sub_eq_zero.mp he
  exact heq ▸ hq'.range.inverse hq

theorem params_smooth (h : Sub θ a (impact p)) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (fun z : Arg × ℝ => params θ a z.2 z.1) (p,t) :=
  contDiffAt_const.prodMk (((impact_smooth_all.contDiffAt).comp (p,t) contDiffAt_fst).prodMk
    (contDiffAt_const.div (radius_smooth h ht) (h.pos ht).ne'))

section Weights

variable {p : Triple}

lemma integrated_smooth_all {F : ℝ → ℝ → ℝ} (hp : p ∈ domain θ)
    (hF : ∀ z ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F.uncurry (p.2.1/p.1^2,z)) :
    ContDiffAt ℝ ∞ (fun q : Triple => ∫ z in q.2.2..1, F (q.2.1/q.1^2) z) p := by
  apply primitive_smooth_all (f := fun q z => F (q.2.1/q.1^2) z)
    contDiffAt_snd.snd contDiffAt_const
  rw [uIcc_of_le hp.2.2]
  intro z hz
  exact (hF z ⟨hp.2.1.trans hz.1,hz.2⟩).comp (p,z)
    (((contDiffAt_fst.snd.fst).div (contDiffAt_fst.fst.pow 2)
      (pow_ne_zero _ hp.1.ha.ne')).prodMk contDiffAt_snd)


lemma clock_smooth_all (hp : p ∈ domain θ) : ContDiffAt ℝ ∞ (clock θ) p :=
  integrated_smooth_all (F := drag θ) hp fun _ hz => Exterior.drag_smooth hp.1.ratio_lt hz

lemma gain_smooth_all (hp : p ∈ domain θ) : ContDiffAt ℝ ∞ (gain θ) p := by
  unfold gain
  have hc := clock_smooth_all hp
  fun_prop

lemma lens_smooth_all (hp : p ∈ domain θ) : ContDiffAt ℝ ∞ (lens θ) p :=
  (integrated_smooth_all (F := dist θ) hp fun _ hz =>
    AngularRegularity.dist_smooth hp.1.ratio_lt hz).div contDiffAt_fst hp.1.ha.ne'

lemma speedAt_smooth_all (hp : p ∈ domain θ) : ContDiffAt ℝ ∞ (speedAt θ) p :=
  (Exterior.speed_smooth hp.1.ratio_lt hp.2).comp (f := fun p : Triple => (p.2.1/p.1^2,p.2.2)) p
    ((contDiffAt_snd.fst.div (contDiffAt_fst.pow 2) (pow_ne_zero _ hp.1.ha.ne')).prodMk
    contDiffAt_snd.snd)

lemma sensitivity_smooth_all (hp : p ∈ domain θ) : ContDiffAt ℝ ∞ (sensitivity θ) p := by
  unfold sensitivity
  have hs := speedAt_smooth_all hp
  have hl := lens_smooth_all hp
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (mul_ne_zero two_ne_zero hp.1.ha.ne')

private theorem length_kernel {y : ℝ} (h : Sub θ a y) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Lker θ q.1 q.2) (a,y) :=
  ((AngularRegularity.length_smooth h.ratio_lt).comp (a,y)
    (contDiffAt_snd.div (contDiffAt_fst.pow 2) (pow_ne_zero _ h.ha.ne'))).div
      contDiffAt_fst h.ha.ne'

lemma first_smooth_all (hp : p ∈ domain θ) : ContDiffAt ℝ ∞ (first θ) p := by
  have hg := gain_smooth_all hp
  unfold first
  refine ContDiffAt.div ?_
    ((contDiffAt_fst.pow 2).mul <| contDiffAt_const.mul <|
      (length_kernel hp.1).comp p (contDiffAt_fst.prodMk contDiffAt_snd.fst))
    (mul_ne_zero (pow_ne_zero _ hp.1.ha.ne') (mul_ne_zero two_ne_zero hp.1.L_pos.ne'))
  fun_prop

lemma second_smooth_all (hp : p ∈ domain θ) : ContDiffAt ℝ ∞ (second θ) p := by
  have hg := gain_smooth_all hp
  have hs := speedAt_smooth_all hp
  have hl := lens_smooth_all hp
  unfold second
  refine ContDiffAt.div ?_ ((contDiffAt_fst.pow 3).mul <| contDiffAt_const.mul <|
    (length_kernel hp.1).comp p (contDiffAt_fst.prodMk contDiffAt_snd.fst))
    (mul_ne_zero (pow_ne_zero _ hp.1.ha.ne') (mul_ne_zero two_ne_zero hp.1.L_pos.ne'))
  fun_prop

lemma third_smooth_all (hp : p ∈ domain θ) : ContDiffAt ℝ ∞ (third θ) p := by
  have hg := gain_smooth_all hp
  have hs := speedAt_smooth_all hp
  have hl := lens_smooth_all hp
  unfold third
  refine ContDiffAt.div ?_ (contDiffAt_fst.mul <|
    (length_kernel hp.1).comp p (contDiffAt_fst.prodMk contDiffAt_snd.fst))
    (mul_ne_zero hp.1.ha.ne' hp.1.L_pos.ne')
  fun_prop

end Weights

theorem params_fixed (h : Sub θ a (impact p)) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (params θ a t) p :=
  (params_smooth h ht).comp (g := fun z : Arg × ℝ => params θ a z.2 z.1)
    (f := fun z => (z,t)) p (contDiffAt_id.prodMk contDiffAt_const)

variable {K : Set Arg}

theorem scale_uniform (hK : IsCompact K) (hs : ∀ p ∈ K, Sub θ a (impact p)) :
    UniformJets (scale θ a) K := by
  let G (q : Arg × ℝ) :=
    sensitivity θ (a,impact q.1,q.2) • fderiv ℝ impact q.1
  refine UniformJets.of_graph_derivative (G := G) hK
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) ?_ ?_ ?_ ?_
  · exact fun _ ht _ hp => (hs _ hp).reciprocal_mem ht.le
  · exact fun _ ht _ hp => (params_fixed (hs _ hp) ht.le).snd.snd
  · intro q hq
    have hd : (a,impact q.1,q.2) ∈ domain θ := ⟨hs _ hq.1,hq.2⟩
    exact ((sensitivity_smooth_all hd).comp q
      (contDiffAt_const.prodMk ((impact_smooth_all.contDiffAt.comp q contDiffAt_fst).prodMk
        contDiffAt_snd))).smul
      ((impact_smooth_all.fderiv_right (m := ∞) (by simp)).contDiffAt.comp q contDiffAt_fst)
  intro t ht p hp
  filter_upwards [Term.subnear_fixed (hs p hp)] with q hq
  exact scale_fderiv hq ht.le

theorem params_uniform (hK : IsCompact K) (hs : ∀ p ∈ K, Sub θ a (impact p)) :
    UniformJets (params θ a) K := by
  have h₀ := UniformJets.static (g := fun _ : Arg => a) hK (fun _ _ => contDiffAt_const)
  have hi := UniformJets.static hK (g := impact) (fun _ _ => impact_smooth_all.contDiffAt)
  have h₁ := hi.prodMk (scale_uniform hK hs)
    (fun _ _ _ _ => impact_smooth_all.contDiffAt)
    (fun _ ht _ hp => (params_fixed (hs _ hp) ht.le).snd.snd)
  exact h₀.prodMk h₁ (fun _ _ _ _ => contDiffAt_const)
    (fun _ ht _ hp => (params_fixed (hs _ hp) ht.le).snd)

/-- Every smooth expression on the compactified parameter domain has
uniform parameter jet bounds on the full generator. -/
theorem weights_uniform {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Triple → Y} (hK : IsCompact K) (hs : ∀ p ∈ K, Sub θ a (impact p))
    (hg : ∀ q ∈ domain θ, ContDiffAt ℝ ∞ G q) :
    UniformJets (fun t p => G (params θ a t p)) K := by
  let Φ (z : Arg × ℝ) : Triple := (a,impact z.1,z.2)
  have hc : Continuous Φ :=
    continuous_const.prodMk ((impact_smooth_all.continuous.comp continuous_fst).prodMk continuous_snd)
  have hL := (hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).image hc
  refine (params_uniform hK hs).comp
    (fun _ ht _ hp => params_fixed (hs _ hp) ht.le) hL ?_ ?_
  · exact fun t ht p hp => ⟨(p,scale θ a t p),⟨hp,(hs _ hp).reciprocal_mem ht.le⟩,rfl⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hg _ ⟨hs _ hq.1,hq.2⟩

end Compact

end NullPenrose.ShearedFit.RN
