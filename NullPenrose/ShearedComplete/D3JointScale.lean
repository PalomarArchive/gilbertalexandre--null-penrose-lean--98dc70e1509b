module

public import NullPenrose.ShearedComplete.D3SmoothParameters
public import NullPenrose.ShearedComplete.D3ImplicitBounds

/-!
# Simultaneous variation of the scale and the angular impact

Write `z = a/R` and `u = 1/(1+s)`.  The compactified equation
`z = u * gain(a, |b|², z)` is transverse even at `u = z = 0`.
This yields bounds for mixed derivatives, including the scale direction,
uniform on positive time and compact subcritical parameter sets.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.Compact

open Filter Topology MeasureTheory Set
open scoped ContDiff

open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open Function

noncomputable section

variable {θ : Voltage} {a y t z u : ℝ} {p : Arg} {q : ℝ × Arg}

private theorem clock_deriv (h : Sub θ a y) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun v => clock θ (a,y,v)) (-drag θ (y / a^2) z) z := by
  have hd : ContDiffAt ℝ 2 (drag θ (y/a^2)) z :=
    (smooth_drag h.ratio_lt hz).comp z (contDiffAt_const.prodMk contDiffAt_id)
  refine intervalIntegral.integral_hasDerivAt_left (f := drag θ (y/a^2)) (a := z) (b := 1) ?_ ?_ ?_
  · exact ((drag_cont h.ratio_lt).mono
      (Icc_subset_Icc_left hz.1)).intervalIntegrable_of_Icc hz.2
  · obtain ⟨U,hU,ho,hzU⟩ := mem_nhds_iff.mp (hd.eventually (by norm_num))
    exact ContinuousAt.stronglyMeasurableAtFilter ho
      (fun _ h => (show ContDiffAt ℝ 2 _ _ from hU h).continuousAt) z hzU
  exact hd.continuousAt

/-- The radial derivative of the implicit equation cannot vanish on the
compactified zero set, including the infinite-time face. -/
theorem transverse (h : Sub θ a y) (hz : z ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u)
    (he : z - u * gain θ (a,y,z) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt (fun v => v - u * gain θ (a,y,v)) c z := by
  let d := drag θ (y/a^2) z
  let b := 1 - a + a * clock θ (a,y,z)
  have hd : 0 ≤ d := div_nonneg
    (mul_nonneg (div_nonneg h.hy (sq_nonneg _)) (factor_nonneg θ hz))
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one (Real.sqrt_nonneg _)))
  refine ⟨1 - u * (b - z*a*d),?_,?_⟩
  · have he' : z - u * (a + z*b) = 0 := he
    rcases hu.eq_or_lt with rfl|hu
    · simp
    have hp : 0 < u*a*(1 + z^2*d) := mul_pos (mul_pos hu h.ha)
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) hd))
    intro hz'
    apply hp.ne'
    linear_combination z * hz' - he'
  · have hc := ((clock_deriv h hz).const_mul a).const_add (1-a)
    have hg := ((hasDerivAt_id' z).mul hc).const_add a
    refine ((hasDerivAt_id' z).sub (hg.const_mul u)).congr_deriv ?_
    dsimp [b,d]
    ring

private def equation (θ : Voltage) (v : ((ℝ × Arg) × ℝ) × ℝ) :=
  v.2 - v.1.2 * gain θ (v.1.1.1,impact v.1.1.2,v.2)

private theorem equation_smooth (h : Sub θ q.1 (impact q.2)) (hz : z ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (equation θ) ((q,u),z) := by
  have hG := gain_smooth_all (θ := θ)
    (p := (q.1,impact q.2,z)) ⟨h,hz⟩
  exact contDiffAt_snd.sub (contDiffAt_fst.snd.mul
    (hG.comp (g := gain θ) ((q,u),z) (contDiffAt_fst.fst.fst.prodMk
      ((impact_smooth_all.contDiffAt.comp _ contDiffAt_fst.fst.snd).prodMk contDiffAt_snd))))

private theorem equation_regular (h : Sub θ q.1 (impact q.2)) (hz : z ∈ Icc (0:ℝ) 1)
    (hu : 0 ≤ u) (he : equation θ ((q,u),z) = 0) :
    (fderiv ℝ (equation θ) ((q,u),z) ∘L
      ContinuousLinearMap.inr ℝ ((ℝ × Arg) × ℝ) ℝ).IsInvertible := by
  obtain ⟨c,hc,hd⟩ := transverse h hz hu he
  exact partial_invertible ((equation_smooth h hz).of_le (by simp)) hd hc

def jointScale (θ : Voltage) (t : ℝ) (q : ℝ × Arg) := scale θ q.1 t q.2
def jointParams (θ : Voltage) (t : ℝ) (q : ℝ × Arg) := params θ q.1 t q.2

theorem jointScale_continuous (h : Sub θ q.1 (impact q.2)) (ht : 0 ≤ t) :
    ContinuousAt (jointScale θ t) q :=
  continuousAt_fst.div ((h.smooth_R ht).continuousAt.comp (f := fun w : ℝ × Arg => (w.1,impact w.2,t))
    (continuousAt_fst.prodMk
      ((smooth_impact.continuous.continuousAt.comp continuousAt_snd).prodMk continuousAt_const)))
    (h.pos ht).ne'

private theorem equation_zero (h : Sub θ q.1 (impact q.2)) (ht : 0 ≤ t) :
    equation θ ((q,1/(1+t)),jointScale θ t q) = 0 := by
  change reciprocal θ q.1 (impact q.2) t -
    1/(1+t) * gain θ (q.1,impact q.2,reciprocal θ q.1 (impact q.2) t) = 0
  rw [h.reciprocal_gain ht]
  field_simp
  ring

private theorem equation_near (h : Sub θ q.1 (impact q.2)) (ht : 0 ≤ t) :
    ∀ᶠ r in 𝓝 q, equation θ ((r,1/(1+t)),jointScale θ t r) = 0 :=
  (Term.subnear h).mono fun _ hr => equation_zero hr ht

theorem jointScale_smooth (h : Sub θ q.1 (impact q.2)) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (jointScale θ t) q := by
  let u := 1/(1+t)
  let F (v : (ℝ × Arg) × ℝ) := equation θ ((v.1,u),v.2)
  have hz : jointScale θ t q ∈ Icc (0:ℝ) 1 := h.reciprocal_mem ht
  have hs : ContDiffAt ℝ ∞ F (q,jointScale θ t q) :=
    (equation_smooth (u := u) h hz).comp
      (f := fun v : (ℝ × Arg) × ℝ => ((v.1,u),v.2)) (q,jointScale θ t q)
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  obtain ⟨c,hc,hd⟩ := transverse h hz (show 0 ≤ u by unfold u; positivity) (equation_zero h ht)
  exact UniformJets.smooth_implicit hs
    (partial_invertible (hs.of_le (by simp)) hd hc) (jointScale_continuous h ht)
    (equation_near h ht)

theorem jointParams_smooth (h : Sub θ q.1 (impact q.2)) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (jointParams θ t) q :=
  contDiffAt_fst.prodMk ((impact_smooth_all.contDiffAt.comp q contDiffAt_snd).prodMk
    (jointScale_smooth h ht))

variable {K : Set (ℝ × Arg)}

theorem jointScale_uniform (hK : IsCompact K) (hs : ∀ w ∈ K, Sub θ w.1 (impact w.2)) :
    UniformJets (jointScale θ) K := by
  let S := (K ×ˢ Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1
  let C := S ∩ (equation θ) ⁻¹' {0}
  have hS : IsCompact S := (hK.prod isCompact_Icc).prod isCompact_Icc
  have hF : ∀ v ∈ S, ContDiffAt ℝ ∞ (equation θ) v :=
    fun _ hv => equation_smooth (hs _ hv.1.1) hv.2
  have hc : ContinuousOn (equation θ) S :=
    fun _ hv => (hF _ hv).continuousAt.continuousWithinAt
  have hC : IsCompact C := hS.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton) inter_subset_left
  refine UniformJets.of_implicit (v := fun t => 1/(1+t)) hC
    (fun _ hv => hF _ hv.1) (fun _ hv => hv.2) ?_ ?_
    (fun _ ht _ hw => jointScale_continuous (hs _ hw) ht.le)
    (fun _ ht _ hw => equation_near (hs _ hw) ht.le)
  · exact fun _ hv => equation_regular (hs _ hv.1.1.1) hv.1.2 hv.1.1.2.1 hv.2
  intro t ht w hw
  exact ⟨⟨⟨hw,by positivity,div_le_one_of_le₀ (by linarith) (by positivity)⟩,
    (hs w hw).reciprocal_mem ht.le⟩,equation_zero (hs w hw) ht.le⟩

theorem jointParams_uniform (hK : IsCompact K) (hs : ∀ w ∈ K, Sub θ w.1 (impact w.2)) :
    UniformJets (jointParams θ) K := by
  have ha := UniformJets.static (g := Prod.fst) hK (fun _ _ => contDiffAt_fst)
  have hi := UniformJets.static hK (g := fun w => impact w.2)
    (fun _ _ => impact_smooth_all.contDiffAt.comp (f := Prod.snd) _ contDiffAt_snd)
  have hy := hi.prodMk (jointScale_uniform hK hs)
    (fun _ _ _ _ => impact_smooth_all.contDiffAt.comp (f := Prod.snd) _ contDiffAt_snd)
    (fun _ ht _ hw => jointScale_smooth (hs _ hw) ht.le)
  exact ha.prodMk hy (fun _ _ _ _ => contDiffAt_fst)
    (fun _ ht _ hw => (jointParams_smooth (hs _ hw) ht.le).snd)

/-- Smoothness in the affine parameter as well as the scale and impact. -/
theorem jointScale_all (h : Sub θ q.1 (impact q.2)) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun v : (ℝ × Arg) × ℝ => jointScale θ v.2 v.1) (q,t) := by
  let u := 1/(1+t)
  let F (v : ((ℝ × Arg) × ℝ) × ℝ) := equation θ ((v.1.1,1/(1+v.1.2)),v.2)
  have hz : jointScale θ t q ∈ Icc (0:ℝ) 1 := h.reciprocal_mem ht.le
  have hs : ContDiffAt ℝ ∞ F ((q,t),jointScale θ t q) :=
    (equation_smooth (u := u) h hz).comp (f := fun v : ((ℝ × Arg) × ℝ) × ℝ =>
      ((v.1.1,1/(1+v.1.2)),v.2)) ((q,t),jointScale θ t q)
      ((contDiffAt_fst.fst.prodMk (contDiffAt_const.div
        (contDiffAt_const.add contDiffAt_fst.snd) (by dsimp; positivity))).prodMk contDiffAt_snd)
  obtain ⟨c,hc,hd⟩ := transverse h hz (show 0 ≤ u by unfold u; positivity)
    (equation_zero h ht.le)
  refine UniformJets.smooth_implicit (F := F) hs
    (partial_invertible (hs.of_le (by simp)) hd hc) ?_ ?_
  · have hi : Continuous (fun v : (ℝ × Arg) × ℝ => (v.1.1,impact v.1.2,v.2)) :=
      continuous_fst.fst.prodMk
        ((smooth_impact.continuous.comp continuous_fst.snd).prodMk continuous_snd)
    exact continuousAt_fst.fst.div
      ((h.smooth_R ht.le).continuousAt.comp (x := (q,t))
        (g := fun r : Triple => R θ r.1 r.2.1 r.2.2)
        (f := fun v : (ℝ × Arg) × ℝ => (v.1.1,impact v.1.2,v.2)) hi.continuousAt)
      (h.pos ht.le).ne'
  filter_upwards [continuousAt_fst.eventually (Term.subnear h),
    continuousAt_snd.eventually (lt_mem_nhds ht)] with v hv hv'
  exact equation_zero hv (le_of_lt hv')

theorem jointParams_all (h : Sub θ q.1 (impact q.2)) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun v : (ℝ × Arg) × ℝ => jointParams θ v.2 v.1) (q,t) :=
  contDiffAt_fst.fst.prodMk
    ((impact_smooth_all.contDiffAt.comp (q,t) contDiffAt_fst.snd).prodMk
      (jointScale_all h ht))

/-- A fixed compact subset of the parameter domain contains every image
of the selected compact set, simultaneously at all affine times. -/
theorem jointParams_compact (hK : IsCompact K) (hs : ∀ w ∈ K, Sub θ w.1 (impact w.2)) :
    ∃ L : Set Triple, IsCompact L ∧ L ⊆ domain θ ∧
      ∀ t, 0 ≤ t → MapsTo (jointParams θ t) K L := by
  let Φ (x : (ℝ × Arg) × ℝ) : Triple := (x.1.1,impact x.1.2,x.2)
  have hc : Continuous Φ := continuous_fst.fst.prodMk
    ((impact_smooth_all.continuous.comp continuous_fst.snd).prodMk continuous_snd)
  refine ⟨_,(hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).image hc,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨hs _ hw.1,hw.2⟩
  exact fun t ht w hw => ⟨(w,jointScale θ t w),⟨hw,(hs _ hw).reciprocal_mem ht⟩,rfl⟩

theorem jointWeights_uniform {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Triple → Y} (hK : IsCompact K) (hs : ∀ w ∈ K, Sub θ w.1 (impact w.2))
    (hg : ∀ r ∈ domain θ, ContDiffAt ℝ ∞ G r) :
    UniformJets (fun t w => G (jointParams θ t w)) K := by
  obtain ⟨L,hL,hL',hm⟩ := jointParams_compact hK hs
  exact (jointParams_uniform hK hs).comp (fun _ ht _ hw => jointParams_smooth (hs _ hw) ht.le)
    hL (fun _ ht => hm _ ht.le) fun _ hr => hg _ (hL' hr)

end

end NullPenrose.ShearedFit.RN.Compact
