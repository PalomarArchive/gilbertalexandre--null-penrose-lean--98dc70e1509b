module

public import NullPenrose.ShearedComplete.D2Data

/-!
# Bounded ambient representatives from angular estimates on the unit sphere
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


namespace D2


namespace Extension

def radius (x : V3) := x ⬝ᵥ x
def cut (x : V3) := Real.smoothTransition (2 * radius x - 1)
def normal (x : V3) := (1/Real.sqrt (Fid (radius x))) • x

lemma radius_smooth : ContDiff ℝ 3 radius := contDiff_dot contDiff_id contDiff_id

lemma cut_smooth : ContDiff ℝ 3 cut :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul radius_smooth).sub contDiff_const)

lemma normal_smooth : ContDiff ℝ 3 normal := by
  have h : ContDiff ℝ 3 Fid := smooth_Fid (k := 3)
  have hs := (h.comp radius_smooth).sqrt (fun _ => (Fid_pos _).ne')
  exact (contDiff_const.div hs (fun _ => (Real.sqrt_pos.mpr (Fid_pos _)).ne')).smul contDiff_id

lemma normal_mem {x : V3} (hx : 1/2 ≤ radius x) : normal x ∈ S2 := by
  have hp : 0 < radius x := (by norm_num : (0:ℝ) < 1/2).trans_le hx
  change normal x ⬝ᵥ normal x = 1
  rw [normal,Fid_eq hx,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change 1/√(radius x) * (1/√(radius x) * radius x) = 1
  field_simp
  rw [Real.sq_sqrt hp.le]

lemma cut_eq {x : V3} (hx : x ∈ S2) : cut x = 1 := by
  rw [cut,show radius x = 1 from hx]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

lemma normal_eq {x : V3} (hx : x ∈ S2) : normal x = x := by
  rw [normal,show radius x = 1 from hx,Fid_eq (by norm_num),Real.sqrt_one,div_one,one_smul]


def lift (F : Base → Endo) (z : Base) := cut z.2 • F (z.1,normal z.2)

lemma lift_smooth {F : Base → Endo} (hf : ContDiff ℝ 3 F) : ContDiff ℝ 3 (lift F) :=
  (cut_smooth.comp contDiff_snd).smul
    (hf.comp (contDiff_fst.prodMk (normal_smooth.comp contDiff_snd)))

lemma lift_eq (F : Base → Endo) {x : V3} (hx : x ∈ S2) (s : ℝ) :
    lift F (s,x) = F (s,x) := by rw [lift,cut_eq hx,normal_eq hx,one_smul]

lemma uniform {F : Base → Endo} (hf : ContDiff ℝ 2 F)
    (hb : ∃ C : ℝ, ∀ᶠ s in atTop, ∀ x ∈ S2, JetBound (fun y => F (s,y)) x C) :
    ∃ C, 1 ≤ C ∧ ∀ s, 0 ≤ s → ∀ x ∈ S2, JetBound (fun y => F (s,y)) x C := by
  obtain ⟨D,hD⟩ := hb
  obtain ⟨R,hR⟩ := eventually_atTop.mp hD
  let f (x : V3) (s : ℝ) := F (s,x)
  have hs : ContDiff ℝ 2 f.uncurry := hf.comp (contDiff_snd.prodMk contDiff_fst)
  have h₁ : Continuous (Tail.angular f).uncurry :=
    continuous_iff_continuousAt.mpr fun z =>
      (Tail.angular_smooth (p := z.1) (t := z.2) (n := 1) hs.contDiffAt).continuousAt
  have h₂ : Continuous (Tail.angular (Tail.angular f)).uncurry := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x,s⟩
    apply (Tail.angular_smooth (n := 0) _).continuousAt
    rw [zero_add]
    exact Tail.angular_smooth (n := 1) hs.contDiffAt
  have hk := isCompact_S2.prod (isCompact_Icc (a := 0) (b := R))
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn hs.continuous.continuousOn
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn h₂.continuousOn
  refine ⟨max 1 (max D (max a (max b c))),le_max_left _ _,fun s hs x hx => ?_⟩
  rcases le_total R s with ht|ht
  · exact (hR s ht x hx).mono (by simp)
  have hu : (x,s) ∈ S2 ×ˢ Icc 0 R := ⟨hx,hs,ht⟩
  exact ⟨(ha _ hu).trans (by simp),(hb _ hu).trans (by simp),(hc _ hu).trans (by simp)⟩


lemma away (F : Base → Endo) (s : ℝ) {x : V3} (hx : radius x < 1/2)
    {C : ℝ} (hc : 0 ≤ C) : JetBound (fun y => lift F (s,y)) x C := by
  have he : (fun y => lift F (s,y)) =ᶠ[𝓝 x] fun _ => (0:Endo) := by
    filter_upwards [radius_smooth.continuous.continuousAt.eventually (Iio_mem_nhds hx)]
      with y hy
    rw [lift,cut,Real.smoothTransition.zero_of_nonpos (by
      have h : radius y < 1/2 := hy
      linarith),zero_smul]
  apply JetBound.of_apply hc
  · rw [he.eq_of_nhds,norm_zero]
    exact hc
  · rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
    exact hc
  intro u v _ _
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq,
    show fderiv ℝ (fun _ : V3 => (0:Endo)) = fun _ => (0 : V3 →L[ℝ] Endo) from
      funext fun _ => fderiv_const_apply ..,fderiv_const_apply]
  exact (norm_zero (E := Endo)).trans_le hc


lemma lift_controlled {F : Base → Endo} (hf : ContDiff ℝ 3 F)
    (hb : ∃ C : ℝ, ∀ᶠ s in atTop, ∀ x ∈ S2, JetBound (fun y => F (s,y)) x C) :
    Controlled (fun s x => lift F (s,x)) where
  smooth := (lift_smooth hf).of_le (by norm_num)
  bound K hk := by
    have hf' : ContDiff ℝ 2 F := hf.of_le (by norm_num)
    have hn : ContDiff ℝ 2 normal := normal_smooth.of_le (by norm_num)
    have ht : ContDiff ℝ 2 cut := cut_smooth.of_le (by norm_num)
    obtain ⟨A,ha,hA⟩ := JetBound.on_compact hk hn
    obtain ⟨B,hb,hB⟩ := uniform hf' hb
    obtain ⟨C,hc,hC⟩ := JetBound.on_compact hk ht
    let D := max C (B*A+B*A*A)
    have hd : 1 ≤ D := hc.trans (le_max_left _ _)
    have hm : ContDiff ℝ 2 (fun p : ℝ × Endo => p.1 • p.2) := contDiff_fst.smul contDiff_snd
    obtain ⟨R,hr,hR⟩ := JetBound.on_compact (isCompact_closedBall (0 : ℝ × Endo) D) hm
    have hd₀ := zero_le_one.trans hd
    have hr₀ := zero_le_one.trans hr
    refine ⟨R*D+R*D*D,hr.trans ((le_mul_of_one_le_right hr₀ hd).trans
      (le_add_of_nonneg_right (by positivity))),fun s hs x hx => ?_⟩
    rcases lt_or_ge (radius x) (1/2) with he|he
    · exact away F s he (by positivity)
    have hg : ContDiff ℝ 2 (fun y => F (s,y)) := hf'.comp (contDiff_const.prodMk contDiff_id)
    have hH := (hB s hs _ (normal_mem he)).comp (f := normal)
      (hA _ hx) ha hb hn.contDiffAt hg.contDiffAt
    let g (y : V3) := (cut y,F (s,normal y))
    have hD : JetBound g x D := ((hC _ hx).mono (le_max_left _ _)).prod
      (hH.mono (le_max_right _ _)) ht.contDiffAt (hg.comp hn).contDiffAt
    have hu : g x ∈ Metric.closedBall (0 : ℝ × Endo) D := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hD.val
    exact (hR _ hu).comp hD hd hr
      (ht.contDiffAt.prodMk (hg.comp hn).contDiffAt) hm.contDiffAt

end Extension

end D2

end RN


end

end NullPenrose.ShearedFit
