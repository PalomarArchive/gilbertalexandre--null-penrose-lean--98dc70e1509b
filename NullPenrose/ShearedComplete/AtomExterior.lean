module

public import NullPenrose.ShearedComplete.AtomData

/-!
# A smooth exterior representative beyond every graph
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


namespace Atom


open D2.Extension

structure Exterior (S : Sheet) where
  L : ℝ
  C : ℝ
  lower : 1 ≤ L
  upper : 1 ≤ C
  regular : ∀ s, L ≤ s → ∀ x ∈ S2, S.off (s,x)
  bound : ∀ s, L ≤ s → ∀ x ∈ S2, JetBound (fun y => S.residue (s,y)) x C

lemma Sheet.exterior_exists (S : Sheet) : Nonempty (Exterior S) := by
  obtain ⟨C,hC⟩ := S.angular
  obtain ⟨L,hL⟩ := eventually_atTop.mp (S.past.and hC)
  exact ⟨⟨max 1 L,max 1 C,le_max_left _ _,le_max_left _ _,fun s hs =>
    (hL s ((le_max_right _ _).trans hs)).1,fun s hs x hx =>
      ((hL s ((le_max_right _ _).trans hs)).2 x hx).mono (le_max_right _ _)⟩⟩

lemma lift_smooth_at {F : Base → Endo} {s : ℝ} {x : V3} {k : WithTop ℕ∞}
    (hk : k ≤ 3) (h : normal x ∈ S2 → ContDiffAt ℝ k F (s,normal x)) :
    ContDiffAt ℝ k (lift F) (s,x) := by
  rcases lt_or_ge (radius x) (1/2) with hx|hx
  · refine (contDiffAt_const (c := (0:Endo))).congr_of_eventuallyEq ?_
    have hu : Continuous (fun z : Base => radius z.2) := radius_smooth.continuous.comp continuous_snd
    filter_upwards [(hu.tendsto (s,x)).eventually (Iio_mem_nhds hx)] with z hz
    rw [lift,cut,Real.smoothTransition.zero_of_nonpos (by
      have h' : radius z.2 < 1/2 := hz
      linarith),zero_smul]
  exact (((cut_smooth.of_le hk).comp contDiff_snd).contDiffAt).smul
    ((h (normal_mem hx)).comp (s,x) (contDiffAt_fst.prodMk
      (((normal_smooth.of_le hk).comp contDiff_snd).contDiffAt)))

lemma Sheet.residue_smooth (S : Sheet) {z : Base} (hx : z.2 ∈ S2) (ho : S.off z) :
    ContDiffAt ℝ 3 S.residue z :=
  (S.regular z hx ho).1.sub (contDiffAt_fst.smul contDiffAt_const)

namespace Exterior

variable {S : Sheet} (B : Exterior S)

def clock (s : ℝ) := B.L + Fid (s-B.L)

lemma clock_lower (s : ℝ) : B.L ≤ B.clock s := le_add_of_nonneg_right (Fid_pos _).le

lemma clock_eq {s : ℝ} (hs : B.L+1 ≤ s) : B.clock s = s := by
  rw [clock,Fid_eq (by linarith)]
  ring

lemma clock_smooth : ContDiff ℝ 3 B.clock :=
  contDiff_const.add ((smooth_Fid (k := 3)).comp (contDiff_id.sub contDiff_const))

def field (z : Base) := lift S.residue (B.clock z.1,z.2)


lemma smooth : ContDiff ℝ 3 B.field := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨s,x⟩
  have h : ContDiffAt ℝ 3 (lift S.residue) (B.clock s,x) :=
    lift_smooth_at le_rfl fun hx => S.residue_smooth (z := (B.clock s,normal x)) hx
      (B.regular _ (B.clock_lower s) _ hx)
  exact h.comp (s,x) ((B.clock_smooth.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)


lemma controlled (J : Exterior S) : Controlled (fun s x => J.field (s,x)) where
  smooth := J.smooth.of_le (by norm_num)
  bound K hk := by
    have hn : ContDiff ℝ 2 normal := normal_smooth.of_le (by norm_num)
    have ht : ContDiff ℝ 2 cut := cut_smooth.of_le (by norm_num)
    obtain ⟨A,ha,hA⟩ := JetBound.on_compact hk hn
    let B := J.C
    have hb : 1 ≤ B := J.upper
    obtain ⟨C,hc,hC⟩ := JetBound.on_compact hk ht
    let D := max C (B*A+B*A*A)
    have hd : 1 ≤ D := hc.trans (le_max_left _ _)
    have hm : ContDiff ℝ 2 (fun p : ℝ × Endo => p.1 • p.2) := contDiff_fst.smul contDiff_snd
    obtain ⟨R,hr,hR⟩ := JetBound.on_compact (isCompact_closedBall (0 : ℝ × Endo) D) hm
    have hd₀ := zero_le_one.trans hd
    have hr₀ := zero_le_one.trans hr
    refine ⟨R*D+R*D*D,hr.trans ((le_mul_of_one_le_right hr₀ hd).trans
      (le_add_of_nonneg_right (by positivity))),fun s _ x hx => ?_⟩
    rcases lt_or_ge (radius x) (1/2) with he|he
    · exact away S.residue (J.clock s) he (by positivity)
    have hp := J.regular _ (J.clock_lower s) _ (normal_mem he)
    have hg : ContDiffAt ℝ 2 (fun y => S.residue (J.clock s,y)) (normal x) :=
      ((S.residue_smooth (z := (J.clock s,normal x)) (normal_mem he) hp).of_le
        (by norm_num)).comp _ (contDiffAt_const.prodMk contDiffAt_id)
    have hH := (J.bound _ (J.clock_lower s) _ (normal_mem he)).comp (f := normal)
      (hA _ hx) ha hb hn.contDiffAt hg
    let g (y : V3) := (cut y,S.residue (J.clock s,normal y))
    have hD : JetBound g x D := ((hC _ hx).mono (le_max_left _ _)).prod
      (hH.mono (le_max_right _ _)) ht.contDiffAt (hg.comp x hn.contDiffAt)
    have hu : g x ∈ Metric.closedBall (0 : ℝ × Endo) D := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hD.val
    exact (hR _ hu).comp hD hd hr
      (ht.contDiffAt.prodMk (hg.comp x hn.contDiffAt)) hm.contDiffAt


end Exterior

end Atom

end RN


end

end NullPenrose.ShearedFit
