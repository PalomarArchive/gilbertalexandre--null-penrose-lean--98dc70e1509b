module

public import NullPenrose.ShearedComplete.CutShift

/-!
# # A charge-preserving truncation on the actual affine sky

Only finite regularity of the radiative covector is needed on each
compact affine strip. The added radial electric field retains the
transport law without any asymptotic bound on the angular derivatives.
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


lemma Controlled.of_upper_support {f : ℝ → V3 → V3} (hf : ContDiff ℝ 2 f.uncurry)
    (T : ℝ) (ht : ∀ t ≥ T, f t = 0) : Controlled f where
  smooth := hf
  bound K hK := by
    let g (x : V3) (s : ℝ) := f s x
    have hs : ContDiff ℝ 2 g.uncurry := hf.comp (contDiff_snd.prodMk contDiff_fst)
    have h₁ : Continuous (Tail.angular g).uncurry :=
      continuous_iff_continuousAt.mpr fun z =>
        (Tail.angular_smooth (p := z.1) (t := z.2) (n := 1) hs.contDiffAt).continuousAt
    have h₂ : Continuous (Tail.angular (Tail.angular g)).uncurry := by
      apply continuous_iff_continuousAt.mpr
      rintro ⟨x,s⟩
      apply (Tail.angular_smooth (n := 0) _).continuousAt
      rw [zero_add]
      exact Tail.angular_smooth (n := 1) hs.contDiffAt
    have hk := hK.prod (isCompact_Icc (a := 0) (b := T))
    obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn hs.continuous.continuousOn
    obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn h₁.continuousOn
    obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn h₂.continuousOn
    refine ⟨max 1 (max a (max b c)),le_max_left _ _,fun s hs x hx => ?_⟩
    rcases le_total T s with h|h
    · rw [ht s h]
      constructor <;> simp
    have hu : (x,s) ∈ K ×ˢ Icc 0 T := ⟨hx,hs,h⟩
    exact ⟨(ha _ hu).trans (by simp),(hb _ hu).trans (by simp),(hc _ hu).trans (by simp)⟩

namespace Radiation.Cut

open NullPenrose.ShearedSkyTransport (divZS)


def density (S : D3Smooth) (A : Radiation) (x : V3) (s : ℝ) :=
  area S (s,x) * A.electric (s,x)

def truncate (S : D3Smooth) (A : Radiation) (T : ℝ) : Radiation where
  star z := factor T z.1 • A.star z
  electric z := electric T (density S A z.2) z.1 / area S z
  magnetic z := factor T z.1 * A.magnetic z

variable (S : D3Smooth) (A : Radiation) (T : ℝ)

lemma regular (h : ContDiff ℝ 2 A.star) : (truncate S A T).Regular := by
  have hχ : ContDiff ℝ 2 (factor T) := (factor_smooth T).of_le (by norm_num)
  have ht : ContDiff ℝ 2 (truncate S A T).star := (hχ.comp contDiff_fst).smul h
  refine ⟨ht,Controlled.of_upper_support ((contDiff_const.add contDiff_fst).smul ht)
    (T+1) ?_⟩
  intro t h
  ext x
  simp [weighted,truncate,factor_zero h]

lemma density_eq (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    density S A (sky ω) s = A.chargeDensity S.toComplete ω s := by
  rw [density,area_eq S ω hs,chargeDensity]

lemma div (h : ContDiff ℝ 2 A.star) (ω : Angle) (s : ℝ) :
    divZS (truncate S A T).displacement s ω = factor T s * divZS A.displacement s ω := by
  have he : (truncate S A T).displacement s = factor T s • A.displacement s := by
    ext x
    simp [displacement,Maxwell.current,truncate]
  have hd : DifferentiableAt ℝ (A.displacement s) (sky ω) :=
    ((Horizon.cross_smooth h contDiff_snd).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) _
  rw [divZS,he,divZS]
  unfold sky at hd
  simp [SkyTransport.divD,fderiv_const_smul hd,smul_dotProduct,mul_add]


variable {S A T} {C : ℝ}

lemma density_ray (hc : A.Closed S.toComplete) (ω : Angle) :
    ContinuousOn (density S A (sky ω)) (Ici 0) :=
  (hc.ray ω).congr (fun _ hs => density_eq S A ω hs)

lemma density_diff (hc : A.Closed S.toComplete) (ω : Angle) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (density S A (sky ω)) (divZS A.displacement s ω) s := by
  refine (hc.derivative ω s hs).congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds hs] with t ht
  exact density_eq S A ω ht

lemma truncate_density (S : D3Smooth) (A : Radiation) (T C : ℝ) (ω : Angle) {s : ℝ}
    (hs : 0 ≤ s) :
    (truncate S A T).chargeDensity (augment S T C).toComplete ω s =
      electric T (density S A (sky ω)) s := by
  simp only [chargeDensity,augment,truncate,area_eq S ω hs]
  rw [mul_div_cancel₀ _ ((S.X ω).ρ_pos hs).ne']


/-- Only the electric flux density needs an end bound. -/
def Bounded (S : D3Smooth) (A : Radiation) (C : ℝ) : Prop :=
  ∀ ω t, 0 ≤ t → |A.chargeDensity S.toComplete ω t| ≤ C

lemma Bounded.density_bound (h : Bounded S A C) (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    |density S A (sky ω) s| ≤ C := by
  rw [density_eq S A ω hs]
  exact h ω s hs

lemma initial (hT : 0 < T) (hc : A.Closed S.toComplete) (hb : Bounded S A C) (ω : Angle) :
    (truncate S A T).chargeDensity (augment S T C).toComplete ω 0 =
      A.chargeDensity S.toComplete ω 0 := by
  rw [truncate_density S A T C ω le_rfl,
    electric_eq hT.le le_rfl hT.le (density_ray hc ω) (fun _ h => hb.density_bound ω h),
    density_eq S A ω le_rfl]


theorem closed (hT : 0 < T) (h : ContDiff ℝ 2 A.star)
    (hc : A.Closed S.toComplete) (hb : Bounded S A C) :
    (truncate S A T).Closed (augment S T C).toComplete where
  initial := hc.initial.congr (fun ω => (initial hT hc hb ω).symm)
  ray ω := (electric_continuous hT (density_ray hc ω) (fun _ h => hb.density_bound ω h)
    (fun _ h => (density_diff hc ω h).differentiableAt)).congr
      (fun _ hs => truncate_density S A T C ω hs)
  derivative ω s hs := by
    rw [div S A T h ω s]
    refine (electric_deriv T hs (density_ray hc ω) (density_diff hc ω hs)).congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds hs] with t ht
    exact truncate_density S A T C ω ht

theorem charge (hT : 0 < T) (hc : A.Closed S.toComplete) (hb : Bounded S A C) :
    (truncate S A T).netCharge (augment S T C).toComplete = A.netCharge S.toComplete := by
  simp only [netCharge,initial hT hc hb]


theorem cone (hT : 0 < T) (hc : A.Closed S.toComplete) (hb : Bounded S A C)
    (ω : Angle) {s : ℝ} (hs : 0 < s) (h : A.Cone S.toComplete ω s) :
    (truncate S A T).Cone (augment S T C).toComplete ω s := by
  obtain ⟨q,hq,hδ⟩ := compensated hT.le hs (growth (S.X ω) hs.le) (density_ray hc ω)
    (fun _ h => hb.density_bound ω h)
  have hr := (S.X ω).ρ_pos hs.le
  rw [density_eq S A ω hs.le,chargeDensity,mul_div_cancel_left₀ _ hr.ne'] at hq
  have he : project (axes ω) ((truncate S A T).star (s,sky ω)) =
      factor T s • project (axes ω) (A.star (s,sky ω)) := by
    ext i
    simp [project,truncate,smul_dotProduct]
  have hp : (truncate S A T).electric (s,sky ω) =
      factor T s * A.electric (s,sky ω) + (1-factor T s)*q := by
    simp only [truncate,area_eq S ω hs.le,hq]
  rw [Cone,he,hp,added S T C ω hs.le]
  have hd : 0 < ((S.X ω).M s).det := by rwa [(S.X ω).M_det]
  exact Maxwell.Dominant.cut h hd (factor_mem T s) hδ


theorem verified (hT : 0 < T) (h : ContDiff ℝ 2 A.star)
    (hc : A.Closed S.toComplete) (hb : Bounded S A C)
    (hd : ∀ ω s, 0 < s → s ∉ (S.X ω).cuts → A.Cone S.toComplete ω s)
    {θ : Voltage} (Z : Test θ) :
    (truncate S A T).Laws (augment S T C).toComplete Z (A.netCharge S.toComplete) := by
  rw [← charge hT hc hb]
  exact (closed hT h hc hb).laws Z (regular S A T h)
    (fun ω s hs hn => cone hT hc hb ω hs (hd ω s hs hn))

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
