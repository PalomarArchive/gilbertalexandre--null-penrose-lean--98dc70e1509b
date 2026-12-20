module

public import NullPenrose.Characteristic.MaxwellTensor
public import NullPenrose.Uniformization.FGAdSAffineSpeed


/-!
# Smooth conformal Maxwell fields at an AdS boundary

The normalized electric and magnetic components are both quadratic in the
defining function. Their finite charged density is O(z) uniformly over
the observation sphere. The proof uses the physical isometry, reciprocal
scaling of the two null normals, and smooth extension of the forms only.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace BoundaryMaxwell

open EM
variable {A : Data} {B : A.Atlas} {S : Source} {O : Observer}
  {G : A.GeneratorFlow 5} {W U : TwoForm} {P : ℝ → Cyl → Event}

/-- Smooth extension of the two-form in the conformal chart. We only need
tensor agreement on the cuts, with no convergence requirement on fluxes. -/
structure Compactification (A : Data) (W : TwoForm) (P : ℝ → Cyl → Event) where
  F : Cyl → Form
  smooth : ∀ x : Sph, ContDiffAt ℝ ∞ F (0,A.t₀,pt x)
  match_cut : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph,
    let c := A.atGraph (cut z x)
    ∀ u v, Tan (pt x) u → Tan (pt x) v →
    W.F (P z c) (fderiv ℝ (P z) c u) (fderiv ℝ (P z) c v) = F c u v

namespace Compactification

variable (D : Compactification A W P)

def density (p : X) :=
  D.F (A.atGraph p) (A.timelike p + Data.outside)
    ((1/2:ℝ) • (A.timelike p - Data.outside)) / A.L ^ 2

lemma regular : Regular D.density := by
  intro x
  have h := D.smooth x
  rw [← A.atGraph_wall x] at h
  exact (((h.comp (wall x) (A.atGraph_smooth x)).clm_apply
    ((A.smooth_timelike x).add contDiffAt_const)).clm_apply
    ((contDiffAt_const (c := (1/2:ℝ))).smul ((A.smooth_timelike x).sub contDiffAt_const))).div_const _

lemma factor (p : X) :
    D.F (A.atGraph p) (A.ell p) (A.inward p) = p.1^2 * D.density p := by
  rw [Data.ell,Data.inward,Data.N,Data.U,← smul_add,← smul_sub,
    smul_comm (1/2:ℝ) (p.1/A.L),density]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

end Compactification

def flux (W : TwoForm) (s : Sample B S O G) (h : S.Hypotheses A.nu) (x : V3) : ℝ :=
  let Y := s.sky h
  W.F (Y.cut x) (Y.outgoing x) (Y.normal x)

lemma contraction (s : Sample B S O G) (h : S.Hypotheses A.nu) (x : Sph) :
    let J := s.match_chart
    let p := cut s.atZ x
    let c := A.atGraph p
    flux W s h (pt (B.angle s.atZ x)) =
      W.F (J.transition.f c)
        (J.transition.D c (J.outgoing s.chart s.good h p))
        (J.transition.D c (J.incoming s.chart s.good h p)) := by
  let J := s.match_chart
  rw [flux]
  dsimp only [Sample.sky]
  rw [← J.cut_eq s.chart s.good h x,
    ← J.push_outgoing s.chart s.good h x,← J.push_incoming s.chart s.good h x]
  rfl

lemma evaluated (D : Compactification A W P) (h : S.Hypotheses A.nu)
    {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph,
      flux W (f z) h (pt x) = z^2 * D.density (B.point z x) := by
  filter_upwards [D.match_cut,hf,hp] with z hd hz he
  intro x
  let s := f z
  let a := (B.angle s.atZ).symm x
  let J := s.match_chart
  have hz' : s.atZ = z := hz
  have ha : pt x = pt (B.angle s.atZ a) := by simp [a]
  have hh := hd a
  rw [← he,show cut z a = cut s.atZ a by rw [hz']] at hh
  rw [ha,contraction]
  simp only [Change.D]
  rw [hh _ _ (J.outgoing_tan s.chart s.good h a) (J.incoming_tan s.chart s.good h a)]
  rw [J.outgoing_eq,J.incoming_eq]
  simp only [map_smul,smul_apply,smul_eq_mul]
  have hs := J.scale_pos s.chart s.good h a
  rw [inv_mul_cancel_left₀ hs.ne',D.factor]
  change s.atZ ^ 2 * D.density (B.point s.atZ x) = _
  rw [hz']

def added (W U : TwoForm) (s : Sample B S O G) (h : S.Hypotheses A.nu) (x : V3) :=
  (s.sky h).R x ^ 3 * ((flux W s h x)^2 + (flux U s h x)^2)

def coefficient (D : Compactification A W P) (E : Compactification A U P) (p : X) :=
  A.L ^ 3 * (D.density p ^ 2 + E.density p ^ 2)

lemma coefficient_regular (D : Compactification A W P) (E : Compactification A U P) :
    Regular (coefficient D E) :=
  (Regular.const _).mul ((D.regular.pow 2).add (E.regular.pow 2))

lemma added_eq (D : Compactification A W P) (E : Compactification A U P)
    (h : S.Hypotheses A.nu) {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph, added W U (f z) h (pt x) =
      z * B.scale z x ^ 3 * coefficient D E (B.point z x) := by
  filter_upwards [evaluated D h hf hp,evaluated E h hf hp,hf,self_mem_nhdsWithin]
    with z hd he hz h₀
  intro x
  have hr : ((f z).sky h).R (pt x) = B.radius (f z).atZ x := by
    let s := f z
    exact s.match_chart.target_radius s.chart s.good h (s.match_chart.expanding s.chart s.good) x
  have hn : z ≠ 0 := ne_of_gt h₀
  rw [added,hd,he,hr,hz,coefficient,Data.Atlas.radius]
  field_simp

lemma estimate (D : Compactification A W P) (E : Compactification A U P)
    (h : S.Hypotheses A.nu) {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z) :
    ∃ M > (0:ℝ), ∀ᶠ z in 𝓝[>] (0:ℝ),
      Continuous (fun w : ℝ × ℝ => added W U (f z) h (nVec w.1 w.2)) ∧
      ∀ x : Sph, |added W U (f z) h (pt x)| ≤ M*z := by
  obtain ⟨K,hk,he⟩ := B.aligned
  obtain ⟨C,hc,hb⟩ := (coefficient_regular D E).bounded
  obtain ⟨F,hF⟩ := (coefficient_regular D E).along B.angle
  refine ⟨(1+K)^3*C,by positivity,?_⟩
  filter_upwards [he, eventually_collar.mp hb,hF,added_eq D E h hf hp,
    Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with z hz hb hf' ha h₀
  constructor
  · have hh : (fun w : ℝ × ℝ => added W U (f z) h (nVec w.1 w.2)) =
        fun w => z * B.scale z (skyPt w) ^ 3 * F z (skyPt w) := by
      funext w
      rw [← pt_skyPt w,ha,hf']
      rfl
    rw [hh]
    exact (continuous_const.mul (((B.scale z).continuous.comp continuous_skyPt).pow 3)).mul
      ((F z).continuous.comp continuous_skyPt)
  · intro x
    obtain ⟨hs,hc⟩ := hz.1 x
    have hs' : B.scale z x ≤ 1 + K := by
      have h' := mul_le_of_le_one_right hk.le (pow_le_one₀ h₀.1.le h₀.2.le (n := 3))
      linarith [(le_abs_self _).trans hc,sq_nonneg z]
    rw [ha,abs_mul,abs_mul,abs_of_pos h₀.1,abs_of_pos (pow_pos hs 3)]
    calc
      _ ≤ z * (1+K)^3 * C := mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hs.le hs' _) h₀.1.le) (hb ((B.angle z).symm x))
        (abs_nonneg _) (mul_nonneg h₀.1.le (by positivity))
      _ = _ := by ring

def observable (W U : TwoForm) (s : Sample B S O G) (h : S.Hypotheses A.nu)
    (τ : ℝ) (w : ℝ × ℝ) := s.observable h τ w + added W U s h (nVec w.1 w.2)

/-- The electric and magnetic normal components are obtained in the actual
normalized sky of each Gaussian sample. Their contribution vanishes at
least linearly, so every charged reading has the same limiting four-vector. -/
theorem charge_limit (hn : A.IsNull) (D : Compactification A W P) (E : Compactification A U P)
    (h : S.Hypotheses A.nu) {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z) (τ : ℝ) :
    LastCut.atCoefficient A.L (LastCut.aspect A) (fun z => observable W U (f z) h τ) := by
  obtain ⟨C,_,hc⟩ := estimate D E h hf hp
  obtain ⟨M,_,hm⟩ := GaussianEnd.estimate hn h hf
  apply LastCut.atCoefficient_of_bound (B := LastCut.bound A.L M τ + C) (LastCut.aspect_cont A)
  filter_upwards [hc,hm,hf,LastCut.StripMatch.compatible B hn] with z hz hh he hv
  have ha := ((f z).consistent h).strip
  rw [he] at ha
  obtain ⟨hw,hE,hp,hd,ht,hx,_⟩ := hv ha
  have hcont : Continuous ((f z).observable h τ) := by
    rw [Sample.observable_eq]
    exact LastCut.observable_cont hw hE hp hd ht hx τ
  refine ⟨hcont.add hz.1,fun w => ?_⟩
  have hf' := hz.2 (skyPt w)
  rw [pt_skyPt] at hf'
  rw [observable,add_sub_right_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hh τ w) hf')

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
