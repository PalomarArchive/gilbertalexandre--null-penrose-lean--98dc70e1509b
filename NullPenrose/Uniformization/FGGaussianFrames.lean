module

public import NullPenrose.Uniformization.FGGaussianContractions

/-!
# Local orthonormal frames on a Gaussian null sheet

At each event project a fixed pair of angular vectors and orthonormalize
them with the actual metric. The resulting pair is continuous on a
neighborhood on which both norms stay positive.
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

/-- Affine Gaussian coordinates on a complete future sheet. The metric
is given before choosing a family of terminal cuts. -/
structure Source where
  M : Raw
  smooth : ContDiff ℝ 6 M.g
  split : ∀ z : Base, z.2 ∈ S2 → 0 ≤ z.1 → M.Split (atH z)
  spacelike : ∀ z : Base, z.2 ∈ S2 → 0 ≤ z.1 → ∀ v : V3, v ⬝ᵥ z.2 = 0 → v ≠ 0 →
    0 < M.g (atH z) (horizontal v) (horizontal v)
  affine : ∀ z : Base, z.2 ∈ S2 → 0 ≤ z.1 → M.inaffinity z = 0

namespace Source

abbrev Domain := Sph × ℝ

def point (z : Domain) := atH (max 0 z.2,pt z.1)

lemma point_cont : Continuous point := by
  have hpt : Continuous (fun z : Domain => pt z.1) := continuous_pt.comp continuous_fst
  exact (atH_smooth (k := 1)).continuous.comp ((continuous_const.max continuous_snd).prodMk hpt)

lemma point_eq {x : Sph} {s : ℝ} (hs : 0 ≤ s) : point (x,s) = atH (s,pt x) := by
  rw [point,max_eq_right hs]

variable (S : Source) {p : Domain} {f g : Domain → V3}

lemma split_point (z : Domain) : S.M.Split (point z) :=
  S.split _ (pt_dot_self _) (le_max_left _ _)

def pair (f g : Domain → V3) (z : Domain) : ℝ :=
  S.M.g (point z) (horizontal (f z)) (horizontal (g z))

lemma pair_cont (hf : ContinuousAt f p) (hg : ContinuousAt g p) :
    ContinuousAt (S.pair f g) p :=
  Local.g S.M point_cont.continuousAt
    (continuousAt_const.prodMk (continuousAt_const.prodMk hf))
    (continuousAt_const.prodMk (continuousAt_const.prodMk hg))

lemma pair_pos (ht : f p ⬝ᵥ pt p.1 = 0) (hn : f p ≠ 0) : 0 < S.pair f f p :=
  S.spacelike (max 0 p.2,pt p.1) (pt_dot_self p.1) (le_max_left _ _) _ ht hn

def unit (f : Domain → V3) (z : Domain) := (Real.sqrt (S.pair f f z))⁻¹ • f z

lemma unit_cont (hf : ContinuousAt f p) (hp : 0 < S.pair f f p) :
    ContinuousAt (S.unit f) p :=
  ((S.pair_cont hf hf).sqrt.inv₀ (Real.sqrt_pos.mpr hp).ne').smul hf

lemma unit_tan (ht : f p ⬝ᵥ pt p.1 = 0) : S.unit f p ⬝ᵥ pt p.1 = 0 := by
  rw [unit,smul_dotProduct,ht,smul_zero]

lemma unit_sq (hp : 0 < S.pair f f p) : S.pair (S.unit f) (S.unit f) p = 1 := by
  rw [pair,unit,horizontal_smul,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  change (Real.sqrt (S.pair f f p))⁻¹ * ((Real.sqrt (S.pair f f p))⁻¹ * S.pair f f p) = 1
  field_simp [(Real.sqrt_pos.mpr hp).ne']
  rw [Real.sq_sqrt hp.le]

def reject (f g : Domain → V3) (z : Domain) :=
  g z - S.pair (S.unit f) g z • S.unit f z

lemma reject_cont (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (hp : 0 < S.pair f f p) : ContinuousAt (S.reject f g) p :=
  hg.sub ((S.pair_cont (S.unit_cont hf hp) hg).smul (S.unit_cont hf hp))

lemma reject_tan (ht : f p ⬝ᵥ pt p.1 = 0) (hu : g p ⬝ᵥ pt p.1 = 0) :
    S.reject f g p ⬝ᵥ pt p.1 = 0 := by
  rw [reject,sub_dotProduct,hu,smul_dotProduct,S.unit_tan ht,smul_zero,sub_zero]

lemma reject_pos (ht : f p ⬝ᵥ pt p.1 = 0) (hu : g p ⬝ᵥ pt p.1 = 0)
    (hfg : f p ⬝ᵥ g p = 0) (hgg : g p ⬝ᵥ g p = 1) :
    0 < S.pair (S.reject f g) (S.reject f g) p := by
  apply S.pair_pos (S.reject_tan ht hu)
  intro h
  have he := congrArg (fun x => x ⬝ᵥ g p) h
  rw [reject,sub_dotProduct,smul_dotProduct,unit,smul_dotProduct,hfg,hgg,
    smul_zero,smul_zero,sub_zero,zero_dotProduct] at he
  exact one_ne_zero he

lemma reject_orth (g : Domain → V3) (hp : 0 < S.pair f f p) :
    S.pair (S.unit f) (S.unit (S.reject f g)) p = 0 := by
  have he : horizontal (S.reject f g p) = horizontal (g p) -
      S.pair (S.unit f) g p • horizontal (S.unit f p) := by
    simp [reject,horizontal]
  have hu : S.unit (S.reject f g) p =
      (Real.sqrt (S.pair (S.reject f g) (S.reject f g) p))⁻¹ • S.reject f g p := rfl
  rw [pair,hu,horizontal_smul,map_smul,he,map_sub,map_smul]
  change _ • (S.pair (S.unit f) g p - S.pair (S.unit f) g p • S.pair (S.unit f) (S.unit f) p) = _
  rw [S.unit_sq hp,smul_eq_mul,smul_eq_mul,mul_one,sub_self,mul_zero]

lemma frame_valid (ht : f p ⬝ᵥ pt p.1 = 0) (hu : g p ⬝ᵥ pt p.1 = 0)
    (hp : 0 < S.pair f f p) (hq : 0 < S.pair (S.reject f g) (S.reject f g) p) :
    (Tetrad.standard (horizontal (S.unit f p))
      (horizontal (S.unit (S.reject f g) p))).Valid S.M (point p) := by
  have h := S.split_point p
  exact ⟨h.hx,ell_tan _,other_tan _,S.unit_tan ht,S.unit_tan (S.reject_tan ht hu),
    (h.hl ell).trans neg_zero,h.hl other,(h.hl (horizontal _)).trans neg_zero,
    (h.hl (horizontal _)).trans neg_zero,(h.hn other).trans neg_zero,
    (h.hn (horizontal _)).trans neg_zero,(h.hn (horizontal _)).trans neg_zero,
    S.unit_sq hp,S.reject_orth g hp,S.unit_sq hq⟩

def projected (u : V3) (z : Domain) := tproj (pt z.1) u

lemma projected_tan (u : V3) (z : Domain) : projected u z ⬝ᵥ pt z.1 = 0 :=
  tproj_tangent (pt_dot_self z.1) u

lemma projected_cont (u : V3) : Continuous (projected u) := by
  have hpt : Continuous (fun z : Domain => pt z.1) := continuous_pt.comp continuous_fst
  exact continuous_const.sub ((continuous_const.dotProduct hpt).smul hpt)

lemma continuous_horizontal (hf : ContinuousAt f p) :
    ContinuousAt (fun z => horizontal (f z)) p :=
  continuousAt_const.prodMk (continuousAt_const.prodMk hf)

theorem local_frame (p : Domain) : ∃ u v : Domain → Event,
    ContinuousAt u p ∧ ContinuousAt v p ∧
      ∀ᶠ z in 𝓝 p, (Tetrad.standard (u z) (v z)).Valid S.M (point z) := by
  obtain ⟨θ,φ,he⟩ := exists_nVec_eq (pt_dot_self p.1)
  have F : Frame (eθ θ φ) (eφ θ φ) (pt p.1) := he ▸ frameS θ φ
  let f := projected (eθ θ φ)
  let g := projected (eφ θ φ)
  have hf : ContinuousAt f p := (projected_cont _).continuousAt
  have hg : ContinuousAt g p := (projected_cont _).continuousAt
  have hf' : f p = eθ θ φ := Screen.proj_eq F.hux
  have hg' : g p = eφ θ φ := Screen.proj_eq F.hvx
  have hp : 0 < S.pair f f p := S.pair_pos (projected_tan _ _) (by
    intro h
    have hu := F.hu
    rw [← hf',h,zero_dotProduct] at hu
    exact zero_ne_one hu)
  have hq : 0 < S.pair (S.reject f g) (S.reject f g) p :=
    S.reject_pos (projected_tan _ _) (projected_tan _ _) (by rw [hf',hg',F.huv]) (by rw [hg',F.hv])
  have hr := S.reject_cont hf hg hp
  refine ⟨_,_,continuous_horizontal (S.unit_cont hf hp),
    continuous_horizontal (S.unit_cont hr hq),?_⟩
  filter_upwards [(S.pair_cont hf hf).eventually (lt_mem_nhds hp),
    (S.pair_cont hr hr).eventually (lt_mem_nhds hq)] with z ha hb
  exact S.frame_valid (projected_tan _ z) (projected_tan _ z) ha hb

end Source
end GaussianEnd

end NullPenrose.Uniformization.FG
end
