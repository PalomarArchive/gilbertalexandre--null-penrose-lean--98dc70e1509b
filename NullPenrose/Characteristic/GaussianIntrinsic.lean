module

public import NullPenrose.Characteristic.GaussianGauss

/-!
# Brioschi curvature in an arbitrary orthonormal frame

The equality extends to both end levels. No orientation convention
or choice of a parallel frame enters the orthonormal pair supplied
to the two-dimensional curvature formula.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

lemma either_frame {x a b : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0)
    (haa : a ⬝ᵥ a = 1) (hbb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    Frame a b x ∨ Frame b a x := by
  let w := crossProduct a b
  have F : Frame a b w := ⟨haa,hbb,hab,rfl⟩
  have he : x = (x ⬝ᵥ w) • w := by
    simpa only [dotProduct_comm x a, dotProduct_comm x b, ha, hb, zero_smul,
      zero_add] using F.decomp x
  have hh : (x ⬝ᵥ w)^2 = 1 := by
    have hp := F.dot_eq x x
    rw [dotProduct_comm x a, dotProduct_comm x b, ha, hb, show x ⬝ᵥ x = 1 from hx] at hp
    linarith only [hp]
  rcases sq_eq_one_iff.mp hh with h | h
  · rw [h, one_smul] at he
    exact Or.inl ⟨haa,hbb,hab,he.symm⟩
  · rw [h, neg_one_smul] at he
    exact Or.inr ⟨hbb,haa,(dotProduct_comm _ _).trans hab,
      (cross_anticomm a b).symm.trans he.symm⟩

lemma Coordinates.swap (g : Coefficients) (u v : Event) :
    Coordinates.brioschi g u v = Coordinates.brioschi g v u := by
  unfold Coordinates.brioschi Coordinates.principal Coordinates.screen
  ring

namespace Chart

variable (C : Chart) (h : C.S.NullConvergence)
local notation "D" => C.data h

lemma intrinsic_closed {s θ φ : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec θ φ))) :
    (D).intrinsic (s,nVec θ φ) = C.S.intrinsicGauss s θ φ := by
  let x := nVec θ φ
  have hz : (s,x) ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have ht := C.S.hT x hz.1
  have he : skyDiv (D).H (s,x) = skyDiv C.S.rootFlux (s,x) := by
    refine close_eq ht
      (((skyDiv_cont (D).H_C1).comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn)
      (((skyDiv_cont C.S.rootFlux_C1).comp
        (continuous_id.prodMk (continuous_const (y := x)))).continuousOn) ?_ hs
    intro t ht
    change skyDiv (D).H (t,nVec θ φ) = skyDiv C.S.rootFlux (t,nVec θ φ)
    rw [skyDiv_polar, skyDiv_polar]
    exact C.S.polar_div h t θ φ ⟨ht.1.le,ht.2⟩
  have hg := C.S.rawFlux_near hz
  rw [Data.intrinsic, he, skyDiv_polar, ScreenMetric.intrinsicGauss]
  have hv : (D).volume (s,nVec θ φ) = C.S.rawVolume (s,nVec θ φ) :=
    C.S.q_volume h (θ,φ) hs
  rw [hv]
  dsimp only [x] at hg
  simp only [jdiv,hg.fderiv_eq]

/-- The metric is evaluated on tangent vectors in ambient coordinates. -/
structure Orthonormal (z : Base) (a b : V3) : Prop where
  ha : a ⬝ᵥ z.2 = 0
  hb : b ⬝ᵥ z.2 = 0
  haa : C.S.q z a ⬝ᵥ a = 1
  hbb : C.S.q z b ⬝ᵥ b = 1
  hab : C.S.q z b ⬝ᵥ a = 0

lemma frame_choice {z : Base} (hz : z ∈ tube C.S.T) {a b : V3} (F : C.Orthonormal z a b) :
    Frame (C.E z a) (C.E z b) z.2 ∨ Frame (C.E z b) (C.E z a) z.2 := by
  have he (u v : V3) (hu : u ⬝ᵥ z.2 = 0) (hv : v ⬝ᵥ z.2 = 0) :
      C.E z u ⬝ᵥ C.E z v = C.S.q z v ⬝ᵥ u := by
    rw [← dual_dot]
    change ((dual (C.E z)).comp (C.E z)) v ⬝ᵥ u = _
    rw [← C.level hz, tangentPart_apply, Screen.proj_eq hv, tproj_dot_tan hu]
  exact either_frame hz.1 ((C.E_plane hz.1).tangent _) ((C.E_plane hz.1).tangent _)
    ((he a a F.ha F.ha).trans F.haa) ((he b b F.hb F.hb).trans F.hbb)
    ((he a b F.ha F.hb).trans F.hab)

include h in
theorem brioschi_frame {s θ φ : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec θ φ))) {a b : V3}
    (F : C.Orthonormal (s,nVec θ φ) a b) :
    Coordinates.brioschi (C.M.pull (atH (s,nVec θ φ))) (horizontal a) (horizontal b) =
      C.S.intrinsicGauss s θ φ := by
  let z := (s,nVec θ φ)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have he (u : V3) (hu : u ⬝ᵥ z.2 = 0) : horizontal u = C.B z (C.E z u) :=
    congrArg horizontal (C.inverse_frame hz hu).symm
  rw [he a F.ha, he b F.hb, ← C.intrinsic_closed h hs]
  rcases C.frame_choice hz F with hf | hf
  · exact C.gauss h hz hf
  · rw [Coordinates.swap]
    exact C.gauss h hz hf

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
