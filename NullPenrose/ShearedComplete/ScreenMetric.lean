module

public import NullPenrose.ShearedComplete.FiniteCoframe

/-!
# Regular screen metrics and positive extensions

The intrinsic metric is represented by its restriction to tangent planes.
Positive determinant and positive trace are imposed only between the cuts.
Compactness produces smooth positive continuations of both scalars for
ambient formulas involving square roots or reciprocals.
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

lemma tr_block {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x) (M : Endo) :
    Screen.tr x M = Matrix.trace (block U M) := by
  rw [Screen.tr_eq F, Matrix.trace, Fin.sum_univ_two]
  rfl

lemma det_block {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x) (M : Endo) :
    Screen.det x (tangentPart x M) = (block U M).det := by
  have ht (i : Fin 2) : tangentPart x M (U i) ⬝ᵥ x = 0 := by
    rw [tangentPart_apply,tproj_tangent F.hxx]
  rw [Screen.det, tr_block F, tr_block F, block_comp F _ _ ht, block_tangentPart F,
    Matrix.det_fin_two]
  simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.mul_apply]
  ring

def tube (T : V3 → ℝ) : Set Base := {z | z.2 ∈ S2 ∧ z.1 ∈ Icc 0 (T z.2)}

lemma compact_tube {T : V3 → ℝ} (hT : Continuous T) : IsCompact (tube T) := by
  obtain ⟨c,hc⟩ := isCompact_S2.exists_bound_of_continuousOn hT.continuousOn
  have he : tube T =
      (Icc 0 c ×ˢ S2) ∩ {z : Base | z.1 ≤ T z.2} := by
    ext z
    exact ⟨fun h => ⟨⟨⟨h.2.1,h.2.2.trans ((le_abs_self _).trans
      (hc z.2 h.1))⟩,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1.1,h.2⟩⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_S2).inter_right
    (isClosed_le continuous_fst (hT.comp continuous_snd))

lemma smooth_Fid {k : ℕ∞} : ContDiff ℝ k Fid := by
  have h : ContDiff ℝ k fun t : ℝ => Real.smoothTransition (4 * t - 1) :=
    (Real.smoothTransition.contDiff (n := k)).comp (by fun_prop)
  exact (contDiff_id.mul h).add ((contDiff_const.sub h).div_const 4)

/-- Smooth positive fields can be extended away from a compact set while
preserving the original germs at every point of the set. -/
lemma positive_near {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hc : IsCompact K) (hn : K.Nonempty) {f : X → ℝ} {k : ℕ∞}
    (hf : ContDiff ℝ k f) (hp : ∀ x ∈ K, 0 < f x) :
    ∃ g : X → ℝ, ContDiff ℝ k g ∧ (∀ x, 0 < g x) ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨p,hp',hm⟩ := hc.exists_isMinOn hn hf.continuous.continuousOn
  have hd := hp p hp'
  refine ⟨fun z => f p * Fid (f z / f p), contDiff_const.mul
    (smooth_Fid.comp (hf.div_const _)), fun _ => mul_pos hd (Fid_pos _),?_⟩
  intro z hz
  have he : 1/2 < f z / f p := (by norm_num : (1:ℝ)/2 < 1).trans_le
    ((one_le_div hd).mpr (hm hz))
  filter_upwards [(hf.continuous.div_const (f p)).continuousAt.eventually
    (eventually_gt_nhds he)] with y hy
  rw [Fid_eq (le_of_lt hy),mul_div_cancel₀ _ hd.ne']

lemma positive_representative {T : V3 → ℝ} (hT : Continuous T) (ht : ∀ x ∈ S2, 0 < T x)
    {f : Base → ℝ} (hf : ContDiff ℝ 4 f) (hp : ∀ z ∈ tube T, 0 < f z) :
    ∃ g : Base → ℝ, ContDiff ℝ 4 g ∧ (∀ z, 0 < g z) ∧ EqOn g f (tube T) ∧
      (∀ z ∈ tube T, g =ᶠ[𝓝 z] f) := by
  have hn : (tube T).Nonempty := ⟨(0,nVec 0 0),nVec_dot_self 0 0,le_rfl,
    (ht _ (nVec_dot_self 0 0)).le⟩
  obtain ⟨g,hg,hpos,he⟩ := positive_near (compact_tube hT) hn hf hp
  exact ⟨g,hg,hpos, fun z hz => (he z hz).self_of_nhds, he⟩

/-- A family of positive two-metrics, with terminal graph and affine gauge.
Only the restriction of q to tangent vectors enters the construction.
The trace condition at the graph is equivalent to θ(T)=2/R. -/
structure ScreenMetric where
  T : V3 → ℝ
  R : V3 → ℝ
  q : Base → Endo
  time : ContDiff ℝ 3 T
  size : ContDiff ℝ 2 R
  smooth : ContDiff ℝ 4 q
  hT : ∀ x ∈ S2, 0 < T x
  hR : ∀ x ∈ S2, 0 < R x
  symmetric : ∀ ω, ∀ s ∈ Icc 0 (T (nVec ω.1 ω.2)), (skyBlock q ω s)ᵀ = skyBlock q ω s
  det_pos : ∀ ω, ∀ s ∈ Icc 0 (T (nVec ω.1 ω.2)), 0 < (skyBlock q ω s).det
  tr_pos : ∀ ω, ∀ s ∈ Icc 0 (T (nVec ω.1 ω.2)), 0 < Matrix.trace (skyBlock q ω s)
  graph : ∀ ω, skyBlock q ω (T (nVec ω.1 ω.2)) = R (nVec ω.1 ω.2)^2 • (1 : M2)
  normalized : ∀ ω, Matrix.trace (skyBlock (radial q) ω (T (nVec ω.1 ω.2))) =
    4 * R (nVec ω.1 ω.2)

namespace ScreenMetric

variable (S : ScreenMetric)

def rawDet (z : Base) : ℝ := Screen.det z.2 (tangentPart z.2 (S.q z))

def rawTr (z : Base) : ℝ := Screen.tr z.2 (S.q z)

lemma det_rep : ∃ g : Base → ℝ, ContDiff ℝ 4 g ∧ (∀ z, 0 < g z) ∧ EqOn g S.rawDet (tube S.T) ∧
    (∀ z ∈ tube S.T, g =ᶠ[𝓝 z] S.rawDet) := by
  have hc : ContDiff ℝ 4 S.rawDet :=
    Screen.det_smooth contDiff_snd (smooth_tangentPart contDiff_snd S.smooth)
  apply positive_representative S.time.continuous S.hT hc
  rintro ⟨s,x⟩ ⟨hx,hs⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  change 0 < Screen.det (nVec θ φ) (tangentPart _ _)
  rw [det_block (axes_frame (θ,φ))]
  exact S.det_pos _ _ hs

lemma trace_rep : ∃ g : Base → ℝ, ContDiff ℝ 4 g ∧ (∀ z, 0 < g z) ∧ EqOn g S.rawTr (tube S.T) ∧
    (∀ z ∈ tube S.T, g =ᶠ[𝓝 z] S.rawTr) := by
  have hc : ContDiff ℝ 4 S.rawTr := Screen.tr_smooth contDiff_snd S.smooth
  apply positive_representative S.time.continuous S.hT hc
  rintro ⟨s,x⟩ ⟨hx,hs⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  change 0 < Screen.tr (nVec θ φ) _
  rw [tr_block (axes_frame (θ,φ))]
  exact S.tr_pos _ _ hs

def determinant : Base → ℝ := S.det_rep.choose

def trace : Base → ℝ := S.trace_rep.choose

def volume (z : Base) : ℝ := Real.sqrt (S.determinant z)

def scale (z : Base) : ℝ := Real.sqrt (S.trace z + 2 * S.volume z)

lemma determinant_C4 : ContDiff ℝ 4 S.determinant := S.det_rep.choose_spec.1

lemma trace_C4 : ContDiff ℝ 4 S.trace := S.trace_rep.choose_spec.1

lemma determinant_pos (z : Base) : 0 < S.determinant z := S.det_rep.choose_spec.2.1 _

lemma trace_pos (z : Base) : 0 < S.trace z := S.trace_rep.choose_spec.2.1 _

lemma volume_pos (z : Base) : 0 < S.volume z := Real.sqrt_pos.mpr (S.determinant_pos _)

lemma volume_C4 : ContDiff ℝ 4 S.volume :=
  S.determinant_C4.sqrt (fun z => (S.determinant_pos z).ne')

lemma scale_pos (z : Base) : 0 < S.scale z :=
  Real.sqrt_pos.mpr (add_pos (S.trace_pos _) (mul_pos (by norm_num) (S.volume_pos _)))

lemma scale_C4 : ContDiff ℝ 4 S.scale :=
  (S.trace_C4.add (contDiff_const.mul S.volume_C4)).sqrt
    (fun z => (add_pos (S.trace_pos z) (mul_pos (by norm_num) (S.volume_pos z))).ne')

variable (ω : ℝ × ℝ) {s : ℝ}

lemma volume_sq (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    S.volume (s,nVec ω.1 ω.2) ^ 2 = (skyBlock S.q ω s).det := by
  rw [volume, Real.sq_sqrt (S.determinant_pos _).le]
  exact (S.det_rep.choose_spec.2.2.1
    (show (s,nVec ω.1 ω.2) ∈ tube S.T from ⟨nVec_dot_self _ _,hs⟩)).trans (det_block (axes_frame ω) _)

lemma scale_sq (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    S.scale (s,nVec ω.1 ω.2) ^ 2 =
    Matrix.trace (skyBlock S.q ω s) + 2 * S.volume (s,nVec ω.1 ω.2) := by
  rw [scale, Real.sq_sqrt (add_pos (S.trace_pos _) (mul_pos (by norm_num) (S.volume_pos _))).le]
  exact congrArg (· + _) ((S.trace_rep.choose_spec.2.2.1
    (show (s,nVec ω.1 ω.2) ∈ tube S.T from ⟨nVec_dot_self _ _,hs⟩)).trans
    (tr_block (axes_frame ω) _))

end ScreenMetric


end

end NullPenrose.ShearedFit
