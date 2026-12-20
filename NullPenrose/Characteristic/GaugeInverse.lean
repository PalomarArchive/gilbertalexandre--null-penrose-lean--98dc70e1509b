module

public import NullPenrose.Characteristic.CoordinateGauge

/-!
# Raising angular and spacetime covectors

We use a smooth inverse on the whole ambient space. Its values on the
closed generator interval, including both boundary cuts, are determined
by the actual angular metric.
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

namespace Affine

def invQ (S : ScreenMetric) (z : Base) : Endo :=
  (S.determinant z)⁻¹ • adjugate z.2 (S.q z)

lemma invQ_C4 (S : ScreenMetric) : ContDiff ℝ 4 (invQ S) :=
  (S.determinant_C4.inv fun z => (S.determinant_pos z).ne').smul
    (smooth_adjugate contDiff_snd S.smooth)

lemma invQ_plane (S : ScreenMetric) {z : Base} (hx : z.2 ∈ S2) :
    PlaneMap z.2 (invQ S z) :=
  plane_smul (plane_project hx _) _

lemma invQ_eq {S : ScreenMetric} {z : Base} (hz : z ∈ tube S.T) :
    (tangentPart z.2 (S.q z)).comp (invQ S z) =
      tangentPart z.2 (ContinuousLinearMap.id ℝ V3) := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  let ω := (θ,φ)
  have hf := axes_frame ω
  have hi := invQ_plane S (z := (s,nVec θ φ)) hz.1
  refine map_ext hf (plane_comp (plane_project hz.1 _) hi) (plane_project hz.1 _) ?_
  rw [block_comp hf _ _ (fun _ => hi.tangent _),block_tangentPart hf,block_tangentPart hf,
    block_identity hf,invQ,block_smul,block_adjugate hf]
  have he := (S.det_rep.choose_spec.2.2.1 hz).trans (det_block hf _)
  rw [ScreenMetric.determinant,he]
  exact inverse_right _ (S.det_pos ω s hz.2).ne'

lemma invQ_pair {S : ScreenMetric} {z : Base} (hz : z ∈ tube S.T) (v : V3)
    {u : V3} (hu : u ⬝ᵥ z.2 = 0) : S.q z (invQ S z v) ⬝ᵥ u = v ⬝ᵥ u := by
  have he := congrArg (fun A : Endo => A v ⬝ᵥ u) (invQ_eq hz)
  simpa only [ContinuousLinearMap.comp_apply,tangentPart_apply,tproj_dot_tan hu,
    Screen.proj_eq ((invQ_plane S hz.1).tangent _),ContinuousLinearMap.id_apply] using he

def read (f : V3 → ℝ) : V3 := fun i => f (Pi.single i 1)

lemma read_dot (f : V3 → ℝ) (hf : IsLinearMap ℝ f) (v : V3) : read f ⬝ᵥ v = f v := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  rw [dot3]
  conv_rhs => rw [hv]
  rw [hf.map_add,hf.map_add,hf.map_smul,hf.map_smul,hf.map_smul]
  simp only [read,smul_eq_mul]
  ring

def sharp (S : ScreenMetric) (z : Base) (f : Event → ℝ) : Event :=
  (-(f other),-(f ell),invQ S z (read (fun v => f (horizontal v))))

lemma sharp_tan (S : ScreenMetric) {z : Base} (hx : z.2 ∈ S2) (f : Event → ℝ) :
    Tan z.2 (sharp S z f) := (invQ_plane S hx).tangent _

lemma sharp_smooth (S : ScreenMetric) (f : Base → Event → ℝ)
    (h : ∀ a, ContDiff ℝ 4 (fun z => f z a)) :
    ContDiff ℝ 4 (fun z => sharp S z (f z)) :=
  (h _).neg.prodMk ((h _).neg.prodMk ((invQ_C4 S).clm_apply
    (contDiff_pi.mpr fun _ => h _)))

lemma sharp_eq {S : ScreenMetric} {z : Base} (hz : z ∈ tube S.T) {f : Event → ℝ}
    (hf : IsLinearMap ℝ f) {a : Event} (ha : Tan z.2 a) :
    -(a.1 * (sharp S z f).2.1 + a.2.1 * (sharp S z f).1) +
      S.q z (sharp S z f).2.2 ⬝ᵥ a.2.2 = f a := by
  have hl : IsLinearMap ℝ (fun v => f (horizontal v)) := by
    exact ⟨fun v w => by rw [horizontal_add,hf.map_add],
      fun c v => by rw [horizontal_smul,hf.map_smul]⟩
  simp only [sharp,invQ_pair hz _ ha,read_dot _ hl]
  conv_rhs => rw [decomp a]
  rw [hf.map_add,hf.map_add,hf.map_smul,hf.map_smul]
  simp only [smul_eq_mul]
  ring

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
