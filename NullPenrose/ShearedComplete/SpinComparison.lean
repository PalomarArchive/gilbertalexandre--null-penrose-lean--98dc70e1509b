module

public import NullPenrose.ShearedComplete.ScreenRotation

/-!
# Comparing the angular connections

The parallel and square-root coframes of a positive metric differ by an
explicit rotation. The curvature densities agree on the interior of the sheet.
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


namespace Angular

lemma project_flux {C : Base → Endo} (hC : ContDiff ℝ 2 C)
    (ω : ℝ × ℝ) (s q : ℝ) :
    let x := nVec ω.1 ω.2
    project (axes ω) (Screen.flux x (C (s,x)) q (Screen.columns C (s,x))) =
      (1 / q) • (skyBlock C ω s *ᵥ L (Momentum.jet (axes ω) x (fun y => C (s,y)))) := by
  dsimp only
  rw [Screen.flux, project_smul,project_tangent (axes_frame ω),block_apply
    (axes_frame ω) _ (tproj_tangent (nVec_dot_self _ _) _),project_tangent (axes_frame ω)]
  exact congrArg (fun d => (1/q) • (skyBlock C ω s *ᵥ d))
    (funext fun i => Screen.columns_jet hC s (axes_frame ω) i)

lemma project_ext {x v w : V3} {U : Fin 2 → V3} (F : Frame (U 0) (U 1) x)
    (hv : v ⬝ᵥ x = 0) (hw : w ⬝ᵥ x = 0) (h : project U v = project U w) : v = w := by
  have h0 : v ⬝ᵥ U 0 = w ⬝ᵥ U 0 := congrFun h 0
  have h1 : v ⬝ᵥ U 1 = w ⬝ᵥ U 1 := congrFun h 1
  rw [F.decomp v, h0, h1, hv, ← hw, ← F.decomp w]

end Angular

namespace ScreenMetric

open Angular

variable (S : ScreenMetric)

def rootAdj (z : Base) := Tensor.adjugate z.2 (S.root z)

def rootFlux (z : Base) : V3 :=
  Screen.flux z.2 (S.rootAdj z) (S.volume z) (Screen.columns S.rootAdj z)

lemma rootAdj_C2 : ContDiff ℝ 2 S.rootAdj :=
  smooth_adjugate contDiff_snd (S.root_C4.of_le (by norm_num))

lemma rootFlux_C1 : ContDiff ℝ 1 S.rootFlux :=
  Screen.flux_smooth contDiff_snd (S.rootAdj_C2.of_le (by norm_num))
    (S.volume_C4.of_le (by norm_num)) (fun _ => (S.volume_pos _).ne')
    (Screen.columns_smooth S.rootAdj_C2)

variable (ω : ℝ × ℝ)

lemma rootAdj_block (s : ℝ) :
    skyBlock S.rootAdj ω s = adj (skyBlock S.root ω s) := block_adjugate (axes_frame ω) _

lemma root_jet (s : ℝ) :
    Momentum.jet (axes ω) (nVec ω.1 ω.2) (fun y => S.rootAdj (s,y)) = angularJet S.root ω s := by
  have hq : ContDiff ℝ 1 S.root := S.root_C4.of_le (by norm_num)
  have hc : ContDiff ℝ 1 S.rootAdj := S.rootAdj_C2.of_le (by norm_num)
  have he := congr_cap (T := fun _ => s+1) (ω := ω) hc (cofactor_smooth hq)
    continuous_const (fun p _ => (S.rootAdj_block p s).trans (cofactor_block S.root p s).symm)
    (lt_add_one s)
  funext i
  have hh := congrFun he i
  rw [jet_raw hc ω s (split_restrict (nVec_dot_self _ _) _),cofactor_jet hq] at hh
  exact (congrArg adj hh).trans (adj_adj _)

lemma polarVolume (h : S.NullConvergence) {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (S.coframe h).polar.q (s,nVec ω.1 ω.2) = S.volume (s,nVec ω.1 ω.2) :=
  ((S.coframe h).polar.q_eq ω hs).trans (S.polar_radius h ω hs)

lemma polarFlux (h : S.NullConvergence) {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    let x := nVec ω.1 ω.2
    (S.coframe h).polar.fittedOptics.H (s,x) =
      S.rootFlux (s,x) + x ⨯₃ grad (fun y => S.angle (s,y)) x := by
  dsimp only
  have hx := nVec_dot_self ω.1 ω.2
  refine project_ext (axes_frame ω) (Screen.flux_tan hx _ _ _) ?_ ?_
  · rw [add_dotProduct,rootFlux,Screen.flux_tan hx,dotProduct_comm _ (nVec ω.1 ω.2),
      dot_self_cross,add_zero]
  let P := (S.coframe h).polar
  let z := (s,nVec ω.1 ω.2)
  change project (axes ω) (Screen.flux z.2 (P.C z) (P.q z) (Screen.columns P.C z)) = _
  rw [project_flux P.C_C2 ω s,project_add,rootFlux,project_flux S.rootAdj_C2 ω s,
    S.root_jet, S.rootAdj_block,cross_components]
  change (1 / P.q z) • (skyBlock P.C ω s *ᵥ L (P.d ω s)) = _
  rw [FiniteCoframe.polar_jet, FiniteCoframe.C_block, S.polarVolume ω h hs]
  change (1 / S.volume z) • (adj (skyBlock S.Q ω s) *ᵥ L (angularJet S.Q ω s)) = _
  rw [S.Q_block,parallel_jet,turned_flux,S.root_volume ω hs,smul_add,smul_smul,
    one_div,inv_mul_cancel₀ (S.volume_pos _).ne',one_smul]
  rfl


lemma polar_flux_C1 (P : Polar) : ContDiff ℝ 1 P.fittedOptics.H :=
  Screen.flux_smooth contDiff_snd (P.C_C2.of_le (by norm_num))
    (P.q_C2.of_le (by norm_num)) (fun _ => (P.q_pos _).ne')
    (Screen.columns_smooth P.C_C2)

lemma polar_div (h : S.NullConvergence) (s θ φ : ℝ)
    (hs : s ∈ Ico 0 (S.T (nVec θ φ))) :
    jdiv (S.coframe h).polar.fittedOptics.H s θ φ = jdiv S.rootFlux s θ φ := by
  let f := fun y => S.angle (s,y)
  have hf : ContDiff ℝ 2 f := contDiff_slice (S.angle_C3.of_le (by norm_num)) s
  have hB : ContDiff ℝ 1 (fun x => x ⨯₃ grad f x) :=
    contDiff_cross_field (k := 1) (contDiff_grad hf)
  have hH := polar_flux_C1 (S.coframe h).polar
  have he : ∀ θ φ, s < S.T (nVec θ φ) → (S.coframe h).polar.fittedOptics.H (s,nVec θ φ) =
      S.rootFlux (s,nVec θ φ) + nVec θ φ ⨯₃ grad f (nVec θ φ) :=
    fun a b hb => S.polarFlux (a,b) h ⟨hs.1,hb.le⟩
  have hd := divS_cap (contDiff_slice hH s) ((contDiff_slice S.rootFlux_C1 s).add hB)
    S.time.continuous he hs.2
  rw [divS_add (contDiff_slice S.rootFlux_C1 s) hB,divergence_spin hf,add_zero] at hd
  simp only [divS,fderiv_slice (hH.differentiable one_ne_zero _),
    fderiv_slice (S.rootFlux_C1.differentiable one_ne_zero _)] at hd
  exact hd

end ScreenMetric
end
end NullPenrose.ShearedFit
