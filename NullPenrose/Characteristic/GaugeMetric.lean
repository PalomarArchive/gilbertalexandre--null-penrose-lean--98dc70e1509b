module

public import NullPenrose.Characteristic.GaugeRaw

/-!
# Induced metric and generator derivative

The same ambient bilinear form supplies both the two-metric and its
generator derivative in the relabeled coordinates.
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

def induced (P : V3 → Event) (hP : IsLinearMap ℝ P) (F : Form) : Endo :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => read (fun u => F (P u) (P v))
    map_add' := by intro u v; ext i; simp [read,hP.map_add]
    map_smul' := by intro c v; ext i; simp [read,hP.map_smul]
  }

lemma induced_pair (P : V3 → Event) (hP : IsLinearMap ℝ P) (F : Form) (u v : V3) :
    induced P hP F v ⬝ᵥ u = F (P u) (P v) := by
  refine read_dot (fun w => F (P w) (P v)) ?_ u
  exact ⟨fun x y => by simp [hP.map_add],fun c x => by simp [hP.map_smul]⟩

lemma induced_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : WithTop ℕ∞} (P : X → V3 → Event) (hP : ∀ x, IsLinearMap ℝ (P x))
    (hp : ∀ v, ContDiff ℝ k (fun x => P x v)) {F : X → Form} (hF : ContDiff ℝ k F) :
    ContDiff ℝ k (fun x => induced (P x) (hP x) (F x)) :=
  contDiff_clm_apply_iff.mpr fun v => contDiff_pi.mpr fun _ =>
    (hF.clm_apply (hp _)).clm_apply (hp v)

namespace Sky

variable {G : Geometry} (S : Sky G)

lemma A_linear (x : V3) : IsLinearMap ℝ (S.A x) :=
  ⟨S.A_add x,fun c v => S.A_smul x v c⟩

def q (z : Base) := induced (S.A z.2) (S.A_linear z.2) (G.M.g (S.point z))

def rate (z : Base) := induced (S.A z.2) (S.A_linear z.2) (fderiv ℝ G.M.g (S.point z) ell)

lemma q_C5 : ContDiff ℝ 5 S.q :=
  induced_smooth (fun z : Base => S.A z.2) (fun _ => S.A_linear _)
    (fun v => (S.A_C5 v).comp contDiff_snd) ((G.smooth.comp S.point_C6).of_le (by norm_num))

lemma rate_C5 : ContDiff ℝ 5 S.rate :=
  induced_smooth (fun z : Base => S.A z.2) (fun _ => S.A_linear _)
    (fun v => (S.A_C5 v).comp contDiff_snd)
    (((G.smooth.fderiv_right (by norm_num)).comp (S.point_C6.of_le
      (by norm_num))).clm_apply contDiff_const)

lemma q_pair (z : Base) (u v : V3) :
    S.q z v ⬝ᵥ u = G.M.g (S.point z) (S.A z.2 u) (S.A z.2 v) := induced_pair ..

lemma rate_pair (z : Base) (u v : V3) :
    S.rate z v ⬝ᵥ u = G.M.d (S.point z) ell (S.A z.2 u) (S.A z.2 v) := induced_pair ..

lemma radial_q_pair (z : Base) (u v : V3) :
    radial S.q z v ⬝ᵥ u = G.M.d (S.point z) ell (S.A z.2 u) (S.A z.2 v) := by
  rcases z with ⟨s,x⟩
  have h := hasDerivAt_dot ((radial_deriv (S.q_C5.differentiable (by norm_num) (s,x))).clm_apply
    (hasDerivAt_const s v)) (hasDerivAt_const s u)
  have hp : HasDerivAt (fun t => S.point (t,x)) ell s :=
    (hasDerivAt_id' s).prodMk ((hasDerivAt_const s (0:ℝ)).prodMk (hasDerivAt_const s (S.φ x)))
  have hd := (G.M.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hp
  have he := (hd.clm_apply (hasDerivAt_const s (S.A x u))).clm_apply
    (hasDerivAt_const s (S.A x v))
  exact (h.congr_deriv (by simp)).unique ((he.congr_deriv (by simp [Raw.d])).congr_of_eventuallyEq
    (Eventually.of_forall fun t => S.q_pair (t,x) u v))

lemma radial_q : radial S.q = S.rate := by
  funext z
  ext v i
  have h := (S.radial_q_pair z (Pi.single i 1) v).trans (S.rate_pair z _ _).symm
  simpa using h

lemma q_pos {z : Base} (hz : z ∈ tube S.T) {v : V3} (hv : v ⬝ᵥ z.2 = 0) (hne : v ≠ 0) :
    0 < S.q z v ⬝ᵥ v := by
  rw [S.q_pair]
  exact G.spacelike (S.old z) ⟨S.sky hz.1,hz.2⟩ _ (S.angular_tan hz.1 hv)
    (S.A_ne hz.1 hv hne)

lemma q_symm (z : Base) (u v : V3) : S.q z v ⬝ᵥ u = S.q z u ⬝ᵥ v := by
  rw [S.q_pair,S.q_pair,G.M.symm]

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
