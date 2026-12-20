module

public import NullPenrose.Characteristic.MobiusLapse

/-!
# Ambient representatives of the terminal observables

Taking the round trace of the full second fundamental form defines
the conjugate null expansion without a choice of polar coordinates.
These representatives are continuous even at the two poles.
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

namespace Sky

variable {G : Geometry} (S : Sky G)

open Mobius

def II (x a b : V3) :=
  G.M.g (S.cut x) (fderiv ℝ S.normal x a) (S.V x b) +
    G.M.K (S.cut x) (S.V x a) (S.normal x) (S.V x b)

lemma V_add (x a b : V3) : S.V x (a+b) = S.V x a + S.V x b :=
  by simp [V,dotProduct_add]

lemma V_smul (x a : V3) (r : ℝ) : S.V x (r • a) = r • S.V x a :=
  by simp [V,dotProduct_smul]

lemma K_add (y a b c d : Event) :
    G.M.K y a b (c+d) = G.M.K y a b c + G.M.K y a b d :=
  (G.M.lowerForm y a b).map_add c d

lemma K_smul (y a b c : Event) (r : ℝ) :
    G.M.K y a b (r • c) = r * G.M.K y a b c :=
  (G.M.lowerForm y a b).map_smul r c

def shape (x : V3) : Endo :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => read (S.II x v)
    map_add' := by
      intro u v
      ext i
      simp only [read,II,Pi.add_apply,map_add,S.V_add,Tetrad.k_add,add_apply]
      ring
    map_smul' := by
      intro c v
      ext i
      simp only [read,II,Pi.smul_apply,map_smul,S.V_smul,Tetrad.k_smul,smul_apply,
        smul_eq_mul,RingHom.id_apply]
      ring
  }

lemma shape_pair (x a b : V3) : S.shape x a ⬝ᵥ b = S.II x a b := by
  refine read_dot (S.II x a) ?_ b
  constructor
  · intro u v
    simp only [II,S.V_add,map_add,K_add]
    ring
  · intro r v
    simp only [II,S.V_smul,map_smul,smul_eq_mul,K_smul]
    ring

lemma shape_normal (x a : V3) :
    S.shape x a ⬝ᵥ a = S.secondForm S.normal x a := S.shape_pair x a a

lemma II_cont (a b : V3) : Continuous (fun x => S.II x a b) := by
  have hd := G.M.smooth_d.continuous.comp S.cut_C6.continuous
  have hg := G.smooth.continuous.comp S.cut_C6.continuous
  have ha := (S.V_C1 a).continuous
  have hb := (S.V_C1 b).continuous
  have hn := S.normal_C1.continuous
  have hh := (S.normal_C1.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := a))
  exact ((hg.clm_apply hh).clm_apply hb).add
    (((((hd.clm_apply ha).clm_apply hn).clm_apply hb).add
      (((hd.clm_apply hn).clm_apply ha).clm_apply hb) |>.sub
        (((hd.clm_apply hb).clm_apply ha).clm_apply hn)).div_const 2)

lemma shape_cont : Continuous S.shape :=
  (show ContDiff ℝ 0 S.shape from contDiff_clm_apply_iff.mpr fun a =>
    contDiff_pi.mpr fun _ => contDiff_zero.mpr (S.II_cont a _)).continuous

def pressureAt (x : V3) := Screen.tr x (S.shape x) / S.R x ^ 2

def gaussAt (x : V3) := (1 - Δ (fun y => log (S.R y)) x) / S.R x ^ 2

def fluxAt (τ : ℝ) (x : V3) :=
  S.gaussAt x + (2 / S.R x) * S.pressureAt x / 2 + divA S.Z x / S.R x ^ 2 +
    τ * (S.Z x ⬝ᵥ S.Z x) / S.R x ^ 2

def aspectAt (τ ν : ℝ) (x : V3) := S.R x ^ 3 * (S.fluxAt τ x + ν)

lemma log_R : ContDiff ℝ 5 (fun x => log (S.R x)) :=
  S.R_C5.log (fun x => (S.R_pos x).ne')

lemma pressure_polar (θ φ : ℝ) :
    S.pressureAt (nVec θ φ) = S.expansion S.normal θ φ := by
  rw [pressureAt,Screen.tr_eq (frameS θ φ),S.shape_normal,S.shape_normal]
  rfl

lemma gauss_polar (θ φ : ℝ) :
    S.gaussAt (nVec θ φ) = S.curvature θ φ := by
  rw [S.curvature_eq,lapS_div (S.log_R.of_le (by norm_num)),divS_eq_divA]
  rfl

lemma flux_polar (τ θ φ : ℝ) :
    S.fluxAt τ (nVec θ φ) = S.flux τ θ φ := by
  dsimp only [fluxAt,flux]
  rw [S.gauss_polar,S.pressure_polar,S.outgoing_expansion,divS_eq_divA]

lemma aspect_polar (τ ν θ φ : ℝ) :
    S.aspectAt τ ν (nVec θ φ) = S.aspect τ ν θ φ := by
  rw [aspectAt,S.flux_polar]
  rfl

lemma pressureAt_cont : Continuous S.pressureAt :=
  (Screen.tr_smooth contDiff_id (contDiff_zero.mpr S.shape_cont)).continuous.div
    (S.R_C5.continuous.pow 2) (fun x => pow_ne_zero _ (S.R_pos x).ne')

lemma gaussAt_cont : Continuous S.gaussAt := by
  have hg : ContDiff ℝ 4 (tgrad (fun y => log (S.R y))) := tg_smooth S.log_R (by norm_num)
  have h : ContDiff ℝ 3 (Δ (fun y => log (S.R y))) :=
    Screen.tr_smooth contDiff_id (hg.fderiv_right (by norm_num))
  exact (continuous_const.sub h.continuous).div (S.R_C5.continuous.pow 2)
    (fun x => pow_ne_zero _ (S.R_pos x).ne')

lemma fluxAt_cont (τ : ℝ) : Continuous (S.fluxAt τ) := by
  have hr := S.R_C5.continuous
  have hn (x : V3) := (S.R_pos x).ne'
  have hd : Continuous (divA S.Z) :=
    (Screen.tr_smooth (k := 0) contDiff_id (S.Z_C1.fderiv_right (by norm_num))).continuous
  exact ((S.gaussAt_cont.add (((continuous_const.div hr hn).mul
    S.pressureAt_cont).div_const 2)).add
      (hd.div (hr.pow 2) (fun x => pow_ne_zero _ (hn x)))).add
        ((continuous_const.mul (S.Z_C1.continuous.dotProduct S.Z_C1.continuous)).div
          (hr.pow 2) (fun x => pow_ne_zero _ (hn x)))

lemma aspectAt_cont (τ ν : ℝ) : Continuous (S.aspectAt τ ν) :=
  (S.R_C5.continuous.pow 3).mul ((S.fluxAt_cont τ).add continuous_const)

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
