module

public import NullPenrose.Characteristic.CoordinateExpansion
public import NullPenrose.Uniformization.ComponentUniformization

/-!
# Relabeling by the inverse uniformizing diffeomorphism

The uniformization theorem parametrizes the round metric by the
original labels. A finite characteristic construction needs the
opposite direction. Differentiating the inverse relation along
tangent curves converts the metric identity.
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

open NullPenrose.Uniformization (Exponent Classic)

structure Relabel where
  Φ : Sph ≃ₜ Sph
  F : V3 → V3
  φ : V3 → V3
  hF : ∀ x, DifferentiableAt ℝ F (pt x)
  hφ : ContDiff ℝ 6 φ
  forward : ∀ x, pt (Φ x) = F (pt x)
  inverse : ∀ x, pt (Φ.symm x) = φ (pt x)

namespace Relabel

variable (U : Relabel)

lemma unit {x : V3} (hx : x ∈ S2) : ∃ p : Sph, pt p = x :=
  NullPenrose.Uniformization.Sky.point_of_unit hx

lemma left {x : V3} (hx : x ∈ S2) : U.F (U.φ x) = x := by
  obtain ⟨p,rfl⟩ := unit hx
  rw [← U.inverse,← U.forward,U.Φ.apply_symm_apply]

lemma bij : BijOn U.φ S2 S2 := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,rfl⟩ := unit hx
    rw [← U.inverse]
    exact pt_mem_S2 _
  · intro x hx y hy he
    exact (U.left hx).symm.trans ((congrArg U.F he).trans (U.left hy))
  · intro x hx
    obtain ⟨p,rfl⟩ := unit hx
    exact ⟨pt (U.Φ p),pt_mem_S2 _,by rw [← U.inverse,U.Φ.symm_apply_apply]⟩

lemma derivative {x v : V3} (hx : x ∈ S2) (hv : v ⬝ᵥ x = 0) :
    fderiv ℝ U.F (U.φ x) (fderiv ℝ U.φ x v) = v := by
  obtain ⟨p,hp⟩ := unit (U.bij.mapsTo hx)
  have h : DifferentiableAt ℝ U.F (U.φ x) := hp ▸ U.hF p
  obtain ⟨f,hf,hd,hs⟩ := sphere_deriv hx hv
  have h₁ := (U.hφ.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hf.symm
  have h₂ := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₁ (by rw [Function.comp_apply,hf])
  exact h₂.unique (hd.congr_of_eventuallyEq (hs.mono fun _ ht => U.left ht))

end Relabel

namespace Geometry

variable (G : Geometry)

def terminal (x : V3) := induced horizontal ⟨horizontal_add,fun r v => horizontal_smul v r⟩
  (G.M.g (atH (G.T x,x)))

lemma terminal_C6 : ContDiff ℝ 6 G.terminal :=
  induced_smooth (fun _ => horizontal)
    (fun _ => ⟨horizontal_add,fun r v => horizontal_smul v r⟩)
    (fun _ => contDiff_const) (G.smooth.comp (atH_smooth.comp (G.cut.prodMk contDiff_id)))

lemma terminal_eq (x v u : V3) :
    G.terminal x v ⬝ᵥ u = G.M.g (atH (G.T x,x)) (horizontal u) (horizontal v) :=
  induced_pair ..

lemma terminal_symm (x v u : V3) : G.terminal x v ⬝ᵥ u = G.terminal x u ⬝ᵥ v := by
  rw [G.terminal_eq,G.terminal_eq,G.M.symm]

lemma terminal_normal (x : V3) (hx : x ∈ S2) : G.terminal x x = 0 := by
  ext i
  have hh := (G.terminal_eq x x (Pi.single i 1)).trans ((G.M.symm ..).trans
    (G.M.normal (atH (G.T x,x)) hx _))
  simpa using hh

def skyOf (U : Relabel) (a : Sph → ℝ)
    (h : ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
      G.terminal (pt x) u ⬝ᵥ v = Real.exp (2 * a x) *
        (fderiv ℝ U.F (pt x) u ⬝ᵥ fderiv ℝ U.F (pt x) v)) : Sky G where
  φ := U.φ
  smooth := U.hφ
  bij := U.bij
  conformal x hx := by
    obtain ⟨p,hp⟩ := Relabel.unit (U.bij.mapsTo hx)
    refine ⟨Real.exp (a p),Real.exp_pos _,?_⟩
    intro u v hu hv
    have ht {w : V3} (hw : w ⬝ᵥ x = 0) : pt p ⬝ᵥ fderiv ℝ U.φ x w = 0 := by
      rw [hp,dotProduct_comm]
      exact map_tangent (U.hφ.of_le (by norm_num)) U.bij.mapsTo hx hw
    have he := h p _ _ (ht hv) (ht hu)
    rw [hp,U.derivative hx hv,U.derivative hx hu,G.terminal_eq,dotProduct_comm v u,
      two_mul,Real.exp_add,← pow_two] at he
    exact he

def Close (α : Exponent) (r : ℝ) :=
  NullPenrose.Uniformization.Sky.close (Classic α 5) r (fun x => G.terminal (pt x))

theorem near_round (α : Exponent) : ∃ ε > 0, ∀ G : Geometry, ∀ r : ℝ,
    0 ≤ r → r < ε → G.Close α r → Nonempty (Sky G) := by
  obtain ⟨ε,hε,C,_,δ,_,h⟩ := NullPenrose.Uniformization.Sky.lemma13_classical α 5
  refine ⟨ε,hε,?_⟩
  intro G r hr hsmall hclose
  obtain ⟨a,Y,hfit,_,hF,⟨Φ,φ,hφ,hf,hi⟩,_⟩ :=
    h r hr hsmall (fun x => G.terminal (pt x)) (fun x => G.terminal_normal _ (pt_mem_S2 x))
      (fun _ _ _ => G.terminal_symm ..) hclose
  let U : Relabel := ⟨Φ,_,φ,fun x => (hF x).differentiableAt (by norm_num),hφ,hf,hi⟩
  exact ⟨G.skyOf U a hfit.2.2.2.2.2⟩

end Geometry

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
