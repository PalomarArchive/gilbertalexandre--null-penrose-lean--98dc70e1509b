module

public import NullPenrose.Characteristic.MaxwellContractions

/-!
# The dual causal cone in a null tetrad

The directional energy condition is equivalent to nonnegative null
entries and one sharp quadratic bound for the two screen entries.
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

open NullPenrose.ShearedFit.Horizon.Gaussian.Affine (Future)

namespace Tetrad

def components (T : Tetrad) (f : Event → ℝ) : V3 := ![f T.u,f T.v,0]

lemma norm_components (T : Tetrad) (f : Event → ℝ) :
    T.components f ⬝ᵥ T.components f = f T.u ^ 2 + f T.v ^ 2 := by
  simp [components,dotProduct,Fin.sum_univ_three,sq]

lemma einstein_last (T : Tetrad) (M : Raw) (y : Event) (ν : ℝ) (a : Event) :
    IsLinearMap ℝ (T.einstein M ν y a) := by
  have h := T.ricci_last M y a
  constructor
  · intro u v
    rw [einstein,einstein,einstein,h.map_add,map_add]
    ring
  · intro r u
    rw [einstein,einstein,h.map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring

namespace Valid

variable {M : Raw} {T : Tetrad} {y : Event} (h : T.Valid M y)

include h

lemma cone_suffices {f : Event → ℝ} (hf : IsLinearMap ℝ f)
    (hl : 0 ≤ f T.l) (hn : 0 ≤ f T.n) (hu : f T.u ^ 2 + f T.v ^ 2 ≤ 2 * f T.l * f T.n)
    {a : Event} (ha : Future T M y a) : 0 ≤ f a := by
  have hv := h.contract_pair a a
  have hp := h.contract ha.1 hf
  rw [Tetrad.contract,M.symm _ a T.l,M.symm _ a T.n] at hv hp
  have hu' : T.components f ⬝ᵥ T.components f ≤ 4 * (f T.l / 2) * f T.n := by
    rw [norm_components]
    linarith only [hu]
  have hw : T.components (M.g y a) ⬝ᵥ T.components (M.g y a) ≤
      2 * (-M.g y T.n a) * (-M.g y T.l a) := by
    rw [norm_components]
    linarith only [hv,ha.2.2.2]
  have hh := causal_pair (by positivity) hn hu' (neg_nonneg.mpr ha.2.2.1)
    (neg_nonneg.mpr ha.2.1) hw
  simp [components,dotProduct,Fin.sum_univ_three] at hh
  linarith only [hp,hh]

def nullTest (T : Tetrad) (f : Event → ℝ) (t : ℝ) :=
  ((f T.u ^ 2 + f T.v ^ 2) / 2) • T.l + (t^2) • T.n -
    (t * f T.u) • T.u - (t * f T.v) • T.v

lemma test_future (f : Event → ℝ) (t : ℝ) : Future T M y (nullTest T f t) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hl := h.hl
    have hn := h.hn
    have hu := h.hu
    have hv := h.hv
    unfold Tan at *
    simp only [nullTest,Prod.snd_sub,Prod.snd_add,Prod.smul_snd,sub_dotProduct,
      add_dotProduct,smul_dotProduct,hl,hn,hu,hv,smul_zero,add_zero,sub_zero]
  · simp only [nullTest,map_sub,map_add,map_smul,smul_eq_mul,h.ll,h.ln,h.lu,h.lv]
    nlinarith [sq_nonneg t]
  · simp only [nullTest,map_sub,map_add,map_smul,smul_eq_mul,h.nl,h.nn,h.nu,h.nv]
    nlinarith [sq_nonneg (f T.u),sq_nonneg (f T.v)]
  · apply le_of_eq
    simp only [nullTest,map_sub,map_add,map_smul,smul_apply,sub_apply,add_apply,smul_eq_mul,
      h.ll,h.ln,h.lu,h.lv,h.nl,h.nn,h.nu,h.nv,h.ul,h.un,h.uu,h.uv,h.vl,h.vn,h.vu,h.vv]
    ring

theorem cone_iff {f : Event → ℝ} (hf : IsLinearMap ℝ f) :
    (∀ a, Future T M y a → 0 ≤ f a) ↔
      0 ≤ f T.l ∧ 0 ≤ f T.n ∧ f T.u ^ 2 + f T.v ^ 2 ≤ 2 * f T.l * f T.n := by
  refine ⟨fun hp => ?_,fun h₀ _ a => h.cone_suffices hf h₀.1 h₀.2.1 h₀.2.2 a⟩
  have hl := hp T.l ⟨h.hl,h.ll.le,h.nl.trans_le (by norm_num),h.ll.le⟩
  have hn := hp T.n ⟨h.hn,h.ln.trans_le (by norm_num),h.nn.le,h.nn.le⟩
  refine ⟨hl,hn,?_⟩
  rw [show 2 * f T.l = 4 * (f T.l/2) by ring]
  apply quadratic_test (by positivity) (by positivity)
  intro t
  have hh := hp _ (h.test_future f t)
  simp only [nullTest,hf.map_sub,hf.map_add,hf.map_smul,smul_eq_mul] at hh
  linarith only [hh]

end Valid

end Tetrad

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
