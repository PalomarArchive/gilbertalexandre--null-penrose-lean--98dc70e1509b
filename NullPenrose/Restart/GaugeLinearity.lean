module

public import NullPenrose.Restart.GaugeSystem

/-!
# Linearity of the lower order gauge coupling
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart (Index Mat)
open Matrix Set Filter Topology Function Finset
open NullPenrose.Curvature
namespace Gauge
open scoped ContDiff


variable {g F : Coord → Mat} {p : Coord}

def response (g F : Coord → Mat) (p : Coord) (x : Errors) : Coord :=
  fun i => RHS g F p i x.1 x.2.1 x.2.2

lemma response_add (g F : Coord → Mat) (p : Coord) (x y : Errors) :
    response g F p (x+y) = response g F p x + response g F p y := by
  funext j
  simp only [response,RHS,minor,lower,cov,Prod.fst_add,Prod.snd_add,Pi.add_apply,
    mul_add,mul_sub,add_mul,sum_add_distrib,sum_sub_distrib]
  ring

lemma response_smul (g F : Coord → Mat) (p : Coord) (x : Errors) (r : ℝ) :
    response g F p (r • x) = r • response g F p x := by
  funext j
  simp only [response,RHS,minor,lower,cov,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul,mul_add,mul_sub,Finset.mul_sum,mul_assoc,mul_left_comm r]

def coupling (g F : Coord → Mat) (p : Coord) : Errors →L[ℝ] Coord :=
  LinearMap.toContinuousLinearMap
    (show Errors →ₗ[ℝ] Coord from {
      toFun := response g F p
      map_add' := response_add g F p
      map_smul' := fun r x => response_smul g F p x r
    })

theorem coupling_apply (g F : Coord → Mat) (p : Coord) (x : Errors) (j : Index) :
    coupling g F p x j = RHS g F p j x.1 x.2.1 x.2.2 := rfl

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
