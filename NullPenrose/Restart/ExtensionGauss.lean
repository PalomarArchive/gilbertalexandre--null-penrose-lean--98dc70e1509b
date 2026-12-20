module

public import NullPenrose.Restart.ExtensionGaussCurrent
public import NullPenrose.Restart.ExtensionGaussPotential
public import NullPenrose.Restart.ExtensionWindow

/-!
# Electric constraint under a transverse potential correction

The change in the contracted current is the generator derivative of
the electric increment plus its product with the outgoing expansion.
The same increment defines compatible potentials on both stereographic
charts.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg

namespace ExtensionGauss

variable {a b : Coord → Coord} {φ ψ : Coord → ℝ} {p : Coord}
  {g : Coord → Mat} {Ω : Set Coord} {ν : ℝ}

open GaugeData (gamma)
open ExtensionMomentum

lemma connection_repair (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (hp : p 0 = 0) (G : Mat) (H : Index → Mat) (i j : Index) :
    connection G H (exterior (repair a φ) p) i j -
    connection G H (exterior a p) i j =
      -(gamma G⁻¹ H 0 i j * φ p) -
      (if j = 0 then gamma G⁻¹ H 1 i 1 * φ p else 0) +
      (if j = 1 then gamma G⁻¹ H 0 i 1 * φ p else 0) := by
  simp only [connection,field ha hφ hp,Fin.sum_univ_four]
  by_cases hj : j = 0
  · simp [hj]
    ring
  by_cases hk : j = 1
  · simp [hk]
    ring
  simp [hj,hk]
  ring

lemma zero_normal (F : Frame g Ω) (hp : p ∈ Ω) :
    gamma (g p)⁻¹ (pdM g p) 0 1 0 = 0 ∧ gamma (g p)⁻¹ (pdM g p) 1 1 1 = 0 := by
  have L := F.jet hp
  simp only [gamma,Matrix.of_apply,L.sum_u,L.sum_v,L.along_u 1 L.distinct.symm,
    L.along_v 1 L.distinct.symm,F.affine p hp]
  norm_num

lemma diagonal (g : Coord → Mat) (a : Coord → Coord) (p : Coord) :
    angular g a p 0 1 = 0 := by
  have halt (i j : Index) : exterior a p i j = -exterior a p j i := by simp [exterior]
  rw [angular,connection_null _ _ halt]
  simp [exterior,pd]

lemma electric_repair (F : Frame g Ω) (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (hp : p ∈ Ω) :
    angular g (repair a φ) p 1 0 = angular g a p 1 0 - pd 1 φ p := by
  have hz := zero_normal F hp
  have he := connection_repair ha hφ (F.axis p hp) (g p) (pdM g p) 1 0
  rw [hz.1,hz.2] at he
  rw [angular,angular,derivative_field ha hφ (F.axis p hp) (by decide),ite_eq_left rfl]
  simp at he
  linarith

lemma screen_repair (F : Frame g Ω) (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (hp : p ∈ Ω) {i j : Index} (hi : i ∈ screen 0 1) (hj : j ∈ screen 0 1) :
    angular g (repair a φ) p i j =
      angular g a p i j + φ p * form (pdM g p) 1 i j := by
  obtain ⟨hj₀,hj₁⟩ := mem_screen.mp hj
  have he := connection_repair ha hφ (F.axis p hp) (g p) (pdM g p) i j
  rw [(F.jet hp).normal_u hi hj,ite_eq_right hj₀,ite_eq_right hj₁] at he
  rw [angular,angular,derivative_field ha hφ (F.axis p hp) (mem_screen.mp hi).1,
    ite_eq_right hj₀]
  linarith

theorem current (F : Frame g Ω) (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (hp : p ∈ Ω) :
    current4 g (exterior (repair a φ)) p 1 =
      current4 g (exterior a) p 1 + (pd 1 φ p + theta g p * φ p) := by
  rw [current_expansion _ (F.block p hp),current_expansion _ (F.block p hp),
    diagonal,diagonal,electric_repair F ha hφ hp,
    trace_congr (fun _ hi _ hj => screen_repair F ha hφ hp hi hj),
    trace_add,trace_smul 0 1 (g p) _ (form (pdM g p) 1),trace_form,theta]
  ring


open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open Continuation

variable {i j : Bool} {O : Set ℝ} {G : MetricFamily} {A : PotentialFamily}
    {u : Bool → Coord → ℝ}

theorem pull (ha : a p = Rechart.pullOne (Φ i j) b p) (he : φ p = ψ (Φ i j p)) :
    repair a φ p = Rechart.pullOne (Φ i j) (repair b ψ) p := by
  ext k
  have ht := congrFun ha k
  simp only [Rechart.pullOne,mulVec,dotProduct,transpose_apply] at ht
  simp only [repair,Rechart.pullOne,mulVec,dotProduct,transpose_apply,ht,he,
    Continuation.axes.flip.param,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Continuation.axes.jac_row,ite_mul,
    one_mul,zero_mul]

theorem natural (ho : IsOpen O) (h : Natural 0 1 O G A) (he : OnOverlap O u) :
    Natural 0 1 O G (fun i => repair (A i) (u i)) := by
  intro i j p hp h₀ ht
  obtain ⟨hg,ha⟩ := h i j p hp h₀ ht
  refine ⟨hg,?_⟩
  filter_upwards [ha,(Stereo.domain_open i j).eventually_mem hp,
    (ho.preimage (continuous_apply (1:Index))).eventually_mem ht] with y hy hz hw
  exact pull hy (he hz hw)

theorem original_jet (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) (hp : p 0 = 0)
    (hz : φ p = 0) : pdA (repair a φ) p = pdA a p := by
  ext i j
  simp [derivative ha hφ hp,hz]

end ExtensionGauss

end NullPenrose.ShearedFit.RN.Pulse.Development
