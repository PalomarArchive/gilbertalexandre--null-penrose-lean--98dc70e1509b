module

public import NullPenrose.Restart.ExtensionMomentumFrame

/-!
# Independence of the electric constraint from transverse metric derivatives

The two appearances of the transverse jet, in the normal and angular
connection contractions, cancel by antisymmetry. Consequently a change
of transverse metric derivatives preserves the Maxwell constraint.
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

variable {G N : Mat} {H K : Index → Mat}

def tangential (H : Index → Mat) (k : Index) : Mat :=
  if k = 0 then 0 else H k

def raised (G N : Mat) (m j : Index) := ∑ l, G⁻¹ m l * N l j

lemma gamma_difference (L : NullBlock 0 1 G) (H : Index → Mat) (m i j : Index) :
    gamma G⁻¹ H m i j - gamma G⁻¹ (tangential H) m i j =
      ((if i = 0 then raised G (H 0) m j else 0) +
       (if j = 0 then raised G (H 0) m i else 0) +
       if m = 1 then H 0 i j else 0) / 2 := by
  have ht (k r s : Index) : H k r s - tangential H k r s =
      if k = 0 then H 0 r s else 0 := by
    by_cases h : k = 0 <;> simp [tangential,h]
  simp only [gamma,Matrix.of_apply,← sub_div,← Finset.sum_sub_distrib]
  have hs : (∑ l, G⁻¹ m l * (H i l j + H j l i - H l i j) -
      ∑ l, G⁻¹ m l * (tangential H i l j + tangential H j l i - tangential H l i j)) =
      (∑ l, G⁻¹ m l * ((H i l j - tangential H i l j) +
        (H j l i - tangential H j l i) - (H l i j - tangential H l i j))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_sub_distrib,hs]
  simp only [ht,mul_sub,mul_add,mul_ite,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [L.symm.inv.apply 0 m,L.inv_u]
  by_cases hm : m = 1 <;> simp [raised,hm]

def connection (G : Mat) (H : Index → Mat) (F : Mat) (i j : Index) :=
  ∑ m, (gamma G⁻¹ H m i j * F m 1 + gamma G⁻¹ H m i 1 * F j m)

lemma connection_null (G : Mat) (H : Index → Mat) {F : Mat}
    (h : ∀ i j, F i j = - F j i) :
    connection G H F 0 1 = 0 := by
  exact Finset.sum_eq_zero fun k _ => by rw [h k 1]; ring

lemma connection_difference (L : NullBlock 0 1 G) (H : Index → Mat) {F : Mat}
    (h : F 1 1 = 0) {i : Index} (hi : i ≠ 0) (j : Index) :
    connection G H F i j - connection G (tangential H) F i j =
      ((if j = 0 then ∑ m, raised G (H 0) m i * F m 1 else 0) + H 0 i 1 * F j 1) / 2 := by
  rw [connection,connection,← Finset.sum_sub_distrib]
  have e (m : Index) :
      gamma G⁻¹ H m i j * F m 1 + gamma G⁻¹ H m i 1 * F j m -
      (gamma G⁻¹ (tangential H) m i j * F m 1 + gamma G⁻¹ (tangential H) m i 1 * F j m) =
      (gamma G⁻¹ H m i j - gamma G⁻¹ (tangential H) m i j) * F m 1 +
      (gamma G⁻¹ H m i 1 - gamma G⁻¹ (tangential H) m i 1) * F j m := by ring
  simp only [e,gamma_difference L,ite_eq_right hi,show (1:Index) ≠ 0 by decide,ite_false,
    zero_add,div_mul_eq_mul_div,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    ← Finset.sum_div,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,h,mul_zero,add_zero,add_div,zero_div]

lemma connection_normal (L : NullBlock 0 1 G) (H : Index → Mat) {F : Mat}
    (h : F 1 1 = 0) :
    connection G H F 1 0 - connection G (tangential H) F 1 0 =
      angularTrace 0 1 G (fun i j => H 0 i 1 * F j 1) / 2 := by
  rw [connection_difference L H h (by decide),ite_eq_left rfl,
    GaugeData.Leg.split L.distinct]
  have hu : raised G (H 0) 0 1 = -H 0 1 1 := L.sum_u _
  have ht : (∑ m ∈ screen 0 1, raised G (H 0) m 1 * F m 1) =
      angularTrace 0 1 G (fun i j => H 0 i 1 * F j 1) := by
    rw [← L.trace_symm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [raised,L.sum_screen hm,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hu,ht,h]
  ring

lemma connection_trace (L : NullBlock 0 1 G) (H : Index → Mat) {F : Mat}
    (h : F 1 1 = 0) :
    angularTrace 0 1 G (connection G H F) - angularTrace 0 1 G (connection G (tangential H) F) =
      angularTrace 0 1 G (fun i j => H 0 i 1 * F j 1) / 2 := by
  rw [← trace_sub]
  have he (i : Index) (hi : i ∈ screen 0 1) (j : Index) (hj : j ∈ screen 0 1) :
      connection G H F i j - connection G (tangential H) F i j =
        (1/2) * (H 0 i 1 * F j 1) := by
    rw [connection_difference L H h (mem_screen.mp hi).1,
      ite_eq_right (mem_screen.mp hj).1]
    ring
  rw [trace_congr he,trace_smul 0 1 G _ (fun i j => H 0 i 1 * F j 1)]
  ring

def angular (g : Coord → Mat) (a : Coord → Coord) (p : Coord) (i j : Index) :=
  pd i (fun z => exterior a z j 1) p - connection (g p) (pdM g p) (exterior a p) i j

lemma current_expansion (a : Coord → Coord) (L : NullBlock 0 1 (g p)) :
    current4 g (exterior a) p 1 =
      -angular g a p 0 1 - angular g a p 1 0 + angularTrace 0 1 (g p) (angular g a p) :=
  L.contract (angular g a p)

theorem current_tangential (a : Coord → Coord) (L : NullBlock 0 1 (g p)) :
    current4 g (exterior a) p 1 =
      -(pd 0 (fun z => exterior a z 1 1) p) -
        (pd 1 (fun z => exterior a z 0 1) p -
          connection (g p) (tangential (pdM g p)) (exterior a p) 1 0) +
      (angularTrace 0 1 (g p) (fun i j => pd i (fun z => exterior a z j 1) p) -
        angularTrace 0 1 (g p) (connection (g p) (tangential (pdM g p)) (exterior a p))) := by
  have halt (i j : Index) : exterior a p i j = -exterior a p j i := by
    simp [exterior]
  have h : exterior a p 1 1 = 0 := sub_self _
  rw [current_expansion a L]
  unfold angular
  rw [connection_null _ _ halt,trace_sub]
  linarith only [connection_normal L (pdM g p) h, connection_trace L (pdM g p) h]

theorem invariant {g' : Coord → Mat} (F : Frame g Ω) (F' : Frame g' Ω) (he : EqOn g g' Ω)
    (a : Coord → Coord) (hp : p ∈ Ω) :
    current4 g (exterior a) p 1 = current4 g' (exterior a) p 1 := by
  have hd : tangential (pdM g p) = tangential (pdM g' p) := by
    funext k
    by_cases hk : k = 0
    · simp [tangential,hk]
    rw [tangential,tangential,ite_eq_right hk,ite_eq_right hk]
    ext i j
    exact (F.through p hp).partial hk (F.smooth i j) (F'.smooth i j)
      (fun _ hz => congrFun (congrFun (he hz) i) j) hp
  rw [current_tangential a (F.block p hp),current_tangential a (F'.block p hp),hd,he hp]

end ExtensionGauss

end NullPenrose.ShearedFit.RN.Pulse.Development
