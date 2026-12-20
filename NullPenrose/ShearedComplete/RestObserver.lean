module

public import NullPenrose.ShearedComplete.RestOptics

/-!
# Pulling the radial observer back to the original sphere

The Lorentz factor rescales the affine parameter, delay and initial
radius together. Pullback of the connection includes the change in
the generator normalization and the new level cuts.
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
open Polar FiniteInequality


namespace Physical

variable (S : Physical)

/-- Equality conditions on the original, possibly moving, affine levels. -/
structure Rest (O : Observer) : Prop where
  saturation : S.Saturated
  delay : ∀ x ∈ S2, O.f x * S.u x = S.aC
  pressure : ∀ x ∈ S2, S.p x = 0
  connection : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x),
    tproj x (S.W s x) = (S.u x / (s+S.u x)) • O.b x
  energy : ∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), S.e s x = 0

theorem radial_on_sphere :
    S.Radial ↔ S.Saturated ∧ (∀ x ∈ S2, S.u x = S.aC) ∧ (∀ x ∈ S2, S.p x = 0) ∧
      (∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), tproj x (S.W s x) = 0) ∧
      (∀ x ∈ S2, ∀ s ∈ Icc 0 (S.T x), S.e s x = 0) := by
  constructor
  · intro h
    refine ⟨?_,?_,h.pressure,?_,?_⟩
    · intro x hx
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      rw [S.q_eq (θ,φ) ⟨le_rfl,(S.X (θ,φ)).hT.le⟩,h.saturation,S.radius]
    · intro x hx
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      exact (S.radius (θ,φ)).symm.trans (h.delay _)
    · intro x hx s hs
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      exact h.connection_tan (θ,φ) (by rw [S.graph]; exact hs)
    · intro x hx s hs
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      exact h.energy (θ,φ) s (by rw [S.graph]; exact hs)
  · rintro ⟨hs,hu,hp,hw,he⟩
    have hd (ω : ℝ × ℝ) : (S.X ω).u = S.aC :=
      (S.radius ω).trans (hu _ (nVec_dot_self _ _))
    refine ⟨hd,fun ω => (hs.initial ω).trans (hd ω),hp,?_,?_⟩
    · intro ω s ht
      rw [S.graph] at ht
      change project (axes ω) (S.W s (nVec ω.1 ω.2)) = 0
      rw [← project_tangent (axes_frame ω),hw _ (nVec_dot_self _ _) s ht]
      ext i
      simp [project]
    · intro ω s ht
      rw [S.graph] at ht
      exact he _ (nVec_dot_self _ _) _ ht

end Physical

namespace Observer

variable (O : Observer) (S : Physical) {x : V3} (hx : x ∈ S2)
include hx

lemma initial_area_y :
    (O.physical S).q (0,O.y x) = O.f x ^ 2 * S.q (0,x) := by
  obtain ⟨θ,φ,η⟩ := SphereGreenOperator.exists_nVec_eq (O.yp hx)
  have hy : n (θ,φ) = O.y x := η
  have he := O.area_density S (θ,φ) ⟨le_rfl,((O.physical S).X (θ,φ)).hT.le⟩
  rw [factor,← O.x_eq,hy,O.xy hx,zero_div] at he
  exact he

lemma time_y : (O.physical S).T (O.y x) = O.f x * S.T x := O.scale_y hx S.T

lemma delay_y : (O.physical S).u (O.y x) = O.f x * S.u x := O.scale_y hx S.u

lemma pressure_y : (O.physical S).p (O.y x) = O.f x * S.p x := O.scale_y hx S.p

lemma forward_back (s : ℝ) :
    O.back (O.f x*s,O.y x) = (s,x) := by
  dsimp only [back]
  rw [O.xy hx,mul_div_cancel_left₀ _ (O.fpos _).ne']

lemma tproj_U (w : V3) : tproj (O.y x) (O.U x w) = O.U x (tproj x w) := by
  simp only [tproj,← O.normal hx,O.orthogonal hx,map_sub,map_smul]

lemma torsion_y (s : ℝ) :
    tproj (O.y x) ((O.physical S).W (O.f x*s) (O.y x)) =
      O.f x • O.U x (tproj x (S.shiftW O.b (s,x))) := by
  change tproj (O.y x) (O.f (O.x (O.y x)) •
    O.U (O.x (O.y x)) (S.shiftW O.b (O.back (O.f x*s,O.y x)))) = _
  rw [O.forward_back hx,O.xy hx,← tangentMap_apply,map_smul,tangentMap_apply,O.tproj_U hx]

lemma torsion_zero_iff (h : S.Saturated) {s : ℝ} (hs : s ∈ Icc 0 (S.T x)) :
    tproj (O.y x) ((O.physical S).W (O.f x*s) (O.y x)) = 0 ↔
      tproj x (S.W s x) = (S.u x / (s+S.u x)) • O.b x := by
  rw [O.torsion_y S hx,← h.shiftW_zero hx hs O,smul_eq_zero,or_iff_right (O.fpos _).ne']
  constructor
  · intro he
    rw [← O.dual_action hx (tproj x _),he,map_zero]
  · intro he
    rw [he,map_zero]

lemma energy_y (h : S.Saturated) {s : ℝ} (hs : s ∈ Icc 0 (S.T x)) :
    (O.physical S).e (O.f x*s) (O.y x) = S.e s x := by
  change S.shiftE O.b (O.back (O.f x*s,O.y x)) = _
  rw [O.forward_back hx,h.shiftE_eq hx hs]

lemma forward_mem {s : ℝ} (hs : s ∈ Icc 0 (S.T x)) :
    O.f x * s ∈ Icc 0 ((O.physical S).T (O.y x)) := by
  rw [O.time_y S hx]
  exact ⟨mul_nonneg (O.fpos _).le hs.1,mul_le_mul_of_nonneg_left hs.2 (O.fpos _).le⟩

omit hx in
lemma sphere_iff (P : V3 → Prop) : (∀ y ∈ S2, P y) ↔ ∀ u ∈ S2, P (O.y u) := by
  refine ⟨fun h y hy => h _ (O.yp hy),?_⟩
  intro h y hy
  simpa only [O.yx hy] using h _ (O.xp hy)

omit hx in
lemma branch_iff (P : V3 → ℝ → Prop) :
    (∀ y ∈ S2, ∀ t ∈ Icc 0 ((O.physical S).T y), P y t) ↔
      ∀ u ∈ S2, ∀ s ∈ Icc 0 (S.T u), P (O.y u) (O.f u*s) := by
  rw [O.sphere_iff]
  refine ⟨fun h u hu _ hs => h u hu _ (O.forward_mem S hu hs),?_⟩
  intro h u hu t ht
  rw [O.time_y S hu] at ht
  have hs : t / O.f u ∈ Icc 0 (S.T u) :=
    ⟨div_nonneg ht.1 (O.fpos _).le,(div_le_iff₀ (O.fpos _)).mpr (by rw [mul_comm]; exact ht.2)⟩
  simpa only [mul_div_cancel₀ _ (O.fpos u).ne'] using h u hu _ hs


omit hx in
theorem saturation_iff : (O.physical S).Saturated ↔ S.Saturated := by
  rw [Physical.Saturated,O.sphere_iff]
  exact forall_congr' fun u => forall_congr' fun hu => by
    rw [O.initial_area_y S hu,O.delay_y S hu,mul_pow,mul_right_inj' (pow_ne_zero _ (O.fpos u).ne')]

omit hx in
theorem radial_iff : (O.physical S).Radial ↔ S.Rest O := by
  rw [(O.physical S).radial_on_sphere,O.saturation_iff]
  have hD : (∀ y ∈ S2, (O.physical S).u y = (O.physical S).aC) ↔
      ∀ u ∈ S2, O.f u * S.u u = S.aC := by
    rw [O.sphere_iff,O.area_invariant]
    exact forall_congr' fun u => forall_congr' fun hu => by rw [O.delay_y S hu]
  have hP : (∀ y ∈ S2, (O.physical S).p y = 0) ↔ ∀ u ∈ S2, S.p u = 0 := by
    rw [O.sphere_iff]
    exact forall_congr' fun u => forall_congr' fun hu => by
      rw [O.pressure_y S hu,mul_eq_zero,or_iff_right (O.fpos u).ne']
  rw [hD,hP,O.branch_iff S,O.branch_iff S]
  constructor
  · rintro ⟨h,d,p,w,e⟩
    exact ⟨h,d,p,fun u hu _ hs => (O.torsion_zero_iff S hu h hs).mp (w u hu _ hs),
      fun u hu _ hs => (O.energy_y S hu h hs).symm.trans (e u hu _ hs)⟩
  · intro h
    exact ⟨h.saturation,h.delay,h.pressure,
      fun u hu _ hs => (O.torsion_zero_iff S hu h.saturation hs).mpr (h.connection u hu _ hs),
      fun u hu _ hs => (O.energy_y S hu h.saturation hs).trans (h.energy u hu _ hs)⟩

omit hx in
theorem schwarzschild_iff (ν : ℝ) : (O.physical S).SchwarzschildData ν ↔ S.Rest O :=
  ((O.physical S).schwarzschild_iff ν).symm.trans (O.radial_iff S)

end Observer


end

end NullPenrose.ShearedFit
