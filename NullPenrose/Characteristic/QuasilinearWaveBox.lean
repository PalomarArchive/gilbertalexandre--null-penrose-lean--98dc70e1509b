module

public import NullPenrose.Characteristic.QuasilinearFrozen
public import NullPenrose.Restart.CornerBox

/-!
# Finite-time perturbations for a wave operator with a positive background symbol
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u w z : Point → F} {p : Point} {a b : ℝ}
variable {P : Operator F} {D : Set Point} {ρ L c δ : ℝ}

theorem Positive.of_unit {C : Coeff}
    (h : ∀ x : Space, ‖x‖ = 1 → 0 < ∑ i, ∑ j, C i j * x i * x j) : Positive C := by
  intro x hx
  have hp := norm_pos_iff.mpr hx
  have hm := h (‖x‖⁻¹ • x) (norm_smul_inv_norm hx)
  refine pos_of_mul_pos_right (a := (‖x‖⁻¹)^2) ?_ (by positivity)
  refine hm.trans_eq ?_
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Operator.Regular.positive_radius (h : P.Regular)
    (hu : Continuous u) (hD : IsCompact D)
    (hp : ∀ p ∈ D, Positive (P.C (p,u p))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ D, ∀ y, ‖y‖ ≤ ρ → Positive (P.C (p,u p+y)) := by
  let Q (x : (Point × Space) × F) :=
    ∑ i, ∑ j, P.C (x.1.1,u x.1.1+x.2) i j * x.1.2 i * x.1.2 j
  have hc : Continuous Q := by
    have := h.C.continuous
    unfold Q
    fun_prop
  have hh : (D ×ˢ sphere (0:Space) 1) ×ˢ ({0} : Set F) ⊆ {x | 0 < Q x} := by
    rintro ⟨⟨p,n⟩,y⟩ ⟨⟨hp',hn⟩,rfl⟩
    have hn' : n ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hn]; norm_num)
    simpa [Q] using hp p hp' n hn'
  obtain ⟨U,V,_,hV,hU,hV',he⟩ := generalized_tube_lemma
    (hD.prod (isCompact_sphere _ _)) isCompact_singleton (isOpen_lt continuous_const hc) hh
  obtain ⟨ρ,hρ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (singleton_subset_iff.mp hV'))
  refine ⟨ρ,hρ,?_⟩
  intro p hp' y hy
  refine Positive.of_unit fun n hn => ?_
  exact he (show ((p,n),y) ∈ U ×ˢ V from
    ⟨hU ⟨hp',mem_sphere_zero_iff_norm.mpr hn⟩,hsub (mem_closedBall_zero_iff.mpr hy)⟩)

theorem Operator.Regular.local_equation (h : P.Regular) (hu : ContDiff ℝ ∞ u)
    (ht : a < b) (hρ : 0 < ρ)
    (hs : ∀ p ∈ Equation.box a b, ∀ y, ‖y‖ ≤ ρ → Symmetric (P.C (p,u p+y)))
    (hp : ∀ p ∈ Equation.box a b, ∀ y, ‖y‖ ≤ ρ → Positive (P.C (p,u p+y))) :
    (P.perturbation u).Local a b ρ :=
  ⟨ht,hρ,(h.perturbation_smooth hu).1,(h.perturbation_smooth hu).2.1,
    (h.perturbation_smooth hu).2.2,fun _ _ => P.perturbation_zero _ _,hs,hp⟩

theorem Equation.Interior.op_eq (h : (P.perturbation u).Interior L z a b c δ w)
    (hu : ContDiff ℝ ∞ u) (hp : p ∈ region a b) (hx : ‖p.2‖ ≤ 1/4) :
    P.op (u+w) p = P.op u p + z p :=
  (P.perturbation_iff hu.contDiffAt (h.smooth p hp) (z p)).mp (h.equation p hp hx)

variable [FiniteDimensional ℝ F]

theorem Operator.Regular.solve (h : P.Regular) (hu : ContDiff ℝ ∞ u)
    (ht : a < b) (hL : 0 < L) (hδ : 0 < δ)
    (hs : ∀ p ∈ Equation.box a b, ∀ y, Symmetric (P.C (p,y)))
    (hp : ∀ p ∈ Equation.box a b, Positive (P.C (p,u p))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : Point → F, ContDiff ℝ ∞ z →
      (∀ p, 1/3 ≤ ‖p.2‖ → z p = 0) → Small 8 z a b ε →
      ∀ c ∈ Ioo a b, (∀ p : Point, p.1 ∈ Icc a c → z p = 0) →
        ∃ w, (P.perturbation u).Interior L z a b c δ w ∧
          ∀ p ∈ region a b, ‖p.2‖ ≤ 1/4 → P.op (u+w) p = P.op u p + z p := by
  obtain ⟨ρ,hρ,hpos⟩ := h.positive_radius hu.continuous (Equation.box_compact _ _) hp
  have hloc := h.local_equation hu ht hρ (fun p hq y _ => hs p hq _) hpos
  obtain ⟨ε,hε,hv⟩ := (P.perturbation u).solve_box hloc hL hδ
  refine ⟨ε,hε,?_⟩
  intro z hz hx hsmall c hc hi
  obtain ⟨w,hw⟩ := hv z hz hx hsmall c hc hi
  exact ⟨w,hw,fun _ hq hy => hw.op_eq hu hq hy⟩

end NullPenrose.Characteristic.Quasilinear.Wave
