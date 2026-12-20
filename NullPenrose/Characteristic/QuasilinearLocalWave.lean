module

public import NullPenrose.Characteristic.QuasilinearLocalIntegral

/-!
# Uniqueness on a one-sided characteristic slab in a local chart

The long null interval may be arbitrary. Over a smaller angular rectangle
and any compact initial subinterval, the comparison holds with a single
positive transverse width.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Propagation Goursat Goursat.Chart

namespace Rect

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : Point → F} {B : Point → Space} {C : Point → Coeff}
  {p : Point} {ε V r b t : ℝ} {x : Plane}

theorem cone_preimage (hr : 0 < r) (ha : ang p ∈ ball x r)
    (hu : 0 < U p) (hv : 0 < Vcoord p) :
    ∃ y : Space, cone 1 (p.1,y) = p ∧
      (∀ j, lo x r j < y j) ∧ ∀ j, y j < hi x r j := by
  unfold U at hu
  unfold Vcoord at hv
  have ht : 0 < p.1 := by linarith
  refine ⟨_, cone_reverse zero_lt_one ht, fun j => ?_, fun j => ?_⟩
  · cases j using Fin.cases with
    | zero =>
      rw [lo_zero,Function.update_self]
      exact (lt_div_iff₀ ht).mpr (by linarith)
    | succ j =>
      rw [lo_succ,Function.update_of_ne (Fin.succ_ne_zero _)]
      have h := (dist_pi_lt_iff hr).mp ha j
      rw [Real.dist_eq,abs_lt,ang_apply] at h
      linarith [h.1]
  · cases j using Fin.cases with
    | zero =>
      rw [hi_zero,Function.update_self]
      exact (div_lt_iff₀ ht).mpr (by linarith)
    | succ j =>
      rw [hi_succ,Function.update_of_ne (Fin.succ_ne_zero _)]
      have h := (dist_pi_lt_iff hr).mp ha j
      rw [Real.dist_eq,abs_lt,ang_apply] at h
      linarith [h.2]

variable [FiniteDimensional ℝ F]

theorem vanish {K ρ : ℝ} (h : LocalProblem B C w ε V x r)
    (hc : Control B C ε V x r K) (hs : SmallAmplitude K ε ρ) (hV : 0 < V)
    (ht : p.1 ≤ V) (ha : ang p ∈ ball x r)
    (hu : 0 < U p) (hv : 0 < Vcoord p) (hη : 0 < taper x r ρ K p) :
    firstJet w p = 0 := by
  let e := taper x r ρ K * density C w
  let J := multiply (taper x r ρ K) (currents B C w)
  obtain ⟨M,hm⟩ := estimates h hc hs
  have hr (q : Point) (hq : q ∈ box p.1 x r) : Estimates e J M (cone 1 q) :=
    hm _ (in_sector hq h.radius ht)
  have hp₁ : 0 < p.1 := by unfold U at hu; unfold Vcoord at hv; linarith
  have hp : p ∈ sector V x r := ⟨⟨hp₁.le,ht⟩,hu.le,hv.le,ball_subset_closedBall ha⟩
  have hdiv (q : Point) (hq : q ∈ box p.1 x r) :
      divergence (coneEnergy 1 e) (coneFlux 1 e J) q ≤ M * coneEnergy 1 e q := by
    have hd := hr q hq
    rw [cone_divergence hd.energy hd.flux,coneEnergy,Pi.mul_apply,
      Function.comp_apply,mul_left_comm M]
    exact mul_le_mul_of_nonneg_left hd.bound (div_nonneg (box_time hq).1 zero_le_one)
  obtain ⟨y,he,h₁,h₂⟩ := cone_preimage h.radius ha hu hv
  have hz := zero_of_growth (e := coneEnergy 1 e) (J := coneFlux 1 e J) hp₁.le h₁ h₂
    (fun q hq => coneEnergy_regular (hr q hq).energy)
    (fun q hq => coneFlux_regular (hr q hq).energy (hr q hq).flux)
    (matching h hc hs hV ht) M hdiv
    (fun z hq => mul_nonneg (div_nonneg hp₁.le zero_le_one)
      (hr (p.1,z) ⟨⟨hp₁.le,hq.1⟩,⟨le_rfl,hq.2⟩⟩).nonneg)
    (fun _ _ => by simp [coneEnergy,scale])
  rw [coneEnergy,Pi.mul_apply,Function.comp_apply,he] at hz
  have hm' := sector_region hp (shape_narrow hc hs hp (taper_pos.mp hη).le).le
  by_contra hne
  exact (mul_pos (div_pos hp₁ zero_lt_one)
    (mul_pos hη ((symmetric h hm').positive _ hne))).ne' hz

end Rect

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : Point → F} {B : Point → Space} {C : Point → Coeff}
  {ε V V' r : ℝ} {x : Plane}

/-- A uniform one-sided domain of dependence on a smaller angular chart.
Only the values of the unknown on the two faces are prescribed. -/
theorem LocalProblem.unique [FiniteDimensional ℝ F]
    (h : LocalProblem B C w ε V x r) (hV : 0 < V') (hV' : V' < V) :
    ∃ d ∈ Ioo 0 ε, ∀ q ∈ Transverse.slab d V' (closedBall x (r/2)),
      w (encode 1 q) = 0 := by
  obtain ⟨K,hK⟩ := Rect.control h
  have hk := zero_lt_one.trans_le hK.one
  obtain ⟨ρ,hρ⟩ := Rect.small_amplitude hk h.width
  obtain ⟨d,hd,hweight⟩ := Rect.taper_width x V h.radius hρ.positive hk
  let δ := min (ε/2) (min d (V - V'))
  have hδ : 0 < δ := lt_min (half_pos h.width) (lt_min hd (sub_pos.mpr hV'))
  have hsmall : δ < ε := (min_le_left _ _).trans_lt (half_lt_self h.width)
  have hd₁ : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : δ ≤ V - V' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,⟨hδ,hsmall⟩, fun q hq => ?_⟩
  have ha : q.2.2 ∈ ball x r := closedBall_subset_ball (half_lt_self h.radius) hq.2.2
  have hq' : q ∈ Transverse.slab ε V (closedBall x r) :=
    ⟨⟨hq.1.1,hq.1.2.trans hsmall.le⟩, ⟨hq.2.1.1,hq.2.1.2.trans hV'.le⟩,
      ball_subset_closedBall ha⟩
  rcases hq.1.1.eq_or_lt with hu | hu
  · exact h.data q hq' (Or.inl hu.symm)
  rcases hq.2.1.1.eq_or_lt with hv | hv
  · exact h.data q hq' (Or.inr hv.symm)
  let p := encode 1 q
  have hq'' : (Rect.U p,Rect.Vcoord p,Rect.ang p) = q :=
    (Rect.decode_one p).symm.trans (decode_encode zero_lt_one q)
  have hu' : Rect.U p = q.1 := congrArg Prod.fst hq''
  have hv' : Rect.Vcoord p = q.2.1 := congrArg (fun z => z.2.1) hq''
  have ha' : Rect.ang p = q.2.2 := congrArg (fun z => z.2.2) hq''
  have ht : p.1 ≤ V := by
    change q.1 + q.2.1 ≤ V
    linarith [hq.1.2,hq.2.1.2]
  have hh := hweight p ht (hu'.trans_le (hq.1.2.trans hd₁))
    (by rw [ha'];exact hq.2.2)
  exact congrArg Prod.fst (Rect.vanish h hK hρ (hV.trans hV') ht
    (by rw [ha'];exact ha) (hu.trans_eq hu'.symm) (hv.trans_eq hv'.symm) hh)

/-- A continuous first-jet coupling supplies the bound required in
`LocalProblem` on the entire physical rectangle. -/
theorem homogeneous_local_bound {R : Point → Bundle F →L[ℝ] F}
    (hR : ContinuousOn (R ∘ encode 1) (Transverse.slab ε V (closedBall x r)))
    (he : ∀ q ∈ Transverse.slab ε V (closedBall x r), homogeneous B C R w (encode 1 q)) :
    ∃ M : ℝ, ∀ q ∈ Transverse.slab ε V (closedBall x r),
      ‖along Wave.time (along Wave.time w) (encode 1 q) -
        spatialPart (B (encode 1 q)) (C (encode 1 q)) w (encode 1 q)‖ ≤
          M * ‖firstJet w (encode 1 q)‖ := by
  have hc : IsCompact (Transverse.slab ε V (closedBall x r)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hR
  refine ⟨M, fun q hq => ?_⟩
  have h := he q hq
  unfold homogeneous at h
  rw [h]
  exact ((R _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM _ hq) (norm_nonneg _))

end Wave

end NullPenrose.Characteristic.Quasilinear
