module

public import NullPenrose.Characteristic.QuasilinearEvolution
public import NullPenrose.Characteristic.QuasilinearLimit

/-!
# Finite-time Cauchy stability for smooth symmetrizable systems
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

universe u

variable {F V : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {A : MatrixField F} {f : Point × F × V → F} {S : Point × F → Bilinear F}
variable {a b ρ δ ε t : ℝ} {v : Point → V}
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]

/-- In three spatial dimensions, smallness of a fixed finite jet of
the forcing suffices on any fixed compact time interval. Higher
derivatives are propagated one order at a time without further
smallness conditions. -/
theorem System.stable (h : System A f S a b ρ) : Stable A f a b := by
  intro δ hδ
  obtain ⟨L⟩ := h.control (show 8 ≤ 8 from le_rfl) h.radius.le
  obtain ⟨ε,hε,he,hsmall,hδ₁,hδ₂⟩ := L.threshold h.radius hδ
  refine ⟨ε,hε,?_⟩
  intro v hv hp hsmallv
  have hc := h.coefficients hv hp
  have hd (N : ℕ) [NeZero N] (t) (ht : t ∈ Icc a b) : SupBound 8 (data N v t) ε :=
    hsmallv.sample hv hp ht
  have hg (N : ℕ) [NeZero N] := L.grid_exists h.radius le_rfl hc he hsmall (hd N)
  let U : ∀ (N : ℕ) [NeZero N], ℝ → Grid N → F := fun N _ => (hg N).choose
  let W : ∀ (N : ℕ) [NeZero N], ℝ → Grid N → F :=
    fun N _ t => rhs A f v t (U N t)
  have hU (N : ℕ) [NeZero N] : Evolves A f v a b (U N) := (hg N).choose_spec.1
  have hl (N : ℕ) [NeZero N] (t) (ht : t ∈ Icc a b) : SupBound 4 (U N t) ρ :=
    (hg N).choose_spec.2 t ht
  have hu (N : ℕ) [NeZero N] (t) (ht : t ∈ Icc a b) (i) : ‖U N t i‖ ≤ ρ :=
    hl N t ht [] (Nat.zero_le _) i
  have hb (N : ℕ) [NeZero N] (s) (hs : s ∈ Icc a b) (i) :
      ‖U N s i‖ ≤ δ ∧ ‖W N s i‖ ≤ δ ∧ ∀ j, ‖diff j (U N s) i‖ ≤ δ := by
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have h₁ := L.pointwise hs ((hU N).restrict hs.2) (fun t ht => hu N t (hsub ht))
      (fun t ht => hl N t (hsub ht)) (fun t ht => hd N t (hsub ht)) he
    have h₂ := L.time_bound hs ((hU N).restrict hs.2) (fun t ht => hu N t (hsub ht))
      (fun t ht => hl N t (hsub ht)) (fun t ht => hd N t (hsub ht)) he
    exact ⟨(h₁ [] (Nat.zero_le _) i).trans hδ₁,(h₂ i).trans hδ₂,
      fun j => (h₁ [j] (by simp) i).trans hδ₁⟩
  obtain ⟨u,hs,hz⟩ := compactness F V h.time hδ hc U W (fun N _ => (hU N).initial)
    (fun N _ => (hU N).equation) (fun _ _ _ _ => rfl)
    (h.all_jets hc h.radius le_rfl hU hl) hb
  refine ⟨u,hs,?_⟩
  intro s ht hzero
  apply hz s ht
  intro N _
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right ht.2
  exact L.vanishing ht ((hU N).restrict ht.2) (fun t hx => hu N t (hsub hx))
    (fun t hx => hl N t (hsub hx)) hzero

end NullPenrose.Characteristic.Quasilinear
