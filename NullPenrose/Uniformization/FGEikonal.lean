module

public import NullPenrose.Uniformization.FGMetric

/-!
# The null graph at constant boundary time

Eliminate the angular velocity from the degenerate graph metric. The
Schur complement gives the eikonal equation and connectedness fixes
one radial branch. Two differentiable expansions give the quartic graph
and tilt errors. The graph generator and the change of angle are then
controlled on the same collar.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK

open Matrix
namespace Data

variable {A : Data}

/-- The compact Schur-complement eikonal equation, after elimination of
the tangential generator velocity. -/
def eikonal (A : Data) (p : X) : ℝ :=
  (dz A.φ p)^2 * A.lapseSq p - 1

lemma eikonal_regular (A : Data) : Regular A.eikonal :=
  ((A.graph.dz.pow 2).mul A.smooth_lapseSq).sub (Regular.const _)

lemma radical_equations (hn : A.IsNull) :
    ∀ᶠ p in collar, ∃ u : X, u.1 ≠ 0 ∧
      u.2 = (-(dz A.φ p * u.1)) • A.shift p ∧
      u.1 * (1 + A.gtt (A.atGraph p) * (dz A.φ p)^2) +
        dz A.φ p * (A.mixed p ⬝ᵥ u.2) = 0 := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp hn, eventually_collar.mp A.Q_unit,
    eventually_collar.mp A.Q_radial, eventually_collar.mp A.mixed_tangent]
    with z hz hQ hr hm
  intro x
  let p := cut z x
  obtain ⟨u,hu,ht,h⟩ := hz x
  let d := (dz A.φ p * u.1) • A.mixed p + A.Q p *ᵥ u.2
  have hd : p.2 ⬝ᵥ d = 0 := by
    unfold d
    rw [dotProduct_add, dotProduct_smul, hm x, smul_zero, zero_add,
      A.Q_move z x,hr x, smul_dotProduct,ht, smul_zero]
  have he : d = 0 := by
    have hv := h (0,d) hd
    simp only [metric_graph,zero_mul,zero_add] at hv
    exact dotProduct_self_eq_zero.mp hv
  have hf : u.2 = (-(dz A.φ p * u.1)) • A.shift p := by
    have hh : A.Q p *ᵥ u.2 = (-(dz A.φ p * u.1)) • A.mixed p := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right he
    have hg := congrArg (fun v => (A.Q p)⁻¹ *ᵥ v) hh
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hQ x), Matrix.one_mulVec,
      Matrix.mulVec_smul] at hg
    exact hg
  refine ⟨u, ?_, hf, ?_⟩
  · intro hv
    rw [hv, mul_zero, neg_zero, zero_smul] at hf
    exact hu (Prod.ext hv hf)
  · have hv := h (1,0) (by simp)
    simpa only [metric_graph,one_mul,zero_dotProduct,add_zero] using hv

/-- The null equation is a consequence of degeneracy, with no assumed
asymptotic estimates on the graph. -/
theorem eikonal_zero (hn : A.IsNull) : ∀ᶠ p in collar, A.eikonal p = 0 := by
  filter_upwards [radical_equations hn] with p hp
  obtain ⟨u,hu,hv,h⟩ := hp
  rw [hv,dotProduct_smul,smul_eq_mul] at h
  apply (mul_eq_zero.mp (show u.1 * A.eikonal p = 0 from ?_)).resolve_left hu
  unfold eikonal lapseSq
  linear_combination -h

/-- At the wall the radial slope has absolute value one. -/
lemma slope_square (hn : A.IsNull) (x : Sph) : (dz A.φ (wall x))^2 = 1 := by
  have h : Flat 1 A.eikonal := Flat.of_eq A.eikonal_regular (eikonal_zero hn)
  have h' := h.vanish (by decide) x
  rw [eikonal, A.lapseSq_wall, mul_one,sub_eq_zero] at h'
  exact h'

lemma orientation (hn : A.IsNull) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ x, dz A.φ (wall x) = σ := by
  have hr : 1 < Module.rank ℝ Fit.E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let : ConnectedSpace Sph := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hr (0 : Fit.E3) zero_le_one)
  obtain ⟨x⟩ := (inferInstance : Nonempty Sph)
  refine ⟨_, slope_square hn x, fun y => ?_⟩
  have nozero : (0:ℝ) ∉ range (fun x => dz A.φ (wall x)) := by
    rintro ⟨u,hu⟩
    have h := slope_square hn u
    change dz A.φ (wall u) = 0 at hu
    rw [hu] at h
    norm_num at h
  rcases sq_eq_one_iff.mp (slope_square hn x) with hx | hx <;>
    rcases sq_eq_one_iff.mp (slope_square hn y) with hy | hy
  · exact hy.trans hx.symm
  · exact False.elim (nozero (intermediate_value_univ y x A.graph.dz.continuous
      ⟨by linarith, by linarith⟩))
  · exact False.elim (nozero (intermediate_value_univ x y A.graph.dz.continuous
      ⟨by linarith, by linarith⟩))
  · exact hy.trans hx.symm

lemma gta_order (A : Data) (i : J) : Flat 3 (fun p => A.gta (A.atGraph p) i) :=
  (Flat.zpow 3).mul_right (A.on_graph_regular (A.ta_smooth i))

lemma mixed_order {k : ℕ} (hk : k ≤ 3)
    (ht : ∀ i, Flat k (fun p => A.tilt p i)) (i : J) :
    Flat k (fun p => A.mixed p i) :=
  ((A.gta_order i).lower hk).add ((ht i).mul_left A.smooth_gtt)

/-- On the first pass the shift correction is quadratic in the tilt. -/
lemma lapse_order {k l : ℕ} (hl : l ≤ 3) (hk : k ≤ 3) (hkl : k ≤ l+l)
    (ht : ∀ i, Flat l (fun p => A.tilt p i)) :
    Agree k A.lapseSq (fun p => plus p.1 ^ 2) := by
  have hm := mixed_order hl ht
  have hs : ∀ i, Flat l (fun p => A.shift p i) :=
    A.smooth_inverse.mulVec_flat (v := A.mixed) hm
  have hr := SmoothVector.dot_flat (v := A.mixed) (w := A.shift) hm hs
  have hg := (Flat.zpow 3).mul_right (A.on_graph_regular A.tt_smooth)
  refine ⟨A.smooth_lapseSq, regular_plus.pow 2, ((hr.lower hkl).sub (hg.lower hk)).congr
    (A.smooth_lapseSq.sub (regular_plus.pow 2)) ?_⟩
  exact Eventually.of_forall fun p => by
    unfold lapseSq gtt
    change _ = _ - (-(plus p.1)^2 + p.1 ^ 3 * _) - _
    ring

/-- Positive and negative radial branches are treated in a single identity. -/
lemma slope_order (hn : A.IsNull) {k : ℕ} (hk : k ≤ 4) {σ : ℝ} (hs : σ ^ 2 = 1)
    (hσ : ∀ x, dz A.φ (wall x) = σ)
    (hl : Agree k A.lapseSq (fun p => plus p.1 ^ 2)) :
    Agree k (dz A.φ) (fun p => σ * minus p.1) := by
  let d := dz A.φ
  have hd : Regular d := A.graph.dz
  have hg := (Regular.const σ).mul regular_minus
  have hr := (hd.add hg).mul (regular_plus.pow 2)
  have hv : ∀ x, (d (wall x) + σ * minus (wall x).1) * plus (wall x).1 ^ 2 ≠ 0 := by
    intro x
    rw [show d (wall x) = σ from hσ x, minus_at_wall, plus_at_wall]
    rcases sq_eq_one_iff.mp hs with h | h <;> rw [h] <;> norm_num
  have he : Flat k A.eikonal := Flat.of_eq A.eikonal_regular (eikonal_zero hn)
  have hp : Flat k (fun p => p.1 ^ 4 * (1/8 - p.1 ^ 4 / 256)) :=
    ((Flat.zpow 4).mul_right ((Regular.const _).sub ((Regular.z.pow 4).div_const _))).lower hk
  refine ⟨hd,hg,Flat.cancel_right ?_ (hd.sub hg) hr hv⟩
  refine ((he.sub (hl.err.mul_left (hd.pow 2))).add hp).congr ((hd.sub hg).mul hr) ?_
  refine Eventually.of_forall fun p => ?_
  have h := congrArg (fun r => r * (minus p.1)^2 * (plus p.1)^2) hs
  unfold eikonal d minus plus
  unfold minus plus at h
  linear_combination h

def model (A : Data) (σ : ℝ) (p : X) : ℝ :=
  A.t₀ + σ * (p.1 - p.1 ^ 3 / 12)

lemma regular_model (A : Data) (σ : ℝ) : Regular (A.model σ) :=
  Regular.smooth (by unfold model; fun_prop)

lemma dz_model (A : Data) (σ : ℝ) (p : X) :
    dz (A.model σ) p = σ * minus p.1 := by
  have h := hasDerivAt_radial_slice (f := A.model σ) (z := p.1) (v := p.2)
    (show DifferentiableAt ℝ (A.model σ) p by unfold model; fun_prop)
  apply h.unique
  refine ((((hasDerivAt_id' p.1).sub ((hasDerivAt_pow 3 p.1).div_const 12)).const_mul σ
    ).const_add A.t₀).congr_deriv ?_
  unfold minus
  push_cast
  ring

lemma graph_order {k : ℕ} {σ : ℝ}
    (h : Agree k (dz A.φ) (fun p => σ * minus p.1)) :
    Agree (k+1) A.φ (A.model σ) := by
  have hr := A.regular_model σ
  have hd := A.graph.sub hr
  refine ⟨A.graph,hr,Flat.of_dz hd ?_ (h.err.congr hd.dz ?_)⟩
  · intro x
    rw [A.arrival]
    simp [model,wall,cut]
  · filter_upwards [A.graph.differentiable, hr.differentiable] with p hp hq
    rw [← dz_model A σ]
    exact (congrArg (fun L : X →L[ℝ] ℝ => L (1,0))
      (hp.hasFDerivAt.sub hq.hasFDerivAt).fderiv).symm

/-- The full null equation first yields cubic accuracy. Its angular
derivative improves the tilt, which in turn yields quartic accuracy. -/
theorem null_graph_expansion (hn : A.IsNull) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ Agree 4 A.φ (A.model σ) ∧
      Agree 3 (dz A.φ) (fun p => σ * minus p.1) := by
  obtain ⟨σ,hs,hσ⟩ := orientation hn
  have ht : ∀ i, Flat 1 (fun p => A.tilt p i) := fun i =>
    Flat.of_vanish (A.smooth_tilt i) (fun x => by rw [A.tilt_wall]; rfl)
  have h₂ := slope_order hn (k := 2) (by decide) hs hσ
    (lapse_order (by decide) (by decide) (by decide) ht)
  have ht₃ : ∀ i, Flat 3 (fun p => A.tilt p i) :=
    (graph_order h₂).da_flat (fun _ _ _ => rfl)
  have h₃ := slope_order hn (k := 3) (by decide) hs hσ
    (lapse_order (by decide) (by decide) (by decide) ht₃)
  exact ⟨σ,hs,graph_order h₃,h₃⟩

lemma tilt_order (hn : A.IsNull) (i : J) : Flat 4 (fun p => A.tilt p i) := by
  obtain ⟨_,_,h,_⟩ := null_graph_expansion hn
  exact h.da_flat (fun _ _ _ => rfl) i

lemma shift_order (hn : A.IsNull) (i : J) : Flat 3 (fun p => A.shift p i) :=
  A.smooth_inverse.mulVec_flat (v := A.mixed)
    (mixed_order le_rfl (fun j => (tilt_order hn j).lower (by decide))) i

/-- Angular velocity per unit z of the graph generator. -/
def velocity (A : Data) (p : X) : V3 := (-dz A.φ p) • A.shift p

lemma velocity_order (hn : A.IsNull) (i : J) : Flat 3 (fun p => A.velocity p i) :=
  (shift_order hn i).mul_left A.graph.dz.neg

/-- The indicated velocity produces a null radical with unit z slope. -/
theorem generator (hn : A.IsNull) :
    ∀ᶠ p in collar, p.2 ⬝ᵥ A.velocity p = 0 ∧
      ∀ v, A.metric (A.atGraph p) (A.liftGraph p v)
        (A.liftGraph p (1,A.velocity p)) = 0 := by
  filter_upwards [A.shift_tangent, A.shift_eq, eikonal_zero hn] with p ht he hq
  constructor
  · rw [velocity, dotProduct_smul, ht, smul_zero]
  · intro v
    rw [metric_graph]
    simp only [velocity, mul_one, one_mul, Matrix.mulVec_smul, Matrix.mulVec_neg, he, neg_smul, add_neg_cancel,
      dotProduct_zero, add_zero, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    unfold eikonal lapseSq at hq
    linear_combination -v.1 * hq

/-- Along any smooth generator the change of angle from the boundary
is bounded by a uniform multiple of z⁴, component by component. -/
theorem generator_drift (hn : A.IsNull) (i : J) :
    ∃ C > (0:ℝ), ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ γ : ℝ → Sph,
      (∀ t ∈ Icc 0 z, HasDerivAt (fun u => pt (γ u) i) (A.velocity (cut t (γ t)) i) t) →
      |pt (γ z) i - pt (γ 0) i| ≤ C * z ^ 4 := by
  have hv := velocity_order hn i
  obtain ⟨B,hB,hv'⟩ := hv.bound
  obtain ⟨r,hr,h⟩ := collar_Ioo hv'
  refine ⟨B/4,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with z hz
  intro γ hγ
  have hb (t) (ht : t ∈ Icc 0 z) : |A.velocity (cut t (γ t)) i| ≤ B * t ^ 3 := by
    rcases ht.1.eq_or_lt with he | he
    · subst t
      have := hv.vanish (by decide) (γ 0)
      rw [show A.velocity (cut 0 (γ 0)) i = 0 from this]
      norm_num
    · exact h t ⟨he,ht.2.trans_lt hz.2⟩ (γ t)
  have hi := abs_le_of_deriv_le_pow 3 hz.1.le
    (f := fun t => pt (γ t) i - pt (γ 0) i)
    (f' := fun t => A.velocity (cut t (γ t)) i)
    (fun t ht => (hγ t ht).sub_const _) hb (sub_self _)
  exact hi.trans_eq (by norm_num; ring)

end Data

end NullPenrose.Uniformization.FG
end
