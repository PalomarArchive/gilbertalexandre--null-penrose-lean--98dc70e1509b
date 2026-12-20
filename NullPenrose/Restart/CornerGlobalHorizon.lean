module

public import NullPenrose.Restart.CornerGlobalPhysical

/-!
# Affine null coordinates and torsion on every angular representative
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

namespace Global

open NullPenrose.Curvature
open scoped Matrix.Norms.Operator

variable {k : Bool} {p : Spacetime} {x : Plane}
    {f g : Slice → Value} {w : Bool → Slice → Value}

open GaugeData.Leg (NullBlock screen mem_screen)

theorem retimed (h : p ∈ domain i j) (s t : ℝ) : retime s t p ∈ domain i j := by
  have he : (fromChart (retime s t p)).2.2 = (fromChart p).2.2 := by
    ext a
    fin_cases a <;> rfl
  change (fromChart (retime s t p)).2.2 ∈ overlap i j
  rw [he]
  exact h

theorem jac_retime (h : p ∈ domain i j) (s t : ℝ) :
    jacMat (Φ i j) (retime s t p) = jacMat (Φ i j) p := by
  have he : p + ![s-p 0,t-p 1,0,0] = retime s t p := by
    ext a
    fin_cases a <;> simp [retime]
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ i j) (x := p)
    ![s-p 0,t-p 1,0,0]
  simp only [he,translate_Φ,fderiv_add_const] at hd
  apply Matrix.mulVec_injective
  funext y
  rw [jacobian (retimed h _ _),jacobian h,hd]

theorem jac_update (hx : Axes u v) (h : p ∈ domain i j) (s : ℝ) :
    jacMat (Φ i j) (Function.update p u s) = jacMat (Φ i j) p := by
  rw [hx.update,jac_retime h]

theorem column (hx : Axes u v) (h : p ∈ domain i j) (r : Index) :
    jacMat (Φ i j) p r u = if r = u then 1 else 0 := by
  have hd := (smooth h).differentiableAt (by simp)
  have hh := hasDerivAt_update p u (p u)
  have he : fderiv ℝ (Φ i j) p (Pi.single u 1) = Pi.single u 1 := by
    have hv := (hasDerivAt_update (Φ i j p) u (p u))
    have h₁ : DifferentiableAt ℝ (Φ i j) (update p u (p u)) := by
      rwa [update_eq_self]
    have ht := h₁.hasFDerivAt.comp_hasDerivAt (p u) hh
    simp only [Function.comp_def,update_eq_self,hx.update_Φ] at ht
    exact ht.unique hv
  rw [jacMat_apply_eq hd,he]
  simp [Pi.single_apply]

theorem time_component (hx : Axes u v) (i j : Bool) (p y : Spacetime) :
    (jacMat (Φ i j) p *ᵥ y) u = y u := by
  simp [Matrix.mulVec,dotProduct,hx.jac_row]

theorem row (hx : Axes u v) (h : p ∈ domain i j) (A : Mat) (r : Index) :
    Rechart.pull (jacMat (Φ i j) p) A u r =
      ∑ m, jacMat (Φ i j) p m r * A u m := by
  simp [Rechart.pull_apply,column hx h]

theorem block_row (hx : Axes u v) (h : p ∈ domain i j)
    {A : Mat} (ha : ∀ r, A u r = if r = v then -1 else 0) (r : Index) :
    Rechart.pull (jacMat (Φ i j) p) A u r = if r = v then -1 else 0 := by
  rw [row hx h]
  by_cases hrv : r = v <;> simp [ha,hx.flip.jac_row,hrv]

theorem positive_pull (h : q.2.2 ∈ overlap i j) {A : Mat} (ha : AngularPositive A) :
    AngularPositive (Rechart.pull (jacMat (Φ i j) (toChart q)) A) := by
  let J := jacMat (Φ i j) (toChart q)
  intro y h₀ h₁ hy
  have he : J *ᵥ y ≠ 0 := by
    intro hz
    apply hy
    exact mulVec_injective_of_isUnit (jac_unit h) (hz.trans (mulVec_zero _).symm)
  have hv := ha (J *ᵥ y)
    ((time_component (show Axes 0 1 from .inr ⟨rfl,rfl⟩) _ _ _ _).trans h₀)
    ((time_component (show Axes 1 0 from .inl ⟨rfl,rfl⟩) _ _ _ _).trans h₁) he
  rw [RadialChart.pair,Rechart.pull,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose]
  exact hv

theorem block_pull (hx : Axes u v) (h : p ∈ domain i j) {A : Mat}
    (ha : NullBlock u v A) (hu : IsUnit (Rechart.pull (jacMat (Φ i j) p) A)) :
    NullBlock u v (Rechart.pull (jacMat (Φ i j) p) A) := by
  refine ⟨hx.ne,hu,?_,block_row hx h ha.transverse,block_row hx.flip h ha.generator⟩
  rw [Rechart.pull,Matrix.IsSymm,transpose_mul,transpose_mul,transpose_transpose,
    ha.symm.eq,Matrix.mul_assoc]

theorem pdM_pull (hx : Axes u v) (h : p ∈ domain i j)
    {g g' : Spacetime → Mat} (hg : matrixSmooth g) (hg' : matrixSmooth g')
    (he : g =ᶠ[𝓝 p] pullMetric (Φ i j) g') :
    pdM g p u = Rechart.pull (jacMat (Φ i j) p) (pdM g' (Φ i j p) u) := by
  have hd := pdM_spec hg' (Φ i j p) u
  rw [hx.param] at hd
  have ht := (hasDerivAt_update p u (p u)).continuousAt.tendsto
  rw [Function.update_eq_self] at ht
  apply (pdM_spec hg p u).unique
  refine ((hd.const_mul (jacMat (Φ i j) p)ᵀ).mul_const (jacMat (Φ i j) p)).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually he] with s hs
  rw [hs,pullMetric,hx.update_Φ,jac_update hx h]

theorem affine_pull (hx : Axes u v) (h : p ∈ domain i j) {A : Mat} :
    Rechart.pull (jacMat (Φ i j) p) A v v = A v v := by
  simp [row hx.flip h,column hx.flip h]

theorem screen_pull (hx : Axes u v) (h : p ∈ domain i j) {A : Mat}
    (ha : ∀ r ∈ screen u v, A v r = 0) :
    ∀ r ∈ screen u v, Rechart.pull (jacMat (Φ i j) p) A v r = 0 := by
  intro r hr
  rw [row hx.flip h]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hku : k = u
  · simp [hku,hx.jac_row,(mem_screen.mp hr).1]
  by_cases hkv : k = v
  · simp [hkv,hx.flip.jac_row,(mem_screen.mp hr).2]
  rw [ha k (mem_screen.mpr ⟨hku,hkv⟩),mul_zero]

/-- Component gauge needed for reversing the affine long leg. -/
structure Horizon (f : Slice → Value) (q : Slice) : Prop where
  block : NullBlock 1 0 (metric f (toChart q))
  positive : AngularPositive (metric f (toChart q))
  affine : pdM (metric f) (toChart q) 1 0 0 = 0
  potential : Einstein.potential f (toChart q) 0 = 0

def TorsionFree (f : Slice → Value) (q : Slice) :=
  ∀ r ∈ screen 1 0, pdM (metric f) (toChart q) 1 0 r = 0

theorem Coherent.horizon (hc : Coherent w) (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hx : q.2.2 ∈ overlap i j)
    (h : Horizon (w j) (cover.change i j q)) :
    Horizon (w i) q := by
  have h₁ : Axes 1 0 := .inl ⟨rfl,rfl⟩
  have hh := (domain_mk _ _ _).mpr hx
  have hp := hc.pair hh
  have hd := pdM_pull h₁ hh (metric_smooth (hw i)) (metric_smooth (hw j)) (hc.germs hh).1
  have hu := transferred_unit hx h.block.unit
  rw [metric_transfer,pullMetric,change_mk] at hu
  constructor
  · rw [hp.1,pullMetric,change_mk]
    exact block_pull h₁ hh h.block hu
  · rw [hp.1,pullMetric,change_mk]
    exact positive_pull hx h.positive
  · rw [hd,affine_pull h₁ hh,change_mk]
    exact h.affine
  rw [hp.2,Rechart.pullOne_apply]
  simp [column h₁.flip hh,change_mk,h.potential]

theorem Coherent.torsionFree (hc : Coherent w) (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hx : q.2.2 ∈ overlap i j)
    (h : TorsionFree (w j) (cover.change i j q)) : TorsionFree (w i) q := by
  have h₁ : Axes 1 0 := .inl ⟨rfl,rfl⟩
  have hh := (domain_mk _ _ _).mpr hx
  have hd := pdM_pull h₁ hh (metric_smooth (hw i)) (metric_smooth (hw j)) (hc.germs hh).1
  rw [TorsionFree,hd,change_mk]
  exact screen_pull h₁ hh h

variable {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {S : Sources} {r : Bool → Slice → Value}

theorem horizon_core (h : Realized L R ν U V S r w) (hU : 0 < U) (hV : 0 < V)
    (ho : Icc 0 V ⊆ O) (hp : ScreenPositive 1 0 O D G)
    (he : DataEquations 1 0 ν O D G A)
    (hq : q ∈ slab U V (cover.common i i)) (hu : q.1 = 0) :
    Horizon (globalField w i) q := by
  have hh : toChart q ∈ LegStrip 1 0 O D := by
    refine ⟨hu,ho hq.2.1,?_⟩
    rw [from_to]
    exact L.covers i (subset_closure (cover.common_subset i i hq.2.2).1)
  have hf := globalField_fixed h hU hV hq .u hu
  have ht := hf.shift 0 (by decide)
  simp only [Face.t,Face.n,Face.opposite] at ht
  constructor
  · rw [hf.metric,paired,LegPatch.fields,metric_encode]
    exact L.block i _ hh
  · rw [hf.metric,paired,LegPatch.fields,metric_encode]
    exact hp i _ hh
  · rw [ht,paired,LegPatch.fields,metric_encode]
    exact L.affine i _ hh
  rw [hf.potential,paired,LegPatch.fields,potential_encode]
  exact (he i _ hh).2

theorem globalField_horizon (h : Realized L R ν U V S r w) (hU : 0 < U) (hV : 0 < V)
    (ho : Icc 0 V ⊆ O) (hp : ScreenPositive 1 0 O D G)
    (he : DataEquations 1 0 ν O D G A) (i : Bool)
    (hu : q.1 = 0) (hv : q.2.1 ∈ Icc 0 V) :
    Horizon (globalField w i) q := by
  obtain ⟨j,hj⟩ := core_covers (point i q.2.2)
  have hx : q.2.2 ∈ overlap i j := region_subset hj
  refine (globalField_coherent w).horizon (globalField_smooth h.physical.reduced.smooth) hx ?_
  exact horizon_core h hU hV ho hp he ⟨by
    change q.1 ∈ Icc 0 U;rw [hu];exact left_mem_Icc.mpr hU.le,
    hv,change_common (interior_subset hj)⟩ hu

theorem globalField_torsionFree (h : Realized L R ν U V S r w) (hU : 0 < U) (hV : 0 < V)
    (i : Bool) (hu : q.1 = 0) (hv : q.2.1 ∈ Icc 0 V)
    (hz : ∀ j, ∀ y ∈ cover.common j j, ∀ a ∈ screen 1 0,
      pdM (G j) (toChart (0,q.2.1,y)) 1 0 a = 0) :
    TorsionFree (globalField w i) q := by
  obtain ⟨j,hj⟩ := core_covers (point i q.2.2)
  have hx : q.2.2 ∈ overlap i j := region_subset hj
  refine (globalField_coherent w).torsionFree
    (globalField_smooth h.physical.reduced.smooth) hx ?_
  let z := cover.change i j q
  have hy : z.2.2 ∈ cover.common j j := change_common (interior_subset hj)
  have hu' : z.1 = 0 := hu
  have hh : z ∈ slab U V (cover.common j j) :=
    ⟨by rw [hu']; exact left_mem_Icc.mpr hU.le,hv,hy⟩
  have hf := globalField_fixed h hU hV hh .u hu'
  intro k hk
  have ht := hf.shift k (mem_screen.mp hk).1
  simp only [Face.t,Face.n,Face.opposite,paired,LegPatch.fields,metric_encode] at ht
  refine ht.trans ?_
  have he : (0,q.2.1,z.2.2) = z := by rw [← hu'];rfl
  have hd := hz j z.2.2 hy k hk
  rwa [he] at hd

end Global

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
