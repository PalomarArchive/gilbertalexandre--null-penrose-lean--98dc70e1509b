module

public import NullPenrose.Characteristic.QuasilinearUpperAffine
public import NullPenrose.Restart.CornerActualCongrNormal

/-!
# Construction of the transverse geodesic leg
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.TransverseFamily Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open scoped Matrix.Norms.Operator

variable {g : Spacetime → Mat} {x : Plane} {L R : LegJet Spacetime}
  {z : Parameters} {s : Face} {U : Slice → Spacetime} {i : Bool}

open GaugeData.Leg NullPenrose.Curvature

namespace LegJet

/-- The adapted null frame and affine parameter of a prescribed leg. -/
structure Directed (L : LegJet Spacetime) (g : Spacetime → Mat) (z : Parameters) : Prop where
  smooth : L.Smooth z
  metric : Gauge.Regular g (L.point z)
  adapted : L.Adapted g z
  affine : HasDerivAt (fun t => L.tangent (t,z.2))
    (-transport g (L.point z) (L.tangent z) (L.tangent z)) z.1

theorem corner (h : ∀ᶠ t in 𝓝 (0:ℝ), L.Directed g (t,x)) : L.Corner g x := by
  have h0 := h.self_of_nhds
  exact ⟨h0.smooth,h0.metric,h0.affine,h.mono fun _ ht => ht.adapted.opposite.null,
    h.mono fun _ ht => ht.adapted.normalized,
    fun _ => h.mono fun _ ht => ht.adapted.opposite.orthogonal _⟩

def start (L : LegJet Spacetime) (x : Plane) := L.point (0,x)
def speed (L : LegJet Spacetime) (x : Plane) := L.normal (0,x)
def other (L : LegJet Spacetime) (x : Plane) := L.tangent (0,x)

theorem initial_screen (h : L.Smooth (0,x)) :
    fderiv ℝ L.start x = screenMap L.point (0,x) := by
  ext w k
  exact congrFun (initial_deriv (X := L.start) h.point (fun _ => rfl) w).symm k

theorem dual_immersion {G : Mat} {v T : Spacetime} {A : Plane →L[ℝ] Spacetime}
    (h : IsUnit (Normal.dual G v T A)) : Function.Injective A := by
  rw [Normal.dual,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,Matrix.det_transpose,
    isUnit_iff_ne_zero] at h
  have hu : IsUnit (Normal.frame v T A) := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact left_ne_zero_of_mul h
  intro w z hw
  have hw' : ![w 0,w 1] = w := by ext i; fin_cases i <;> rfl
  have hz' : ![z 0,z 1] = z := by ext i; fin_cases i <;> rfl
  have he : Normal.frame v T A *ᵥ ![0,0,w 0,w 1] = Normal.frame v T A *ᵥ ![0,0,z 0,z 1] := by
    rw [Normal.frame_mul,Normal.frame_mul]
    change (0:ℝ) • v + (0:ℝ) • T + A ![w 0,w 1] = (0:ℝ) • v + (0:ℝ) • T + A ![z 0,z 1]
    rw [hw',hz',hw]
  have ha := Matrix.mulVec_injective_iff_isUnit.mpr hu he
  ext i
  fin_cases i
  · exact congrFun ha 2
  · exact congrFun ha 3

variable {D : Set Spacetime} {K K₀ : Set Plane} {ε δ : ℝ}
  {V : Parameters → Spacetime}

structure Transversal (L R : LegJet Spacetime) (g : Spacetime → Mat)
    (D : Set Spacetime) (K K₀ : Set Plane) (ε δ : ℝ) (V : Parameters → Spacetime) : Prop where
  positive : 0 < δ
  size : δ < ε
  subset : K ⊆ interior K₀
  family : Family g D L.start L.speed K₀ R.point V ε
  opposite : Opposite g R.point V L.other K R.normal δ
  directed : ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ K, R.Directed g (t,x)

theorem Transversal.initial (h : L.Transversal R g D K K₀ ε δ V)
    (hx : x ∈ K) : R.point (0,x) = L.point (0,x) :=
  h.family.initial x (interior_subset (h.subset hx))

theorem Transversal.tangent (h : L.Transversal R g D K K₀ ε δ V)
    (hx : x ∈ K) : R.tangent (0,x) = L.normal (0,x) := by
  have he := h.positive.trans h.size
  have h₀ : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr h.positive,h.positive⟩
  have hx' := interior_subset (h.subset hx)
  exact ((along (h.directed 0 h₀ x hx).smooth.point).unique
    (h.family.tangent 0 ⟨neg_lt_zero.mpr he,he⟩ x hx')).trans (h.family.velocity _ hx')

theorem Transversal.paired (h : L.Transversal R g D K K₀ ε δ V)
    (hx : x ∈ interior K) (hl : ∀ᶠ y in 𝓝 ((0:ℝ),x), L.Directed g y) :
    L.Paired R g x := by
  have hh : ∀ᶠ y in 𝓝 x, y ∈ K := mem_interior_iff_mem_nhds.mp hx
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioo (-δ) δ :=
    isOpen_Ioo.eventually_mem ⟨neg_lt_zero.mpr h.positive,h.positive⟩
  exact ⟨corner ((continuous_id.prodMk continuous_const).continuousAt.eventually hl),
    corner (ht.mono fun _ hu => h.directed _ hu x (interior_subset hx)),
    hh.mono fun _ hy => (h.initial hy).symm,
    hh.mono fun _ hy => (h.opposite.initial _ hy).symm,
    hh.mono fun _ hy => h.tangent hy,
    ((continuous_const.prodMk continuous_id).continuousAt.eventually hl).mono fun _ hy =>
      hy.adapted.normalized⟩

set_option maxHeartbeats 650000 in
theorem transverse_exists {Ω : Set Plane} (hD : IsOpen D)
    (hg : ∀ p ∈ D, Gauge.SmoothAt g p) (hs : ∀ p ∈ D, (g p)ᵀ = g p)
    (hu : ∀ p ∈ D, IsUnit (g p)) (hΩ : IsOpen Ω) (hl : ∀ x ∈ Ω, L.Directed g (0,x))
    (hi : ∀ x ∈ Ω, L.start x ∈ D)
    (hk₀ : IsCompact K₀) (hK₀ : K₀ ⊆ Ω) (hk : IsCompact K) (hK : K ⊆ interior K₀) :
    ∃ R ε δ V, L.Transversal R g D K K₀ ε δ V := by
  have hK' : K ⊆ K₀ := hK.trans interior_subset
  have hT (x : Plane) (hx : x ∈ K) : ContDiffAt ℝ ∞ L.other x :=
    (hl x (hK₀ (hK' hx))).smooth.tangent.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hl' (x : Plane) (hx : x ∈ K) := hl x (hK₀ (hK' hx))
  have ht (x : Plane) (hx : x ∈ K) (w : Plane) :
      pair (g (L.start x)) (L.other x) (fderiv ℝ L.start x w) = 0 := by
    rw [initial_screen (hl' x hx).smooth]
    exact (hl' x hx).adapted.orthogonal w
  have hn (x : Plane) (hx : x ∈ K) (w : Plane) :
      pair (g (L.start x)) (L.speed x) (fderiv ℝ L.start x w) = 0 := by
    rw [initial_screen (hl' x hx).smooth]
    exact (hl' x hx).adapted.opposite.orthogonal w
  have hinj (x : Plane) (hx : x ∈ K) : Function.Injective (fderiv ℝ L.start x) := by
    rw [initial_screen (hl' x hx).smooth]
    exact (hl' x hx).adapted.immersion
  obtain ⟨Γ,V,ε,hε,hf⟩ := exists_family (X := L.start) (N := L.speed)
    hD hg hs hu hΩ (fun x hx =>
      (hl x hx).smooth.point.comp x (contDiffAt_const.prodMk contDiffAt_id))
    (fun x hx => (hl x hx).smooth.normal.comp x (contDiffAt_const.prodMk contDiffAt_id))
    hi (fun x hx => (hl x hx).adapted.opposite.null) hk₀ hK₀
  obtain ⟨M,δ,hδ,hδε,hm⟩ := hf.opposite hD hg hs hu hk hK hε hT
    (fun x hx => (hl' x hx).adapted.null) (fun x hx => (hl' x hx).adapted.normalized)
    ht hn hinj
  have h₀ : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hc (x : Plane) (hx : x ∈ K) :
      ContinuousAt (Normal.matrix g Γ V L.other) (0,x) :=
    (Normal.matrix_smooth (hg _ (hf.mem _ h₀ _ (hK' hx)))
      (hf.smooth _ h₀ _ (hK' hx)) (hf.regular _ h₀ _ (hK' hx)) (hT x hx)).continuousAt
  have hm₀ (x : Plane) (hx : x ∈ K) : IsUnit (Normal.matrix g Γ V L.other (0,x)) := by
    rw [Normal.matrix,hf.initial x (hK' hx),hf.velocity x (hK' hx),hf.initial_screen hε (hK hx)]
    exact Normal.dual_unit (hl' x hx).adapted.symm (hl' x hx).adapted.unit
      (hl' x hx).adapted.opposite.null (hn x hx)
      ⟨(hl' x hx).adapted.null,(hl' x hx).adapted.normalized,ht x hx⟩ (hinj x hx)
  obtain ⟨d,hd,hdδ,hdm⟩ := Normal.uniform_time hδ hk hc hm₀
  have hdε := hdδ.trans hδε
  have hd₁ : Ioo (-d) d ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hdδ.le) hdδ.le
  have hd₂ : Ioo (-d) d ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hdε.le) hdε.le
  let R : LegJet Spacetime := ⟨Γ,M⟩
  refine ⟨R,ε,d,V,hd,hdε,hK,hf,
    ⟨hm.initial,fun t h => hm.smooth t (hd₁ h),fun t h => hm.normal t (hd₁ h),
      fun t h => hm.unique t (hd₁ h)⟩,?_⟩
  intro t htd x hx
  have he := hd₂ htd
  have hx' := hK' hx
  have htx := hf.mem t he x hx'
  have hr := Gauge.regular_at (hg _ htx) ((hD.eventually_mem htx).mono hs) (hu _ htx)
  have htV (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : R.tangent (s,x) = V (s,x) :=
    (along (hf.smooth s hs x hx')).unique (hf.tangent s hs x hx')
  refine ⟨⟨hf.smooth t he x hx',hm.smooth t (hd₁ htd) x hx⟩,hr,?_,?_⟩
  · refine ⟨hs _ htx,hu _ htx,?_,?_,?_,dual_immersion (hdm t htd x hx)⟩
    · rw [htV t he]
      exact hf.null t he x hx'
    · rw [htV t he]
      exact fun w => (hf.angular t he x hx' w).trans (hn x hx w)
    rw [htV t he]
    exact hm.normal t (hd₁ htd) x hx
  change HasDerivAt (fun s => R.tangent (s,x))
    (-transport g (Γ (t,x)) (R.tangent (t,x)) (R.tangent (t,x))) t
  rw [htV t he,transport_eq hr]
  exact (hf.geodesic t he x hx').congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem he).mono htV)

end LegJet

end NullPenrose.Characteristic.Goursat.Crossing.Upper
