module

public import NullPenrose.Uniformization.FGAlignment
public import NullPenrose.Uniformization.MeasuredBoundary

/-!
# AdS boundary charges from the physical cut geometry

The angular sky is the normalized round measure. The measured density
uses Gaussian curvature, the physical null first variations, and the
divergence and norm of the computed normal connection. For every smooth
null graph and every aligned uniformization these measurements supply all
inputs of the boundary limit, with no scalar expansion hypotheses.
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
open Matrix NullPenrose.SphereGreenOperator
open NullPenrose.FiniteInequality

/-- A family of cut functions can be treated as continuous sky observables.
Outside the valid collar the input radius is kept fixed in that collar. -/
lemma Regular.along {f : Scalar} (hf : Regular f) (φ : ℝ → Sph ≃ₜ Sph) :
    ∃ F : ℝ → C(Sph,ℝ), ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x, F z x = f (cut z ((φ z).symm x)) := by
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf.coe_cut
  change 0 < a at ha
  let r (z : ℝ) := if z ∈ Ioo 0 a then z else a / 2
  have hr (z : ℝ) : r z ∈ Ioo 0 a := by
    unfold r
    split
    · assumption
    · exact ⟨by linarith,by linarith⟩
  let F (z : ℝ) : C(Sph,ℝ) :=
    ⟨fun x => f (cut (r z) ((φ (r z)).symm x)),
      (show Continuous (fun x => f (cut (r z) x)) from h (hr z)).comp
        (φ (r z)).symm.continuous⟩
  refine ⟨F,?_⟩
  filter_upwards [Ioo_mem_nhdsGT ha] with z hz
  intro x
  change f (cut (r z) ((φ (r z)).symm x)) = _
  rw [show r z = z by unfold r; exact ite_eq_left hz]

def directionMap : C(Sph,Fit.E3) := ⟨Subtype.val,continuous_subtype_val⟩

lemma directionMap_unit (x : Sph) : ‖directionMap x‖ ≤ 1 := by
  have hx : dist (x:Fit.E3) 0 = 1 := x.property
  rw [dist_zero_right] at hx
  exact hx.le

namespace Data
variable {A : Data}

/-- The physical combination F_τ + ν, with ν fixed by the clock. -/
def flux (A : Data) (τ : ℝ) (p : X) : ℝ :=
  contract A.qInv A.Ric p / 2 + A.mean A.ell p * A.mean A.inward p / 2 +
    A.divergence (fun q => A.qInv q *ᵥ A.Z q) p +
    τ * (A.Z p ⬝ᵥ A.qInv p *ᵥ A.Z p) + 1 / A.L ^ 2

lemma flux_eq (hn : A.IsNull) :
    ∀ᶠ p in collar, ∀ τ, A.flux τ p =
      fgFlux τ p.1 (A.T p) (A.timeTrace p) (A.gauss p) (A.divZ p) (A.normSq p) / A.L ^ 2 := by
  filter_upwards [A.expansion_product,divZ_eq hn] with p hp hd
  intro τ
  have hL := A.length
  rw [eq_div_iff (pow_ne_zero 2 hL.ne'),mul_comm,flux,fgFlux,← normal,
    ← hp,gauss_eq,hd,normSq_eq]
  field_simp

/-- Aligned angular variables. These are obtained from the physical compact
metric by `uniformization`. The charges below are independent of the choice. -/
structure Atlas (A : Data) where
  scale : ℝ → C(Sph,ℝ)
  angle : ℝ → Sph ≃ₜ Sph
  aligned : ∃ C > 0, ∀ᶠ z in 𝓝[>] (0:ℝ),
    (∀ x, 0 < scale z x ∧ |scale z x - (1 - z ^ 2 / 4)| ≤ C * z ^ 3) ∧
    (∀ x, dist ((angle z).symm x) x ≤ C * z ^ 3) ∧
    AdS.Conformal (A.compact z) (scale z) (angle z)

theorem atlas_exists (hn : A.IsNull) : Nonempty A.Atlas := by
  obtain ⟨C,hC,r,φ,h⟩ := uniformization hn
  exact ⟨⟨r,φ,C,hC,h⟩⟩

/-- The ambient time coefficient on the constant-time wall. -/
def boundaryTT (A : Data) : C(Sph,ℝ) :=
  ⟨fun x => A.Htt (pt x),(A.boundary_regular A.tt_smooth).continuous⟩

namespace Atlas
variable (B : A.Atlas)

/-- Physical radius of the cut in the aligned angular variables. -/
def radius (z : ℝ) (x : Sph) : ℝ := A.L * B.scale z x / z

def point (z : ℝ) (x : Sph) : X := cut z ((B.angle z).symm x)

/-- Physical mass density of the cut in its own uniformizing coordinates. -/
def density (τ z : ℝ) (x : Sph) : ℝ := B.radius z x ^ 3 * A.flux τ (B.point z x)

theorem conformal :
    ∀ᶠ z in 𝓝[>] (0:ℝ), A.Uniformizes z (B.radius z) (B.angle z) ∧
      ∀ x, 0 < B.radius z x := by
  obtain ⟨C,_,h⟩ := B.aligned
  filter_upwards [h,A.physical_uniformizes,self_mem_nhdsWithin] with z hz hφ hp
  exact ⟨hφ _ _ hz.2.2,fun x => div_pos (mul_pos A.length (hz.1 x).1) hp⟩

/-- Matching of the intermediate measured fields to the physical graph.
The next construction derives this relation. -/
structure Matches (B : A.Atlas) (Y : FGCuts Sph) : Prop where
  length : Y.L = A.L
  aspect : Y.Htt = A.boundaryTT
  radius : Y.scale = B.scale
  cuts : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x, Y.T z x = A.T (B.point z x) ∧
    Y.U z x = A.timeTrace (B.point z x) ∧ Y.K z x = A.gauss (B.point z x) ∧
    Y.D z x = A.divZ (B.point z x) ∧ Y.Z z x = A.normSq (B.point z x)

/-- The leading coefficient is evaluated on the boundary sky. Its
displacement under the finite angular change costs two additional powers. -/
lemma trace_bound (hn : A.IsNull) :
    ∃ C > (0:ℝ), ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x,
      |A.T (B.point z x) - (-2 * z + 3 * z ^ 2 * A.boundaryTT x)| ≤ C * z ^ 3 := by
  obtain ⟨J,hJ,hφ⟩ := B.aligned
  obtain ⟨L,hL,hℓ⟩ := A.Htt_lipschitz
  obtain ⟨M,hM,ht⟩ := (trace_expansion hn).err.bound
  refine ⟨M + 3 * L * J,by positivity,?_⟩
  filter_upwards [hφ,eventually_collar.mp ht,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
    with z h hz h₀
  intro x
  let y := (B.angle z).symm x
  have he : |A.boundaryTT y - A.boundaryTT x| ≤ L * (J * z ^ 3) :=
    (hℓ y x).trans (mul_le_mul_of_nonneg_left (h.2.1 x) hL.le)
  have hsq := pow_le_one₀ h₀.1.le h₀.2.le (n := 2)
  have hd := (mul_le_mul_of_nonneg_left he (show 0 ≤ 3 * z ^ 2 by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 3) hsq)
      (by have := h₀.1; positivity))
  have hu : |A.T (B.point z x) - (-2 * z + 3 * z ^ 2 * A.boundaryTT y)| ≤ M * z ^ 3 :=
    hz y
  rw [show A.T (B.point z x) - (-2 * z + 3 * z ^ 2 * A.boundaryTT x) =
      A.T (B.point z x) - (-2 * z + 3 * z ^ 2 * A.boundaryTT y) +
        3 * z ^ 2 * (A.boundaryTT y - A.boundaryTT x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 3 * z ^ 2 by positivity)]
  exact (add_le_add hu hd).trans_eq (by ring)

theorem measurements (hn : A.IsNull) : ∃ Y : FGCuts Sph, B.Matches Y := by
  obtain ⟨T,ht⟩ := A.smooth_T.along B.angle
  obtain ⟨U,hu⟩ := (timeTrace_order hn).reg.along B.angle
  obtain ⟨K,hk⟩ := (gauss_order hn).left.along B.angle
  obtain ⟨D,hd⟩ := (divZ_order hn).reg.along B.angle
  obtain ⟨Z,hz⟩ := (normSq_order hn).reg.along B.angle
  obtain ⟨a,ha,ha'⟩ := B.aligned
  obtain ⟨b,hb,hb'⟩ := B.trace_bound hn
  obtain ⟨c,hc,hc'⟩ := ((timeTrace_order hn).lower (by decide : 3 ≤ 4)).bound
  obtain ⟨d,hD,hd'⟩ := (gauss_order hn).err.bound
  obtain ⟨e,he,he'⟩ := (divZ_order hn).bound
  obtain ⟨f,hf,hf'⟩ := ((normSq_order hn).lower (by decide : 4 ≤ 6)).bound
  let C := a + b + c + d + e + f
  have hall : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x,
      (0 < B.scale z x ∧ |B.scale z x - (1 - z ^ 2 / 4)| ≤ C * z ^ 3) ∧
      |T z x - (-2 * z + 3 * z ^ 2 * A.boundaryTT x)| ≤ C * z ^ 3 ∧
      |U z x| ≤ C * z ^ 3 ∧ |K z x - z ^ 2| ≤ C * z ^ 4 ∧ |D z x| ≤ C * z ^ 4 ∧
      (0 ≤ Z z x ∧ Z z x ≤ C * z ^ 4) := by
    filter_upwards [ht,hu,hk,hd,hz,ha',hb',eventually_collar.mp hc',eventually_collar.mp hd',
      eventually_collar.mp he',eventually_collar.mp hf',eventually_collar.mp A.normSq_ge,
      self_mem_nhdsWithin] with z hT hU hK hD' hZ h₁ h₂ h₃ h₄ h₅ h₆ h₇ hp
    change 0 < z at hp
    intro x
    let y := (B.angle z).symm x
    have mul {r : ℝ} (k : ℕ) (h : r ≤ C) : r * z ^ k ≤ C * z ^ k :=
      mul_le_mul_of_nonneg_right h (by positivity)
    rw [hT,hU,hK,hD',hZ]
    exact ⟨⟨(h₁.1 x).1,(h₁.1 x).2.trans (mul 3 (by unfold C; linarith))⟩,
      (h₂ x).trans (mul 3 (by unfold C; linarith)),
      (h₃ y).trans (mul 3 (by unfold C; linarith)),
      (h₄ y).trans (mul 4 (by unfold C; linarith)),
      (h₅ y).trans (mul 4 (by unfold C; linarith)),h₇ y,
      (le_abs_self _).trans ((h₆ y).trans (mul 4 (by unfold C; linarith)))⟩
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  let Y : FGCuts Sph := {
    L := A.L
    z₀ := min δ 1
    C := C
    Htt := A.boundaryTT
    scale := B.scale
    T := T
    U := U
    K := K
    D := D
    Z := Z
    hL := A.length
    hz₀ := lt_min hδ zero_lt_one
    hz₀1 := min_le_right _ _
    hC := by unfold C; positivity
    hscale := fun _ h₀ x => (h ⟨h₀.1,h₀.2.trans_le (min_le_left _ _)⟩ x).1
    hT := fun _ h₀ x => (h ⟨h₀.1,h₀.2.trans_le (min_le_left _ _)⟩ x).2.1
    hU := fun _ h₀ x => (h ⟨h₀.1,h₀.2.trans_le (min_le_left _ _)⟩ x).2.2.1
    hK := fun _ h₀ x => (h ⟨h₀.1,h₀.2.trans_le (min_le_left _ _)⟩ x).2.2.2.1
    hD := fun _ h₀ x => (h ⟨h₀.1,h₀.2.trans_le (min_le_left _ _)⟩ x).2.2.2.2.1
    hZ := fun _ h₀ x => (h ⟨h₀.1,h₀.2.trans_le (min_le_left _ _)⟩ x).2.2.2.2.2 }
  refine ⟨Y,rfl,rfl,rfl,?_⟩
  filter_upwards [ht,hu,hk,hd,hz] with z hT hU hK hD' hZ
  exact fun x => ⟨hT x,hU x,hK x,hD' x,hZ x⟩

lemma Matches.flux {B : A.Atlas} {Y : FGCuts Sph} (hm : B.Matches Y) (hn : A.IsNull) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ τ x, Y.flux τ z x = A.flux τ (B.point z x) := by
  filter_upwards [hm.cuts,eventually_collar.mp (flux_eq hn)] with z h he
  intro τ x
  obtain ⟨ht,hu,hk,hd,hz⟩ := h x
  rw [FGCuts.flux,ht,hu,hk,hd,hz,hm.length]
  exact (he ((B.angle z).symm x) τ).symm

lemma Matches.density {B : A.Atlas} {Y : FGCuts Sph} (hm : B.Matches Y) (hn : A.IsNull) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ τ, Y.density τ z = B.density τ z := by
  filter_upwards [hm.flux hn] with z h
  intro τ
  funext x
  rw [FGCuts.density,hm.length,hm.radius,h]
  rfl

/-- The measured end entering the charge calculation exists, and its
mass density equals the density of the physical graph on the collar. -/
theorem geometric_end (hn : A.IsNull) (τ : ℝ) :
    ∃ Y : FGCuts Sph, B.Matches Y ∧
      ∀ᶠ z in 𝓝[>] (0:ℝ),
        (Y.toFGEnd skyMeasure directionMap directionMap_unit τ).dens z = B.density τ z := by
  obtain ⟨Y,hm⟩ := B.measurements hn
  refine ⟨Y,hm,?_⟩
  filter_upwards [hm.density hn] with z hz
  rw [← Y.density_eq,hz]

/-- Uniform expansion of the physical observable, after angular alignment. -/
theorem flux_expansion (hn : A.IsNull) (τ : ℝ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x,
      |A.L ^ 2 * A.flux τ (B.point z x) - 3 / 2 * z ^ 3 * A.Htt (pt x)| ≤ C * z ^ 4 := by
  obtain ⟨Y,hm⟩ := B.measurements hn
  refine ⟨fConst Y.C ‖A.boundaryTT‖ τ,?_⟩
  filter_upwards [hm.flux hn,Ioo_mem_nhdsGT Y.hz₀] with z hz h
  intro x
  have he := Y.flux_expansion τ h x
  rw [hz,hm.length,hm.aspect] at he
  exact he

theorem continuous_density (hn : A.IsNull) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ τ, Continuous (B.density τ z) := by
  obtain ⟨Y,hm⟩ := B.measurements hn
  filter_upwards [hm.density hn] with z hz
  intro τ
  rw [← hz]
  exact (((continuous_const.mul (Y.scale z).continuous).div_const z).pow 3).mul
    (Y.continuous_flux τ z)

theorem integrable_density (hn : A.IsNull) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ τ, Integrable (B.density τ z) skyMeasure ∧
      Integrable (fun x => B.density τ z x • (x:Fit.E3)) skyMeasure := by
  filter_upwards [B.continuous_density hn] with z h
  intro τ
  exact ⟨(h τ).integrable_of_hasCompactSupport (.of_compactSpace _),
    ((h τ).smul continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)⟩

/-- Charge measured on a finite cut. The sky measure is dΩ/(4π). -/
def energy (τ z : ℝ) : ℝ := 1/2 * ∫ x, B.density τ z x ∂skyMeasure
def dipole (τ z : ℝ) : Fit.E3 := (1/2:ℝ) • ∫ x, B.density τ z x • (x:Fit.E3) ∂skyMeasure

end Atlas

def boundaryEnergy (A : Data) : ℝ :=
  3 * A.L / 4 * ∫ x, A.Htt (pt x) ∂skyMeasure

def boundaryDipole (A : Data) : Fit.E3 :=
  (3 * A.L / 4) • ∫ x, A.Htt (pt x) • (x:Fit.E3) ∂skyMeasure

namespace Atlas
variable (B : A.Atlas)

/-- The two limits in the AdS boundary formula for every fixed real τ. -/
theorem boundary_charge (hn : A.IsNull) (τ : ℝ) :
    Tendsto (B.energy τ) (𝓝[>] 0) (𝓝 A.boundaryEnergy) ∧
    Tendsto (B.dipole τ) (𝓝[>] 0) (𝓝 A.boundaryDipole) := by
  obtain ⟨Y,hm⟩ := B.measurements hn
  obtain ⟨he,hd⟩ := Y.boundary_charge skyMeasure directionMap directionMap_unit τ
  rw [hm.length,hm.aspect] at he hd
  constructor
  · refine he.congr' ?_
    filter_upwards [hm.density hn] with z hz
    dsimp only [energy]
    rw [hz]
  · refine hd.congr' ?_
    filter_upwards [hm.density hn] with z hz
    dsimp only [dipole]
    rw [hz]
    rfl

end Atlas

/-- A null sheet with smooth constant-time arrival admits aligned physical
cut coordinates and all its charges converge to the same four-vector. -/
theorem boundary_limit (hn : A.IsNull) :
    ∃ B : A.Atlas,
      (∀ᶠ z in 𝓝[>] (0:ℝ), A.Uniformizes z (B.radius z) (B.angle z) ∧
        (∀ x, 0 < B.radius z x) ∧ ∀ τ, Integrable (B.density τ z) skyMeasure) ∧
      ∀ τ : ℝ,
        Tendsto (B.energy τ) (𝓝[>] 0) (𝓝 A.boundaryEnergy) ∧
        Tendsto (B.dipole τ) (𝓝[>] 0) (𝓝 A.boundaryDipole) := by
  obtain ⟨B⟩ := atlas_exists hn
  refine ⟨B,?_,B.boundary_charge hn⟩
  filter_upwards [B.conformal,B.integrable_density hn] with z h hi
  exact ⟨h.1,h.2,fun τ => (hi τ).1⟩

end Data

end NullPenrose.Uniformization.FG
end
