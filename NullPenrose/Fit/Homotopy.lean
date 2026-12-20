module

public import NullPenrose.Fit.Domain
public import NullPenrose.Fit.Kernels

/-!
# The fitting homotopy `𝓕_t` of `eq:map` for round-generator data

The Banach space of `thm:fit` is `𝒳₀ = ℝ × C⁰(𝕊², ℝ³)` (`ℝ × Fld`), the continuous fields on
the unit sphere with the sup norm, so `‖b‖ = max |b|`. The data are round generators: on the ray
`x` the coframe is `E = (s + u(x)) Id` with a continuous terminal radius `u` of mean `ū = ⟨u⟩`,
and the homotopy `E_t = (s + ū) Id + t(E - (s + ū) Id)` has terminal radius
`u_t = ū + t(u - ū)` (`FitData.ut`). For these data the moment of `eq:M` is real,
`𝒯_t⁺(x) = 𝒯⁺(u_t(x), a, |b(x)|)` (`DelayAndDegree.T0plus`), and `eq:homotopy`, `eq:map` read

`ζ = ⟨(𝒯_t⁺ - 1)/L⟩/⟨1/L⟩`, `𝒮 = (1 + ζ - 𝒯_t⁺)/L`,
`𝓕_t(a, b) = (a - ⟨c(a, |b|)⟩ + ū, G(2𝒮))`,

where `G` is the gradient part of `∂₊⁻¹` (`div G f = f - ⟨f⟩`, `curl G f = 0`), a compact linear
operator `C⁰ → C⁰` (`L^p → W^{1,p} ↪ C⁰` for `p > 2`). The construction is valid for any compact
linear `G` (`hodge`); its solution property only enters when a fixed point is read as a solution
of `H⁺ = 𝒮` (`Theorem12Fit`).

* `skyPt`, `avg`: the sky point of the coordinates `(θ, φ)` and the sky mean
  `⟨g⟩ = ∫ g ∂skyProb`, a continuous linear functional of norm `≤ 1`.
* The kernels are evaluated at the clamped parameters `max(a, ū/2)` and
  `min(|v|, κ max(a, ū/2))` (`aC`, `dC`); the clamps are inactive on `closure 𝒪_*`
  (`aC_eq`, `dC_eq`) and make every kernel globally continuous (`Kernels`).
* `Hom`: the homotopy, jointly continuous on `[0, 1] × 𝒳₀` (`continuous_uncurry_Hom`) and compact
  on `closure 𝒪_*` (`exists_compact_Hom`): the sources are uniformly bounded there
  (`norm_Sc_le`) and `G` is compact.
* **`lem:degree`**: `(ū, 0)` is fixed by `𝓕_0` (`Hom_zero_seed`) and
  `D(Id - 𝓕_0)(ū, 0) = Id` (`hasFDerivAt_seed`), from the quadratic bounds
  `|c(a, d) - a| ≤ 2d²/a`, `0 ≤ 𝒯⁺(ū, a, d) - 𝒯⁺(ū, a, 0) ≤ d²(39/a² + 9ū/a³)` and
  `1/L ≤ 2a` (every kernel is even in `b`).
* **`lem:apriori`, first step**: every fixed point in `closure 𝒪_*` has `ū ≤ a`, since `c ≤ a`
  (`ub_le_of_fixed`).
* `fixed_point_eqs`: a fixed point of `𝓕_t` in `closure 𝒪_*` satisfies `⟨c⟩ = ū`,
  `b = G(2𝒮)`, `eq:homotopy` and `⟨𝒮⟩ = 0`, with the unclamped kernels.
-/

@[expose] public section

namespace NullPenrose.Fit

noncomputable section

open Real MeasureTheory Set Filter Topology Function
open NullPenrose.Schwarzschild NullPenrose.DelayAndDegree NullPenrose.SphereCalculus

/-! ## 1. Fields on the sky and the sky mean -/

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `𝕊² ⊂ ℝ³`. -/
abbrev Sph := Metric.sphere (0 : E3) 1

/-- Continuous fields on the sky, with the sup norm `‖b‖ = max |b|`. -/
abbrev Fld := C(Sph, E3)

/-- Continuous functions on the sky. -/
abbrev SF := C(Sph, ℝ)

lemma norm_toLp_nVec (θ φ : ℝ) : ‖(WithLp.toLp 2 (nVec θ φ) : E3)‖ = 1 := by
  have h2 : ‖(WithLp.toLp 2 (nVec θ φ) : E3)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have := nVec_dot_self (θ := θ) (φ := φ)
    rw [dot3] at this
    nlinarith [this]
  rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_one]

/-- The sky point `n(θ, φ)`. -/
def skyPt (ω : ℝ × ℝ) : Sph :=
  ⟨WithLp.toLp 2 (nVec ω.1 ω.2), mem_sphere_zero_iff_norm.2 (norm_toLp_nVec _ _)⟩

lemma continuous_skyPt : Continuous skyPt :=
  ((PiLp.continuous_toLp 2 _).comp continuous_nVec).subtype_mk _

lemma skyPt_coe (ω : ℝ × ℝ) : ((skyPt ω : Sph) : E3) = WithLp.toLp 2 (nVec ω.1 ω.2) := rfl

instance : Nonempty Sph := ⟨skyPt (0, 0)⟩

lemma integrable_comp_skyPt (g : SF) : Integrable (fun ω => g (skyPt ω)) skyProb :=
  integrable_skyProb (g.continuous.comp continuous_skyPt).continuousOn

/-- **The sky mean** `⟨g⟩ = ∫ g(n(θ, φ)) dskyProb`. -/
def avg (g : SF) : ℝ := ∫ ω, g (skyPt ω) ∂skyProb

lemma avg_add (g h : SF) : avg (g + h) = avg g + avg h :=
  integral_add (integrable_comp_skyPt g) (integrable_comp_skyPt h)

lemma avg_smul (c : ℝ) (g : SF) : avg (c • g) = c * avg g := by
  unfold avg
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

lemma avg_sub (g h : SF) : avg (g - h) = avg g - avg h :=
  integral_sub (integrable_comp_skyPt g) (integrable_comp_skyPt h)

lemma avg_const (c : ℝ) : avg (ContinuousMap.const Sph c) = c := by
  unfold avg; simp

lemma avg_mono {g h : SF} (hgh : ∀ x, g x ≤ h x) : avg g ≤ avg h :=
  integral_mono (integrable_comp_skyPt g) (integrable_comp_skyPt h) fun _ => hgh _

lemma abs_avg_le (g : SF) : |avg g| ≤ ‖g‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := skyProb) (f := fun ω => g (skyPt ω))
    (C := ‖g‖) (Eventually.of_forall fun _ => g.norm_coe_le_norm _)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

lemma avg_le_of_le {g : SF} {C : ℝ} (h : ∀ x, g x ≤ C) : avg g ≤ C := by
  have := avg_mono (g := g) (h := ContinuousMap.const Sph C) h
  rwa [avg_const] at this

lemma le_avg_of_le {g : SF} {C : ℝ} (h : ∀ x, C ≤ g x) : C ≤ avg g := by
  have := avg_mono (g := ContinuousMap.const Sph C) (h := g) h
  rwa [avg_const] at this

/-- The sky mean as a continuous linear functional. -/
def avgL : SF →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun := avg, map_add' := avg_add, map_smul' := avg_smul } 1
    fun g => by rw [one_mul, Real.norm_eq_abs]; exact abs_avg_le g

lemma continuous_avg : Continuous avg := avgL.continuous

/-! ## 2. Data of the fit -/

/-- **Round-generator data of class `𝒟` and the parameters of `𝒪_*`.** `u` is the terminal
radius on the sky (`E = (s + u) Id`), `ub = ⟨u⟩ > 0`; `A` and `κ < d_c(1)` are the size of
`𝒪_* = {ub/2 < a < 2A, ‖b‖ < κ a}`, `κ = √(1 - δ_*/2) d_c(1)` for the gap `δ_*` of
`lem:apriori`. -/
structure FitData where
  ub : ℝ
  A : ℝ
  κ : ℝ
  u : SF
  hub : 0 < ub
  hA : ub ≤ A
  hκ0 : 0 < κ
  hκ : κ < dc 1
  havg : avg u = ub

namespace FitData

variable (X : FitData)

/-- `𝒪_*` of the data. -/
abbrev O : Set (ℝ × Fld) := Ostar X.ub X.A X.κ

/-- The clamped scale `max(a, ū/2)`. -/
def aC (a : ℝ) : ℝ := max a (X.ub / 2)

/-- The clamped impact `min(|v|, κ max(a, ū/2))`. -/
def dC (a : ℝ) (v : E3) : ℝ := min ‖v‖ (X.κ * X.aC a)

lemma aC_pos (a : ℝ) : 0 < X.aC a := lt_of_lt_of_le (by linarith [X.hub]) (le_max_right _ _)

lemma dC_nonneg (a : ℝ) (v : E3) : 0 ≤ X.dC a v :=
  le_min (norm_nonneg _) (mul_nonneg X.hκ0.le (X.aC_pos a).le)

lemma dC_le_norm (a : ℝ) (v : E3) : X.dC a v ≤ ‖v‖ := min_le_left _ _

lemma dC_le (a : ℝ) (v : E3) : X.dC a v ≤ X.κ * X.aC a := min_le_right _ _

lemma subcrit_clamp (a : ℝ) (v : E3) : Subcrit (X.aC a) (X.dC a v) :=
  ⟨X.aC_pos a, X.dC_nonneg a v, by
    rw [dc_eq_mul]
    exact lt_of_le_of_lt (X.dC_le a v) (mul_lt_mul_of_pos_right X.hκ (X.aC_pos a))⟩

lemma mem_Sub2_clamp (a : ℝ) (v : E3) : (X.aC a, X.dC a v) ∈ Sub2 :=
  ⟨X.aC_pos a, by rw [abs_of_nonneg (X.dC_nonneg a v)]; exact (X.subcrit_clamp a v).hd⟩

lemma continuous_clamp : Continuous fun q : ℝ × E3 => (X.aC q.1, X.dC q.1 q.2) :=
  (continuous_fst.max continuous_const).prodMk (continuous_snd.norm.min
    (continuous_const.mul (continuous_fst.max continuous_const)))

lemma aC_eq {a : ℝ} (ha : X.ub / 2 ≤ a) : X.aC a = a := max_eq_left ha

lemma dC_eq {a : ℝ} {v : E3} (ha : X.ub / 2 ≤ a) (hv : ‖v‖ ≤ X.κ * a) : X.dC a v = ‖v‖ := by
  unfold dC; rw [X.aC_eq ha]; exact min_eq_left hv

/-- The clamped intercept `c(a, |v|)`. -/
def cK (a : ℝ) (v : E3) : ℝ := intercept (X.aC a) (X.dC a v)

/-- The clamped kernel `L(a, |v|)`. -/
def LK (a : ℝ) (v : E3) : ℝ := Lker (X.aC a) (X.dC a v)

/-- The clamped trace moment `𝒯⁺(w, a, |v|)` of the round generator with terminal radius `w`. -/
def TK (w a : ℝ) (v : E3) : ℝ := T0plus w (X.aC a) (X.dC a v)

lemma continuous_cK : Continuous fun q : ℝ × E3 => X.cK q.1 q.2 :=
  continuousOn_intercept.comp_continuous X.continuous_clamp fun q => X.mem_Sub2_clamp q.1 q.2

lemma continuous_LK : Continuous fun q : ℝ × E3 => X.LK q.1 q.2 :=
  continuousOn_Lker.comp_continuous X.continuous_clamp fun q => X.mem_Sub2_clamp q.1 q.2

lemma continuous_TK : Continuous fun q : ℝ × ℝ × E3 => X.TK q.1 q.2.1 q.2.2 := by
  have hc : Continuous fun q : ℝ × ℝ × E3 => (q.1, X.aC q.2.1, X.dC q.2.1 q.2.2) :=
    continuous_fst.prodMk (X.continuous_clamp.comp continuous_snd)
  exact continuousOn_T0plus.comp_continuous hc fun q => ⟨mem_univ _, X.mem_Sub2_clamp _ _⟩

lemma LK_pos (a : ℝ) (v : E3) : 0 < X.LK a v := (X.subcrit_clamp a v).Lker_pos

lemma inv_LK_le (a : ℝ) (v : E3) : 1 / X.LK a v ≤ 2 * X.aC a := by
  have h := (X.subcrit_clamp a v).Lker_ge
  have hL := X.LK_pos a v
  have ha := X.aC_pos a
  unfold LK at hL ⊢
  rw [div_le_iff₀ hL]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

lemma cK_le (a : ℝ) (v : E3) : X.cK a v ≤ X.aC a := (X.subcrit_clamp a v).intercept_le

/-- The terminal radius `u_t = ū + t(u - ū)` along the homotopy. -/
def ut (t : ℝ) (x : Sph) : ℝ := X.ub + t * (X.u x - X.ub)

lemma continuous_ut : Continuous fun q : ℝ × Sph => X.ut q.1 q.2 := by
  unfold ut; exact continuous_const.add (continuous_fst.mul
    ((X.u.continuous.comp continuous_snd).sub continuous_const))

lemma abs_ut_le {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : Sph) : |X.ut t x| ≤ 2 * X.ub + ‖X.u‖ := by
  unfold ut
  have h1 : |X.u x| ≤ ‖X.u‖ := by rw [← Real.norm_eq_abs]; exact X.u.norm_coe_le_norm x
  have hub := X.hub
  rw [abs_le] at h1 ⊢
  constructor <;> nlinarith [ht.1, ht.2]

/-! ## 3. The pointwise sources and their curried forms -/

/-- Parameters `(t, a, b)`. -/
abbrev Par := ℝ × ℝ × Fld

lemma continuous_evalPar : Continuous fun q : Par × Sph => q.1.2.2 q.2 :=
  (continuous_snd.comp (continuous_snd.comp continuous_fst)).eval continuous_snd

/-- `𝒯_t⁺(x)` at the parameters. -/
def Tpt (q : Par × Sph) : ℝ := X.TK (X.ut q.1.1 q.2) q.1.2.1 (q.1.2.2 q.2)

/-- `L(x)` at the parameters. -/
def Lpt (q : Par × Sph) : ℝ := X.LK q.1.2.1 (q.1.2.2 q.2)

/-- `c(x)` at the parameters. -/
def cpt (q : Par × Sph) : ℝ := X.cK q.1.2.1 (q.1.2.2 q.2)

lemma continuous_Tpt : Continuous X.Tpt := by
  have h : Continuous fun q : Par × Sph => (X.ut q.1.1 q.2, q.1.2.1, q.1.2.2 q.2) :=
    (X.continuous_ut.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_evalPar)
  exact X.continuous_TK.comp h

lemma continuous_Lpt : Continuous X.Lpt :=
  X.continuous_LK.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
    continuous_evalPar)

lemma continuous_cpt : Continuous X.cpt :=
  X.continuous_cK.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
    continuous_evalPar)

lemma Lpt_pos (q : Par × Sph) : 0 < X.Lpt q := X.LK_pos _ _

/-- `(𝒯⁺ - 1)/L`. -/
def QTpt (q : Par × Sph) : ℝ := (X.Tpt q - 1) / X.Lpt q

/-- `1/L`. -/
def ILpt (q : Par × Sph) : ℝ := 1 / X.Lpt q

lemma continuous_QTpt : Continuous X.QTpt :=
  (X.continuous_Tpt.sub continuous_const).div X.continuous_Lpt fun q => (X.Lpt_pos q).ne'

lemma continuous_ILpt : Continuous X.ILpt :=
  continuous_const.div X.continuous_Lpt fun q => (X.Lpt_pos q).ne'

/-- The curried `(𝒯⁺ - 1)/L`. -/
def QTc : C(Par, SF) := ContinuousMap.curry ⟨X.QTpt, X.continuous_QTpt⟩

/-- The curried `1/L`. -/
def ILc : C(Par, SF) := ContinuousMap.curry ⟨X.ILpt, X.continuous_ILpt⟩

/-- The curried intercept. -/
def Cc : C(Par, SF) := ContinuousMap.curry ⟨X.cpt, X.continuous_cpt⟩

lemma QTc_apply (z : Par) (x : Sph) : X.QTc z x = X.QTpt (z, x) := rfl
lemma ILc_apply (z : Par) (x : Sph) : X.ILc z x = X.ILpt (z, x) := rfl
lemma Cc_apply (z : Par) (x : Sph) : X.Cc z x = X.cpt (z, x) := rfl

lemma avg_ILc_pos (z : Par) : 0 < avg (X.ILc z) := by
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_univ (X := Sph)).exists_isMinOn univ_nonempty
    (X.ILc z).continuous.continuousOn
  have hpos : 0 < X.ILc z x₀ := by
    rw [ILc_apply]; unfold ILpt; exact one_div_pos.2 (X.Lpt_pos _)
  exact lt_of_lt_of_le hpos (le_avg_of_le fun x => hx₀ (mem_univ x))

/-- **`eq:homotopy`**: `ζ = ⟨(𝒯_t⁺ - 1)/L⟩/⟨1/L⟩`. -/
def zeta (z : Par) : ℝ := avg (X.QTc z) / avg (X.ILc z)

lemma continuous_zeta : Continuous X.zeta :=
  (continuous_avg.comp X.QTc.continuous).div (continuous_avg.comp X.ILc.continuous)
    fun z => (X.avg_ILc_pos z).ne'

lemma zeta_mul (z : Par) : X.zeta z * avg (X.ILc z) = avg (X.QTc z) := by
  unfold zeta; field_simp [(X.avg_ILc_pos z).ne']

/-- The source `𝒮 = (1 + ζ - 𝒯_t⁺)/L`. -/
def Spt (q : Par × Sph) : ℝ := (1 + X.zeta q.1 - X.Tpt q) / X.Lpt q

lemma continuous_Spt : Continuous X.Spt :=
  ((continuous_const.add (X.continuous_zeta.comp continuous_fst)).sub X.continuous_Tpt).div
    X.continuous_Lpt fun q => (X.Lpt_pos q).ne'

/-- The curried source. -/
def Sc : C(Par, SF) := ContinuousMap.curry ⟨X.Spt, X.continuous_Spt⟩

lemma Sc_apply (z : Par) (x : Sph) : X.Sc z x = X.Spt (z, x) := rfl

/-- **`⟨𝒮⟩ = 0`**: the choice of `ζ` makes the source mean-zero. -/
theorem avg_Sc (z : Par) : avg (X.Sc z) = 0 := by
  have e2 : X.Sc z = (1 + X.zeta z) • X.ILc z - X.QTc z - X.ILc z := by
    ext x
    simp only [Sc_apply, ILc_apply, QTc_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, Spt, ILpt, QTpt]
    have := X.Lpt_pos (z, x)
    field_simp
    ring
  rw [e2, avg_sub, avg_sub, avg_smul]
  have := X.zeta_mul z
  linarith

/-! ## 4. The homotopy -/

/-- **The fitting homotopy (`eq:map`)**:
`𝓕_t(a, b) = (a - ⟨c(a, |b|)⟩ + ū, G(2𝒮_t(a, b)))`. -/
def Hom (G : SF →L[ℝ] Fld) (t : ℝ) (p : ℝ × Fld) : ℝ × Fld :=
  (p.1 - avg (X.Cc (t, p.1, p.2)) + X.ub, G ((2 : ℝ) • X.Sc (t, p.1, p.2)))

lemma continuous_uncurry_Hom (G : SF →L[ℝ] Fld) : Continuous (uncurry (X.Hom G)) := by
  have hz : Continuous fun q : ℝ × (ℝ × Fld) => ((q.1, q.2.1, q.2.2) : Par) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_fst.comp continuous_snd).sub
      (continuous_avg.comp (X.Cc.continuous.comp hz))).add continuous_const
  · exact G.continuous.comp ((X.Sc.continuous.comp hz).const_smul (2 : ℝ))

/-! ### Uniform bounds on `closure 𝒪_*` -/

/-- The parameters of `closure 𝒪_*` at times in `[0, 1]`. -/
def ParBox : Set Par := {z | z.1 ∈ Icc (0:ℝ) 1 ∧ X.ub / 2 ≤ z.2.1 ∧ z.2.1 ≤ 2 * X.A ∧
  ‖z.2.2‖ ≤ X.κ * z.2.1}

/-- The compact range of the pointwise arguments `(u_t, a, b(x))` over `ParBox`. -/
def ArgBox : Set (ℝ × ℝ × E3) :=
  Icc (-(2 * X.ub + ‖X.u‖)) (2 * X.ub + ‖X.u‖) ×ˢ (Icc (X.ub / 2) (2 * X.A) ×ˢ
    Metric.closedBall (0 : E3) (X.κ * (2 * X.A)))

lemma isCompact_ArgBox : IsCompact X.ArgBox :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

lemma arg_mem {z : Par} (hz : z ∈ X.ParBox) (x : Sph) :
    (X.ut z.1 x, z.2.1, z.2.2 x) ∈ X.ArgBox := by
  obtain ⟨ht, h1, h2, h3⟩ := hz
  refine ⟨abs_le.1 (X.abs_ut_le ht x), ⟨h1, h2⟩, ?_⟩
  rw [mem_closedBall_zero_iff]
  calc ‖z.2.2 x‖ ≤ ‖z.2.2‖ := z.2.2.norm_coe_le_norm x
    _ ≤ X.κ * z.2.1 := h3
    _ ≤ X.κ * (2 * X.A) := mul_le_mul_of_nonneg_left h2 X.hκ0.le

/-- Bounds `|𝒯⁺| ≤ BT`, `|c| ≤ BC`, `L ≤ BL` on `ArgBox`. -/
lemma exists_kernel_bounds : ∃ BT BC BL : ℝ, 0 ≤ BT ∧ 0 ≤ BC ∧ 0 < BL ∧
    ∀ q ∈ X.ArgBox, |X.TK q.1 q.2.1 q.2.2| ≤ BT ∧ |X.cK q.2.1 q.2.2| ≤ BC ∧
      X.LK q.2.1 q.2.2 ≤ BL := by
  obtain ⟨BT, hBT⟩ := X.isCompact_ArgBox.exists_bound_of_continuousOn
    X.continuous_TK.continuousOn
  obtain ⟨BC, hBC⟩ := X.isCompact_ArgBox.exists_bound_of_continuousOn
    (X.continuous_cK.comp (continuous_snd : Continuous fun q : ℝ × ℝ × E3 => q.2)).continuousOn
  obtain ⟨BL, hBL⟩ := X.isCompact_ArgBox.exists_bound_of_continuousOn
    (X.continuous_LK.comp (continuous_snd : Continuous fun q : ℝ × ℝ × E3 => q.2)).continuousOn
  refine ⟨max BT 0, max BC 0, max BL 0 + 1, le_max_right _ _, le_max_right _ _, by positivity,
    fun q hq => ⟨?_, ?_, ?_⟩⟩
  · have := hBT q hq; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  · have := hBC q hq; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  · have := hBL q hq
    rw [Real.norm_eq_abs] at this
    have := le_abs_self (X.LK q.2.1 q.2.2)
    simp only [comp_apply] at *
    linarith [le_max_left BL 0]

/-- **Uniform bound of the sources on `closure 𝒪_*`.** -/
theorem exists_bounds :
    ∃ M₁ MS : ℝ, 0 ≤ MS ∧ ∀ z ∈ X.ParBox, |avg (X.Cc z)| ≤ M₁ ∧ ‖X.Sc z‖ ≤ MS := by
  obtain ⟨BT, BC, BL, hBT0, hBC0, hBL0, hB⟩ := X.exists_kernel_bounds
  set W := 4 * X.A
  have hW : 0 ≤ W := by simp only [W]; linarith [X.hub, X.hA]
  refine ⟨BC, (1 + (BT + 1) * W * BL + BT) * W, by positivity, fun z hz => ⟨?_, ?_⟩⟩
  · refine (abs_avg_le _).trans ?_
    refine (ContinuousMap.norm_le _ hBC0).2 fun x => ?_
    rw [Cc_apply, Real.norm_eq_abs]
    exact (hB _ (X.arg_mem hz x)).2.1
  · have hz' := hz
    obtain ⟨ht, h1, h2, h3⟩ := hz'
    have hIL : ∀ x, X.ILc z x ≤ W := fun x => by
      rw [ILc_apply]
      unfold ILpt Lpt
      refine (X.inv_LK_le _ _).trans ?_
      rw [X.aC_eq h1]; linarith
    have hILpos : ∀ x, 0 < X.ILc z x := fun x => by
      rw [ILc_apply]; exact one_div_pos.2 (X.Lpt_pos _)
    have hILlow : ∀ x, 1 / BL ≤ X.ILc z x := fun x => by
      rw [ILc_apply]
      unfold ILpt
      exact one_div_le_one_div_of_le (X.Lpt_pos _) (hB _ (X.arg_mem hz x)).2.2
    have hQT : ∀ x, |X.QTc z x| ≤ (BT + 1) * W := fun x => by
      rw [QTc_apply]
      unfold QTpt
      rw [abs_div, abs_of_pos (X.Lpt_pos _), div_eq_mul_one_div]
      have hT := (hB _ (X.arg_mem hz x)).1
      have h1' : |X.Tpt (z, x) - 1| ≤ BT + 1 := by
        have := abs_sub (X.Tpt (z, x)) 1; rw [abs_one] at this
        exact this.trans (by unfold Tpt; linarith)
      have h2' := hIL x
      rw [ILc_apply] at h2'
      unfold ILpt at h2'
      exact mul_le_mul h1' h2' (one_div_pos.2 (X.Lpt_pos _)).le (by linarith)
    have hζ : |X.zeta z| ≤ (BT + 1) * W * BL := by
      unfold zeta
      have hden : 1 / BL ≤ avg (X.ILc z) := le_avg_of_le hILlow
      have hnum : |avg (X.QTc z)| ≤ (BT + 1) * W := by
        refine (abs_avg_le _).trans ((ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_)
        rw [Real.norm_eq_abs]; exact hQT x
      have hpos := X.avg_ILc_pos z
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |avg (X.QTc z)| ≤ (BT + 1) * W := hnum
        _ = (BT + 1) * W * BL * (1 / BL) := by field_simp
        _ ≤ (BT + 1) * W * BL * avg (X.ILc z) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    rw [Sc_apply, Real.norm_eq_abs]
    unfold Spt
    rw [abs_div, abs_of_pos (X.Lpt_pos _), div_eq_mul_one_div]
    have hT := (hB _ (X.arg_mem hz x)).1
    have hnum : |1 + X.zeta z - X.Tpt (z, x)| ≤ 1 + (BT + 1) * W * BL + BT := by
      have := abs_sub (1 + X.zeta z) (X.Tpt (z, x))
      have := abs_add_le (1 : ℝ) (X.zeta z)
      rw [abs_one] at this
      unfold Tpt at *
      linarith
    have h2' := hIL x
    rw [ILc_apply] at h2'
    unfold ILpt at h2'
    exact mul_le_mul hnum h2' (one_div_pos.2 (X.Lpt_pos _)).le (by positivity)

lemma mem_ParBox {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {p : ℝ × Fld} (hp : p ∈ closure X.O) :
    ((t, p.1, p.2) : Par) ∈ X.ParBox := by
  obtain ⟨h1, h2, h3⟩ := closure_Ostar_subset hp
  exact ⟨ht, h1, h2, h3⟩

/-- **`𝓕_t` is compact on `closure 𝒪_*`**: its values lie in the compact set
`[-M, M] × closure(G(closedBall 0 (2M_S)))`. -/
theorem exists_compact_Hom {G : SF →L[ℝ] Fld} (hG : IsCompactOperator G) :
    ∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (X.Hom G t) (closure X.O) K := by
  obtain ⟨M₁, MS, hMS, hM⟩ := X.exists_bounds
  set M := 2 * X.A + M₁ + X.ub
  refine ⟨Icc (-M) M ×ˢ closure (G '' Metric.closedBall 0 (2 * MS)),
    isCompact_Icc.prod (hG.isCompact_closure_image_closedBall _), fun t ht p hp => ?_⟩
  have hz := X.mem_ParBox ht hp
  obtain ⟨-, h1, h2, -⟩ := hz
  obtain ⟨hc, hS⟩ := hM _ (X.mem_ParBox ht hp)
  refine ⟨?_, subset_closure ⟨_, ?_, rfl⟩⟩
  · have := abs_le.1 hc
    have hub := X.hub
    constructor <;> simp only [Hom, M] <;> linarith
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
    linarith

/-! ## 5. `lem:degree`: the round seed and the linearization -/

lemma Tpt_seed (a : ℝ) (x : Sph) :
    X.Tpt ((0, a, 0), x) = T0plus X.ub (X.aC a) 0 := by
  unfold Tpt TK ut dC
  simp only [zero_mul, add_zero, ContinuousMap.zero_apply, norm_zero]
  rw [min_eq_left (mul_nonneg X.hκ0.le (X.aC_pos a).le)]

/-- **`𝓕_0(ū, 0) = (ū, 0)`**: at zero impact `c = a = ū`, `𝒯₀⁺ = 1`, `ζ = 0` and `𝒮 = 0`. -/
theorem Hom_zero_seed (G : SF →L[ℝ] Fld) : X.Hom G 0 (X.ub, 0) = (X.ub, 0) := by
  have hub := X.hub
  have haC : X.aC X.ub = X.ub := X.aC_eq (by linarith)
  have hT : ∀ x, X.Tpt ((0, X.ub, 0), x) = 1 := fun x => by
    rw [Tpt_seed, haC, T0plus_zero, roundT_eq hub]; ring
  have hQT : X.QTc (0, X.ub, 0) = 0 := by
    ext x; rw [QTc_apply]; unfold QTpt; rw [hT]; simp
  have hζ : X.zeta (0, X.ub, 0) = 0 := by unfold zeta; rw [hQT]; simp [avg]
  have hS : X.Sc (0, X.ub, 0) = 0 := by
    ext x; rw [Sc_apply]; unfold Spt; rw [hT, hζ]; simp
  have hc : X.Cc (0, X.ub, 0) = ContinuousMap.const Sph X.ub := by
    ext x
    rw [Cc_apply]
    unfold cpt cK dC
    simp only [ContinuousMap.zero_apply, norm_zero, ContinuousMap.const_apply]
    rw [min_eq_left (mul_nonneg X.hκ0.le (X.aC_pos _).le), haC, intercept_zero]
  simp only [Hom, hS, hc, avg_const, smul_zero, map_zero]
  ext <;> simp

/-- A map vanishing at `x₀` with a quadratic bound near `x₀` has Fréchet derivative `0` there. -/
lemma hasFDerivAt_zero_of_sq {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {R : E → F'} {x₀ : E} {C : ℝ} (h0 : R x₀ = 0)
    (hb : ∀ᶠ x in 𝓝 x₀, ‖R x‖ ≤ C * ‖x - x₀‖ ^ 2) : HasFDerivAt R (0 : E →L[ℝ] F') x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hb' : ∀ᶠ h in 𝓝 (0 : E), ‖R (x₀ + h)‖ ≤ C * ‖h‖ ^ 2 := by
    have : Tendsto (fun h : E => x₀ + h) (𝓝 0) (𝓝 x₀) := by
      simpa using (tendsto_const_nhds (x := x₀)).add (tendsto_id (x := 𝓝 (0 : E)))
    filter_upwards [this.eventually hb] with h hh
    simpa using hh
  have hO : (fun h => R (x₀ + h) - R x₀ - (0 : E →L[ℝ] F') h) =O[𝓝 0] fun h => ‖h‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C (hb'.mono fun h hh => ?_)
    simpa [h0] using hh
  exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (by norm_num))

/-- The remainder `(ū, 0) - 𝓕_0(a, b) = (⟨c⟩ - a, -G(2𝒮))` is quadratic in `(a - ū, b)`. -/
theorem seed_remainder_bound (G : SF →L[ℝ] Fld) :
    ∀ᶠ p in 𝓝 ((X.ub, 0) : ℝ × Fld),
      ‖((X.ub, 0) : ℝ × Fld) - X.Hom G 0 p‖ ≤
        max (8 / (3 * X.ub)) (‖G‖ * (2 * (272 / (3 * X.ub ^ 2) * (5 * X.ub / 2)))) *
          ‖p - (X.ub, 0)‖ ^ 2 := by
  have hub := X.hub
  have hball : ∀ᶠ p in 𝓝 ((X.ub, 0) : ℝ × Fld), ‖p - (X.ub, 0)‖ < X.ub / 4 :=
    (continuous_id.sub continuous_const).norm.continuousAt.eventually
      (Iio_mem_nhds (by simp; linarith))
  filter_upwards [hball] with p hp
  obtain ⟨a, b⟩ := p
  have hpn : ‖((a, b) : ℝ × Fld) - (X.ub, 0)‖ = max |a - X.ub| ‖b‖ := by
    rw [Prod.norm_def]; simp [Real.norm_eq_abs]
  rw [hpn] at hp ⊢
  have ha1 : |a - X.ub| < X.ub / 4 := lt_of_le_of_lt (le_max_left _ _) hp
  have hb1 : ‖b‖ < X.ub / 4 := lt_of_le_of_lt (le_max_right _ _) hp
  have ha2 := abs_lt.1 ha1
  have ha3 : 3 * X.ub / 4 < a := by linarith
  have ha0 : 0 < a := by linarith
  have haC : X.aC a = a := X.aC_eq (by linarith)
  set B := ‖b‖ with hBdef
  have hB0 : 0 ≤ B := norm_nonneg _
  have hBp : B ≤ max |a - X.ub| B := le_max_right _ _
  -- the impact at each sky point
  have hd : ∀ x, X.dC a (b x) ≤ B := fun x =>
    (X.dC_le_norm a (b x)).trans (b.norm_coe_le_norm x)
  have hda : ∀ x, X.dC a (b x) ≤ a := fun x => by linarith [hd x]
  have hS : ∀ x, Subcrit a (X.dC a (b x)) := fun x => by
    have := X.subcrit_clamp a (b x); rwa [haC] at this
  -- the intercept
  have hcx : ∀ x, |X.Cc (0, a, b) x - a| ≤ 8 / (3 * X.ub) * B ^ 2 := fun x => by
    rw [Cc_apply]
    unfold cpt cK
    simp only [haC]
    have h1 := (hS x).delay_quadratic (hda x)
    have h2 := (hS x).intercept_le
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hdd : X.dC a (b x) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (X.dC_nonneg a (b x)) (hd x) 2
    calc a - intercept a (X.dC a (b x)) ≤ 2 * X.dC a (b x) ^ 2 / a := h1
      _ ≤ 2 * B ^ 2 / (3 * X.ub / 4) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) ha3.le
      _ = 8 / (3 * X.ub) * B ^ 2 := by field_simp; ring
  have hc : |avg (X.Cc (0, a, b)) - a| ≤ 8 / (3 * X.ub) * B ^ 2 := by
    have e : avg (X.Cc (0, a, b)) - a = avg (X.Cc (0, a, b) - ContinuousMap.const Sph a) := by
      rw [avg_sub, avg_const]
    rw [e]
    refine (abs_avg_le _).trans ((ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_)
    rw [ContinuousMap.sub_apply, ContinuousMap.const_apply, Real.norm_eq_abs]
    exact hcx x
  -- the moment
  set T₀ := 1 + (X.ub - a) / (2 * a) with hT₀
  set Cτ := 272 / (3 * X.ub ^ 2)
  have hτ : ∀ x, 0 ≤ X.Tpt ((0, a, b), x) - T₀ ∧
      X.Tpt ((0, a, b), x) - T₀ ≤ Cτ * B ^ 2 := fun x => by
    unfold Tpt TK ut
    simp only [zero_mul, add_zero, haC]
    have h := T0plus_sub_le (hS x) (hda x) hub.le
    rw [T0plus_zero, roundT_eq ha0] at h
    refine ⟨h.1, h.2.trans ?_⟩
    have hdd : X.dC a (b x) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (X.dC_nonneg a (b x)) (hd x) 2
    have hk : 39 / a ^ 2 + 9 * X.ub / a ^ 3 ≤ Cτ := by
      have e1 : 39 / a ^ 2 ≤ 39 / (3 * X.ub / 4) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by positivity) ha3.le 2)
      have e2 : 9 * X.ub / a ^ 3 ≤ 9 * X.ub / (3 * X.ub / 4) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) ha3.le 3)
      have e3 : 39 / (3 * X.ub / 4) ^ 2 + 9 * X.ub / (3 * X.ub / 4) ^ 3 = Cτ := by
        simp only [Cτ]; field_simp; ring
      linarith
    calc X.dC a (b x) ^ 2 * (39 / a ^ 2 + 9 * X.ub / a ^ 3) ≤ B ^ 2 * Cτ :=
          mul_le_mul hdd hk (by positivity) (by positivity)
      _ = Cτ * B ^ 2 := mul_comm _ _
  -- `ζ - (T₀ - 1) ∈ [0, Cτ B²]`
  have hILpos : ∀ x, 0 < X.ILc (0, a, b) x := fun x => by
    rw [ILc_apply]; exact one_div_pos.2 (X.Lpt_pos _)
  have hζ : 0 ≤ X.zeta (0, a, b) - (T₀ - 1) ∧ X.zeta (0, a, b) - (T₀ - 1) ≤ Cτ * B ^ 2 := by
    have hpos := X.avg_ILc_pos (0, a, b)
    have hm := X.zeta_mul (0, a, b)
    have hsplit : X.QTc (0, a, b) = (T₀ - 1) • X.ILc (0, a, b) +
        (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) := by abel
    have hτL : ∀ x, 0 ≤ (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) x ∧
        (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) x ≤ (Cτ * B ^ 2) * X.ILc (0, a, b) x :=
      fun x => by
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, QTc_apply,
        ILc_apply, QTpt, ILpt]
      have hL := X.Lpt_pos ((0, a, b), x)
      have e : (X.Tpt ((0, a, b), x) - 1) / X.Lpt ((0, a, b), x) -
          (T₀ - 1) * (1 / X.Lpt ((0, a, b), x)) =
          (X.Tpt ((0, a, b), x) - T₀) * (1 / X.Lpt ((0, a, b), x)) := by field_simp; ring
      rw [e]
      have hp : 0 < 1 / X.Lpt ((0, a, b), x) := one_div_pos.2 hL
      exact ⟨mul_nonneg (hτ x).1 hp.le, mul_le_mul_of_nonneg_right (hτ x).2 hp.le⟩
    have hA1 : 0 ≤ avg (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) :=
      le_avg_of_le fun x => (hτL x).1
    have hA2 : avg (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) ≤
        (Cτ * B ^ 2) * avg (X.ILc (0, a, b)) := by
      rw [← avg_smul]
      exact avg_mono fun x => by
        rw [ContinuousMap.smul_apply, smul_eq_mul]; exact (hτL x).2
    have hQ : avg (X.QTc (0, a, b)) = (T₀ - 1) * avg (X.ILc (0, a, b)) +
        avg (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) := by
      conv_lhs => rw [hsplit]
      rw [avg_add, avg_smul]
    have key : (X.zeta (0, a, b) - (T₀ - 1)) * avg (X.ILc (0, a, b)) =
        avg (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) := by
      rw [sub_mul, hm, hQ]; ring
    constructor
    · by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg hpos
      linarith
    · by_contra hneg
      push Not at hneg
      have := mul_lt_mul_of_pos_right hneg hpos
      linarith
  -- the source
  have hSx : ∀ x, |X.Sc (0, a, b) x| ≤ Cτ * B ^ 2 * (5 * X.ub / 2) := fun x => by
    rw [Sc_apply]
    unfold Spt
    have hL := X.Lpt_pos ((0, a, b), x)
    have hinv : 1 / X.Lpt ((0, a, b), x) ≤ 5 * X.ub / 2 := by
      have := X.inv_LK_le a (b x)
      rw [haC] at this
      unfold Lpt
      linarith
    have e : 1 + X.zeta (0, a, b) - X.Tpt ((0, a, b), x) =
        (X.zeta (0, a, b) - (T₀ - 1)) - (X.Tpt ((0, a, b), x) - T₀) := by ring
    rw [e, abs_div, abs_of_pos hL, div_eq_mul_one_div]
    have hab : |(X.zeta (0, a, b) - (T₀ - 1)) - (X.Tpt ((0, a, b), x) - T₀)| ≤ Cτ * B ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hζ.1, hζ.2, (hτ x).1, (hτ x).2]
    exact mul_le_mul hab hinv (by positivity) (by positivity)
  have hSn : ‖X.Sc (0, a, b)‖ ≤ Cτ * B ^ 2 * (5 * X.ub / 2) :=
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
      rw [Real.norm_eq_abs]; exact hSx x
  have hGn : ‖G ((2:ℝ) • X.Sc (0, a, b))‖ ≤ ‖G‖ * (2 * (Cτ * (5 * X.ub / 2))) * B ^ 2 := by
    calc ‖G ((2:ℝ) • X.Sc (0, a, b))‖ ≤ ‖G‖ * ‖(2:ℝ) • X.Sc (0, a, b)‖ := G.le_opNorm _
      _ = ‖G‖ * (2 * ‖X.Sc (0, a, b)‖) := by rw [norm_smul, Real.norm_two]
      _ ≤ ‖G‖ * (2 * (Cτ * B ^ 2 * (5 * X.ub / 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ = ‖G‖ * (2 * (Cτ * (5 * X.ub / 2))) * B ^ 2 := by ring
  -- assemble
  have hB2 : B ^ 2 ≤ max |a - X.ub| B ^ 2 := pow_le_pow_left₀ hB0 hBp 2
  set K := max (8 / (3 * X.ub)) (‖G‖ * (2 * (Cτ * (5 * X.ub / 2))))
  have hK1 : 8 / (3 * X.ub) ≤ K := le_max_left _ _
  have hK2 : ‖G‖ * (2 * (Cτ * (5 * X.ub / 2))) ≤ K := le_max_right _ _
  have hKpos : 0 ≤ K := le_trans (by positivity) hK1
  rw [Prod.norm_def]
  simp only [Hom, Prod.fst_sub, Prod.snd_sub, zero_sub, norm_neg, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · have e : X.ub - (a - avg (X.Cc (0, a, b)) + X.ub) = avg (X.Cc (0, a, b)) - a := by ring
    rw [e]
    calc |avg (X.Cc (0, a, b)) - a| ≤ 8 / (3 * X.ub) * B ^ 2 := hc
      _ ≤ K * max |a - X.ub| B ^ 2 := mul_le_mul hK1 hB2 (by positivity) hKpos
  · calc ‖G ((2:ℝ) • X.Sc (0, a, b))‖ ≤ ‖G‖ * (2 * (Cτ * (5 * X.ub / 2))) * B ^ 2 := hGn
      _ ≤ K * max |a - X.ub| B ^ 2 := mul_le_mul hK2 hB2 (by positivity) hKpos

/-- **`lem:degree`, the linearization**: `D(Id - 𝓕_0)(ū, 0) = Id`. -/
theorem hasFDerivAt_seed (G : SF →L[ℝ] Fld) :
    HasFDerivAt (fun p => p - X.Hom G 0 p) (ContinuousLinearMap.id ℝ (ℝ × Fld)) (X.ub, 0) := by
  set p₀ : ℝ × Fld := (X.ub, 0)
  have hR : HasFDerivAt (fun p => p₀ - X.Hom G 0 p) (0 : (ℝ × Fld) →L[ℝ] (ℝ × Fld)) p₀ :=
    hasFDerivAt_zero_of_sq (by rw [X.Hom_zero_seed G, sub_self]) (X.seed_remainder_bound G)
  have hlin : HasFDerivAt (fun p : ℝ × Fld => p - p₀) (ContinuousLinearMap.id ℝ (ℝ × Fld)) p₀ :=
    (hasFDerivAt_id p₀).sub_const p₀
  have := hlin.add hR
  rw [add_zero] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  show p - X.Hom G 0 p = (p - p₀) + (p₀ - X.Hom G 0 p)
  abel

/-! ## 6. Fixed points -/

/-- On `closure 𝒪_*` the clamps are inactive. -/
lemma clamp_eq {a : ℝ} {b : Fld} (hp : (a, b) ∈ closure X.O) (x : Sph) :
    X.aC a = a ∧ X.dC a (b x) = ‖b x‖ := by
  obtain ⟨h1, -, h3⟩ := closure_Ostar_subset hp
  exact ⟨X.aC_eq h1, X.dC_eq h1 ((b.norm_coe_le_norm x).trans h3)⟩

lemma subcrit_of_closure {a : ℝ} {b : Fld} (hp : (a, b) ∈ closure X.O) (x : Sph) :
    Subcrit a ‖b x‖ := by
  have h := X.subcrit_clamp a (b x)
  rwa [(X.clamp_eq hp x).1, (X.clamp_eq hp x).2] at h

/-- **`lem:apriori`, first step**: at a fixed point `ū ≤ a`, since `c ≤ a` on every ray. -/
theorem ub_le_of_fixed {G : SF →L[ℝ] Fld} {t : ℝ} {p : ℝ × Fld} (hp : p ∈ closure X.O)
    (hfix : X.Hom G t p = p) : X.ub ≤ p.1 := by
  have h1 := congrArg Prod.fst hfix
  simp only [Hom] at h1
  have hc : avg (X.Cc (t, p.1, p.2)) = X.ub := by linarith
  rw [← hc]
  refine avg_le_of_le fun x => ?_
  rw [Cc_apply]
  unfold cpt
  have hp' : (p.1, p.2) ∈ closure X.O := hp
  have := X.cK_le p.1 (p.2 x)
  rwa [(X.clamp_eq hp' x).1] at this

/-- **A fixed point of `𝓕_t` in `closure 𝒪_*` solves the fitting problem** with the unclamped
kernels `c(a, |b|)`, `L(a, |b|)`, `𝒯⁺(u_t, a, |b|)`: `⟨c⟩ = ū`, `b = G(2𝒮)`,
`ζ ⟨1/L⟩ = ⟨(𝒯⁺ - 1)/L⟩` (`eq:homotopy`) and `⟨𝒮⟩ = 0`. -/
theorem fixed_point_eqs {G : SF →L[ℝ] Fld} {t a : ℝ} {b : Fld} (hp : (a, b) ∈ closure X.O)
    (hfix : X.Hom G t (a, b) = (a, b)) :
    avg (X.Cc (t, a, b)) = X.ub ∧ b = G ((2 : ℝ) • X.Sc (t, a, b)) ∧
      X.zeta (t, a, b) * avg (X.ILc (t, a, b)) = avg (X.QTc (t, a, b)) ∧
      avg (X.Sc (t, a, b)) = 0 ∧
      (∀ x, X.Cc (t, a, b) x = intercept a ‖b x‖) ∧
      (∀ x, X.ILc (t, a, b) x = 1 / Lker a ‖b x‖) ∧
      (∀ x, X.QTc (t, a, b) x = (T0plus (X.ut t x) a ‖b x‖ - 1) / Lker a ‖b x‖) ∧
      ∀ x, X.Sc (t, a, b) x =
        (1 + X.zeta (t, a, b) - T0plus (X.ut t x) a ‖b x‖) / Lker a ‖b x‖ := by
  have h1 := congrArg Prod.fst hfix
  have h2 := congrArg Prod.snd hfix
  simp only [Hom] at h1 h2
  have hc : avg (X.Cc (t, a, b)) = X.ub := by linarith
  have e := X.clamp_eq hp
  refine ⟨hc, h2.symm, X.zeta_mul _, X.avg_Sc _, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_⟩
  · rw [Cc_apply]; unfold cpt cK; rw [(e x).1, (e x).2]
  · rw [ILc_apply]; unfold ILpt Lpt LK; rw [(e x).1, (e x).2]
  · rw [QTc_apply]; unfold QTpt Tpt Lpt TK LK; rw [(e x).1, (e x).2]
  · rw [Sc_apply]; unfold Spt Tpt Lpt TK LK; rw [(e x).1, (e x).2]

end FitData

end

end NullPenrose.Fit
