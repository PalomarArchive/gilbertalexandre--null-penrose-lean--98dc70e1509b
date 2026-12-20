module

public import NullPenrose.SkyDivergence
public import NullPenrose.Squares
public import NullPenrose.Picone
public import NullPenrose.Green

/-!
# One-break coframe transport and the instantiation of `SquaresHyp`

* **The break (`def:class` (D2), `lem:transport`).** A one-break coframe has an inner branch on
  `[0, T]` and an outer branch on `[T, ∞)`, continuous at the break, with the jump
  `[E'](T) = S E(T)` for a symmetric trace-free `S`. Since `r² = det E` and
  `cof E : (S E) = det E · tr S = 0`, the areal radius and its derivative are continuous across the
  break (`OneBreakCoframe.r_continuous`, `OneBreakCoframe.rprime_continuous`), although `E'` jumps.
  A non-degenerate witness with `S ≠ 0` is `exists_oneBreakCoframe_nondegenerate`.
* **Two-piece Picone (`thm:squares`, the remaining endpoint).** Because `r, r'` and the test field
  are continuous at the break, the Picone flux `δ |Y₀|²/f` has no jump there, and the integrated
  Picone identities on `[s₀, T]` and `[T, s₁]` glue (`picone_two_piece`).
* **The ray identities.** For concrete per-ray Dirichlet data (`RayDirichlet`) the capacity shift
  `𝒬(v̂) = 𝒬(v) + |ζ|²/L`, the Hermitian expansion of `𝒬(z - μv̂)` and the matter square of `𝒢`
  are proved (`RayDirichlet.capacity`, `RayDirichlet.expand`, `RayDirichlet.matter`).
* **`SquaresHyp` from a fitted cone.** A `FittedCone` over the concrete sky `skyProb`, with a
  concrete `C²` impact field `b` and the Schwarzschild kernels `c(a, |b|)`, `L(a, |b|)`,
  instantiates `Squares.SquaresHyp` (`FittedCone.squaresHyp`). The sphere input `divergence`
  (`SkyDivergence.sky_divergence_zero`), the integrability of `c` and of the divergence terms,
  and the `capacity`, `expand` and `matter` fields are proved. The fitting equations
  (`fit_mean`, `fit_plus`), the per-ray identities of `prop:first` and `prop:green`, the averaged
  flux identity `eq:crossG` and the integrated Picone identity remain fields of `FittedCone`.
  A compiled witness is `exists_fittedCone`.
-/

@[expose] public section

namespace NullPenrose.CoframeTransport

noncomputable section

open Real Complex MeasureTheory Set Filter Topology
open NullPenrose.Matrix2x2 NullPenrose.Squares NullPenrose.SphereCalculus
  NullPenrose.SkyDivergence NullPenrose.Schwarzschild

/-! ## The break -/

/-- `cof E : (S E) = det E · tr S`. -/
lemma frob_cof_mul (E S : M2) : frob (cof E) (S * E) = E.det * (S 0 0 + S 1 1) := by
  rw [frob_apply, Matrix.det_fin_two]
  simp [cof, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- A symmetric trace-free jump does not change the derivative of the determinant. -/
lemma frob_cof_symTF {E S : M2} (hS : SymTF S) : frob (cof E) (S * E) = 0 := by
  rw [frob_cof_mul, hS.2, mul_zero]

/-- A one-break coframe near its break `T`: an inner branch on `[0, T]` and an outer branch on
`[T, ∞)` (each differentiable up to and slightly beyond the break), with `r² = det E`, `E`
continuous at `T` and `[E'](T) = S E(T)` for a symmetric trace-free `S` (`def:class` (D2)). -/
structure OneBreakCoframe where
  T : ℝ
  hT : 0 < T
  Ein : ℝ → M2
  Eout : ℝ → M2
  E'in : ℝ → M2
  E'out : ℝ → M2
  rin : ℝ → ℝ
  rout : ℝ → ℝ
  r1in : ℝ → ℝ
  r1out : ℝ → ℝ
  S : M2
  hS : SymTF S
  hEin : ∀ s ∈ Icc 0 T, ∀ i j, HasDerivAt (fun s => Ein s i j) (E'in s i j) s
  hEout : ∀ s ∈ Ici T, ∀ i j, HasDerivAt (fun s => Eout s i j) (E'out s i j) s
  hrin : ∀ s ∈ Icc 0 T, HasDerivAt rin (r1in s) s
  hrout : ∀ s ∈ Ici T, HasDerivAt rout (r1out s) s
  hrin_pos : ∀ s ∈ Icc 0 T, 0 < rin s
  hrout_pos : ∀ s ∈ Ici T, 0 < rout s
  hdet_in : ∀ s ∈ Icc 0 T, rin s ^ 2 = (Ein s).det
  hdet_out : ∀ s ∈ Ici T, rout s ^ 2 = (Eout s).det
  hcont : Ein T = Eout T
  hjump : E'out T = E'in T + S * Ein T

namespace OneBreakCoframe

variable (B : OneBreakCoframe)

lemma T_mem_Icc : B.T ∈ Icc 0 B.T := ⟨B.hT.le, le_rfl⟩

lemma T_mem_Ici : B.T ∈ Ici B.T := Set.mem_Ici.2 le_rfl

/-- `r` is continuous at the break. -/
theorem r_continuous : B.rin B.T = B.rout B.T := by
  have h1 := B.hdet_in B.T B.T_mem_Icc
  have h2 := B.hdet_out B.T B.T_mem_Ici
  rw [B.hcont, ← h2] at h1
  have p1 := B.hrin_pos B.T B.T_mem_Icc
  have p2 := B.hrout_pos B.T B.T_mem_Ici
  nlinarith [sq_nonneg (B.rin B.T - B.rout B.T)]

/-- `2 r r' = cof E : E'` from the inner side. -/
lemma inner_identity : 2 * B.rin B.T * B.r1in B.T = frob (cof (B.Ein B.T)) (B.E'in B.T) := by
  have hu : UniqueDiffWithinAt ℝ (Icc 0 B.T) B.T := uniqueDiffOn_Icc B.hT B.T B.T_mem_Icc
  have h1 : HasDerivWithinAt (fun s => B.rin s ^ 2) (2 * B.rin B.T * B.r1in B.T) (Icc 0 B.T)
      B.T := by
    have := ((B.hrin B.T B.T_mem_Icc).pow 2).hasDerivWithinAt (s := Icc 0 B.T)
    convert this using 1; push_cast; ring
  have h2 : HasDerivWithinAt (fun s => (B.Ein s).det) (frob (cof (B.Ein B.T)) (B.E'in B.T))
      (Icc 0 B.T) B.T :=
    (hasDerivAt_det (B.hEin B.T B.T_mem_Icc)).hasDerivWithinAt
  have h1' : HasDerivWithinAt (fun s => (B.Ein s).det) (2 * B.rin B.T * B.r1in B.T)
      (Icc 0 B.T) B.T :=
    h1.congr (fun s hs => (B.hdet_in s hs).symm) (B.hdet_in B.T B.T_mem_Icc).symm
  exact hu.eq_deriv _ h1' h2

/-- `2 r r' = cof E : E'` from the outer side. -/
lemma outer_identity : 2 * B.rout B.T * B.r1out B.T = frob (cof (B.Eout B.T)) (B.E'out B.T) := by
  have hu : UniqueDiffWithinAt ℝ (Ici B.T) B.T := uniqueDiffWithinAt_Ici B.T
  have h1 : HasDerivWithinAt (fun s => B.rout s ^ 2) (2 * B.rout B.T * B.r1out B.T) (Ici B.T)
      B.T := by
    have := ((B.hrout B.T B.T_mem_Ici).pow 2).hasDerivWithinAt (s := Ici B.T)
    convert this using 1; push_cast; ring
  have h2 : HasDerivWithinAt (fun s => (B.Eout s).det) (frob (cof (B.Eout B.T)) (B.E'out B.T))
      (Ici B.T) B.T :=
    (hasDerivAt_det (B.hEout B.T B.T_mem_Ici)).hasDerivWithinAt
  have h1' : HasDerivWithinAt (fun s => (B.Eout s).det) (2 * B.rout B.T * B.r1out B.T)
      (Ici B.T) B.T :=
    h1.congr (fun s hs => (B.hdet_out s hs).symm) (B.hdet_out B.T B.T_mem_Ici).symm
  exact hu.eq_deriv _ h1' h2

/-- **No jump of `r'` at the break (`lem:transport`).** The trace-free jump `[E'] = S E` leaves
`r' = (det E)'/(2r)` continuous: `[r'](T) = 0`. -/
theorem rprime_continuous : B.r1in B.T = B.r1out B.T := by
  have hi := B.inner_identity
  have ho := B.outer_identity
  rw [B.hjump, ← B.hcont] at ho
  have hfrob : frob (cof (B.Ein B.T)) (B.E'in B.T + B.S * B.Ein B.T) =
      frob (cof (B.Ein B.T)) (B.E'in B.T) := by
    rw [frob_apply, frob_apply]
    have := frob_cof_symTF (E := B.Ein B.T) B.hS
    rw [frob_apply] at this
    simp only [Matrix.add_apply]
    linarith
  rw [hfrob, ← hi, ← B.r_continuous] at ho
  have p := B.hrin_pos B.T B.T_mem_Icc
  have : 2 * B.rin B.T * (B.r1in B.T - B.r1out B.T) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

end OneBreakCoframe

/-- **A non-degenerate one-break coframe.** `T = 1`, inner branch `E = (s+1) Id`, outer branch
`E = diag((3s+1)/2, (s+3)/2)`, jump `S = diag(1/4, -1/4) ≠ 0`: `E'` jumps at the break while
`r` and `r'` are continuous (`r(1) = 2`, `r'(1) = 1`). -/
theorem exists_oneBreakCoframe_nondegenerate :
    ∃ B : OneBreakCoframe, B.T = 1 ∧ B.S ≠ 0 ∧ B.E'in B.T ≠ B.E'out B.T ∧
      B.rin B.T = 2 ∧ B.r1in B.T = B.r1out B.T := by
  let Ein : ℝ → M2 := fun s => !![s + 1, 0; 0, s + 1]
  let Eout : ℝ → M2 := fun s => !![(3 * s + 1) / 2, 0; 0, (s + 3) / 2]
  let E'in : ℝ → M2 := fun _ => !![1, 0; 0, 1]
  let E'out : ℝ → M2 := fun _ => !![3 / 2, 0; 0, 1 / 2]
  let S : M2 := !![1 / 4, 0; 0, -1 / 4]
  let ρ : ℝ → ℝ := fun s => (3 * s + 1) * (s + 3)
  let rout : ℝ → ℝ := fun s => Real.sqrt (ρ s) / 2
  let r1out : ℝ → ℝ := fun s => (6 * s + 10) / (4 * Real.sqrt (ρ s))
  have hρ : ∀ s ∈ Ici (1:ℝ), 0 < ρ s := fun s hs => by
    have : (1:ℝ) ≤ s := hs
    show 0 < (3 * s + 1) * (s + 3); nlinarith
  let hB : OneBreakCoframe := {
    T := 1
    hT := one_pos
    Ein := Ein
    Eout := Eout
    E'in := E'in
    E'out := E'out
    rin := fun s => s + 1
    rout := rout
    r1in := fun _ => 1
    r1out := r1out
    S := S
    hS := ⟨by simp [S], by simp [S]; norm_num⟩
    hEin := fun s _ i j => by
      fin_cases i <;> fin_cases j <;> simp [Ein, E'in] <;>
        first
        | exact hasDerivAt_id s
        | exact hasDerivAt_const _ _
    hEout := fun s _ i j => by
      have e1 : HasDerivAt (fun x : ℝ => (3 * x + 1) / 2) (3 / 2) s := by
        have := (((hasDerivAt_id s).const_mul 3).add_const 1).div_const 2
        simpa using this
      have e2 : HasDerivAt (fun x : ℝ => (x + 3) / 2) (1 / 2) s := by
        have := ((hasDerivAt_id s).add_const 3).div_const 2
        simpa using this
      fin_cases i <;> fin_cases j
      · exact e1
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · exact e2
    hrin := fun s _ => (hasDerivAt_id s).add_const 1
    hrout := fun s hs => by
      have hp : HasDerivAt ρ (6 * s + 10) s := by
        have h1 : HasDerivAt (fun x : ℝ => 3 * x + 1) 3 s := by
          simpa using ((hasDerivAt_id s).const_mul 3).add_const 1
        have h2 : HasDerivAt (fun x : ℝ => x + 3) 1 s := by
          simpa using (hasDerivAt_id s).add_const 3
        have := h1.fun_mul h2
        convert this using 1; ring
      have := (hp.sqrt (hρ s hs).ne').div_const 2
      convert this using 1
      simp only [r1out]
      field_simp
      ring
    hrin_pos := fun s hs => by have := hs.1; show 0 < s + 1; linarith
    hrout_pos := fun s hs => by
      show 0 < Real.sqrt (ρ s) / 2
      have := Real.sqrt_pos.2 (hρ s hs); positivity
    hdet_in := fun s _ => by simp [Ein, Matrix.det_fin_two]; ring
    hdet_out := fun s hs => by
      show (Real.sqrt (ρ s) / 2) ^ 2 = _
      rw [div_pow, Real.sq_sqrt (hρ s hs).le]
      simp [Eout, Matrix.det_fin_two, ρ]; ring
    hcont := by
      simp only [Ein, Eout]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    hjump := by
      simp only [Ein, E'in, E'out, S]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num }
  refine ⟨hB, rfl, ?_, ?_, ?_, hB.rprime_continuous⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [hB, S] at this
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [hB, E'in, E'out] at this
    norm_num at this
  · show (1:ℝ) + 1 = 2; norm_num

/-! ## The Picone identity across the break -/

section TwoPiece

open NullPenrose.Picone

variable {a d : ℝ} {R : ℝ → ℝ}

/-- The Picone flux `δ |Y₀|²/f` has no jump at the break when `r`, `r'` and `Y₀` are continuous
there. -/
lemma flux_continuous {rin r1in rout r1out : ℝ → ℝ} {Yin Yout : ℝ → ℂ} {T : ℝ}
    (hr : rin T = rout T) (hr1 : r1in T = r1out T) (hY : Yin T = Yout T) :
    flux a d R rin r1in Yin T = flux a d R rout r1out Yout T := by
  unfold flux δ
  rw [hr, hr1, hY]

/-- **The integrated Picone identity across a break.** With inner fields on `[s₀, T]` and outer
fields on `[T, s₁]` (each smooth up to the break, with their own shear `σ²`, matter `j` and test
field `Y₀`), and `r`, `r'`, `Y₀` continuous at `T`, the two integrated identities glue:
`∫ lhs = ∫ bulk + [δ|Y₀|²/f]_{s₀}^{s₁}`. -/
theorem picone_two_piece (ha : 0 < a) (hd0 : 0 ≤ d) (hd : d < dc a)
    {σin σout jin jout ω : ℝ → ℝ} {Yin Y'in Yout Y'out : ℝ → ℂ}
    {rin r1in r2in rout r1out r2out : ℝ → ℝ} {s₀ T s₁ : ℝ} (h0 : s₀ ≤ T) (h1 : T ≤ s₁)
    (hge : ∀ s ∈ Icc s₀ s₁, a ≤ R s) (hR : ∀ s ∈ Icc s₀ s₁, HasDerivAt R (D a d (R s)) s)
    (hf : ∀ s ∈ Icc s₀ s₁, 0 < F a R s)
    (hr0i : ∀ s ∈ Icc s₀ T, HasDerivAt rin (r1in s) s)
    (hr1i : ∀ s ∈ Icc s₀ T, HasDerivAt r1in (r2in s) s)
    (hrsi : ∀ s ∈ Icc s₀ T, 0 < rin s)
    (hfoci : ∀ s ∈ Icc s₀ T, r2in s = (-σin s - jin s) * rin s)
    (hYi : ∀ s ∈ Icc s₀ T, HasDerivAt Yin (Y'in s) s)
    (hr0o : ∀ s ∈ Icc T s₁, HasDerivAt rout (r1out s) s)
    (hr1o : ∀ s ∈ Icc T s₁, HasDerivAt r1out (r2out s) s)
    (hrso : ∀ s ∈ Icc T s₁, 0 < rout s)
    (hfoco : ∀ s ∈ Icc T s₁, r2out s = (-σout s - jout s) * rout s)
    (hYo : ∀ s ∈ Icc T s₁, HasDerivAt Yout (Y'out s) s)
    (hcr : rin T = rout T) (hcr1 : r1in T = r1out T) (hcY : Yin T = Yout T)
    (hLi : IntervalIntegrable (lhs a d R σin ω Yin Y'in) volume s₀ T)
    (hBi : IntervalIntegrable (bulk a d R rin r1in jin ω Yin Y'in) volume s₀ T)
    (hLo : IntervalIntegrable (lhs a d R σout ω Yout Y'out) volume T s₁)
    (hBo : IntervalIntegrable (bulk a d R rout r1out jout ω Yout Y'out) volume T s₁) :
    (∫ s in s₀..T, lhs a d R σin ω Yin Y'in s) + (∫ s in T..s₁, lhs a d R σout ω Yout Y'out s) =
      (∫ s in s₀..T, bulk a d R rin r1in jin ω Yin Y'in s) +
        (∫ s in T..s₁, bulk a d R rout r1out jout ω Yout Y'out s) +
        (flux a d R rout r1out Yout s₁ - flux a d R rin r1in Yin s₀) := by
  have sub0 : Icc s₀ T ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl h1
  have sub1 : Icc T s₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc h0 le_rfl
  have hi := picone_integrated ha hd0 hd h0 (fun s hs => hge s (sub0 hs))
    (fun s hs => hR s (sub0 hs)) hr0i hr1i (fun s hs => hf s (sub0 hs)) hrsi hfoci hYi hLi hBi
  have ho := picone_integrated ha hd0 hd h1 (fun s hs => hge s (sub1 hs))
    (fun s hs => hR s (sub1 hs)) hr0o hr1o (fun s hs => hf s (sub1 hs)) hrso hfoco hYo hLo hBo
  have hc := flux_continuous (a := a) (d := d) (R := R) hcr hcr1 hcY
  rw [hi, ho, hc]
  ring

end TwoPiece

/-! ## The ray identities: capacity, expansion and matter -/

/-- Concrete per-ray Dirichlet data along a comparison ray: the weights `F = f`, `G = g` and
`W = g²/f`, the kernel `L = ∫ f/g²`, the weighted derivatives `w_v = (v/g)'`, `w_z = (z/g)'`,
`w_m = (μv̂/g)'`, the Dirichlet primitive `v/g` with zero end values, the matter fields `j`,
`η = 1 - |μ|²`, `v̂`, `α`, and the integrability of the integrands involved. -/
structure RayDirichlet where
  F : ℝ → ℝ
  G : ℝ → ℝ
  W : ℝ → ℝ
  Lc : ℝ
  vg : ℝ → ℂ
  wv : ℝ → ℂ
  wz : ℝ → ℂ
  wm : ℝ → ℂ
  j : ℝ → ℝ
  η : ℝ → ℝ
  vhat : ℝ → ℂ
  α : ℝ → ℂ
  hF : ∀ s, 0 < s → 0 < F s
  hG : ∀ s, 0 < s → 0 < G s
  hW : ∀ s, 0 < s → W s = G s ^ 2 / F s
  hLdef : Lc = ∫ s in Ioi (0:ℝ), F s / G s ^ 2
  hLpos : 0 < Lc
  hv : ∀ s ∈ Ioi (0:ℝ), HasDerivAt vg (wv s) s
  hv0 : ContinuousWithinAt vg (Ici 0) 0
  hvz : vg 0 = 0
  hvinf : Tendsto vg atTop (𝓝 0)
  hη : ∀ s, 0 < s → 0 < η s
  hα : ∀ s, 0 < s → α s ≠ 0
  int_wv : IntegrableOn wv (Ioi 0)
  int_Wv : IntegrableOn (fun s => W s * normSq (wv s)) (Ioi 0)
  int_Wφv : IntegrableOn (fun s => ((W s * (F s / (G s ^ 2 * Lc)) : ℝ) : ℂ) * wv s) (Ioi 0)
  int_Wφ : IntegrableOn (fun s => W s * (F s / (G s ^ 2 * Lc)) ^ 2) (Ioi 0)
  int_Wz : IntegrableOn (fun s => W s * normSq (wz s)) (Ioi 0)
  int_Wm : IntegrableOn (fun s => W s * normSq (wm s)) (Ioi 0)
  int_Wmz : IntegrableOn (fun s => W s * ((starRingEnd ℂ) (wm s) * wz s).re) (Ioi 0)
  int_J : IntegrableOn (fun s => j s * normSq ((Real.sqrt (η s) : ℂ) * vhat s) / F s) (Ioi 0)
  int_jx : IntegrableOn (fun s => j s * η s * ((starRingEnd ℂ) (vhat s) * α s).re) (Ioi 0)
  int_frj : IntegrableOn (fun s => F s * j s * (Real.sqrt (η s) * ‖α s‖) ^ 2) (Ioi 0)

namespace RayDirichlet

variable (X : RayDirichlet)

/-- The ramp derivative `φ = (H₀/g)' = f/(g² L)`. -/
def φ (s : ℝ) : ℝ := X.F s / (X.G s ^ 2 * X.Lc)

/-- `𝒬(v)`. -/
def Qv : ℝ := ∫ s in Ioi (0:ℝ), X.W s * normSq (X.wv s)
/-- `𝒬(v̂) = 𝒬(v + ζ H₀)`. -/
def Qvhat (ζ : ℂ) : ℝ := ∫ s in Ioi (0:ℝ), X.W s * normSq (X.wv s + ζ * (X.φ s : ℂ))
/-- `𝒬(z)`. -/
def Qz : ℝ := ∫ s in Ioi (0:ℝ), X.W s * normSq (X.wz s)
/-- `𝒬(μv̂)`. -/
def Qmuvhat : ℝ := ∫ s in Ioi (0:ℝ), X.W s * normSq (X.wm s)
/-- `Re 𝒬(μv̂, z)`. -/
def ReQmuz : ℝ := ∫ s in Ioi (0:ℝ), X.W s * ((starRingEnd ℂ) (X.wm s) * X.wz s).re
/-- `𝒬(z - μv̂)`. -/
def QzMu : ℝ := ∫ s in Ioi (0:ℝ), X.W s * normSq (X.wz s - X.wm s)
/-- `∫ j |Y₀|²/f` with `Y₀ = √η v̂`. -/
def PicJ : ℝ := ∫ s in Ioi (0:ℝ), X.j s * normSq ((Real.sqrt (X.η s) : ℂ) * X.vhat s) / X.F s
/-- `Re ∫ j v̂̄ η α`. -/
def jcross : ℝ := ∫ s in Ioi (0:ℝ), X.j s * X.η s * ((starRingEnd ℂ) (X.vhat s) * X.α s).re
/-- `∫ f j r²` with `r = √η |α|`. -/
def frj : ℝ := ∫ s in Ioi (0:ℝ), X.F s * X.j s * (Real.sqrt (X.η s) * ‖X.α s‖) ^ 2
/-- The matter square of `𝒢`: `∫ (j/f) |Y₀ + f r α/|α||²`. -/
def MatSq : ℝ := ∫ s in Ioi (0:ℝ), X.j s / X.F s *
  normSq ((Real.sqrt (X.η s) : ℂ) * X.vhat s +
    ((X.F s * (Real.sqrt (X.η s) * ‖X.α s‖) / ‖X.α s‖ : ℝ) : ℂ) * X.α s)

/-- **Capacity shift.** `𝒬(v̂) = 𝒬(v) + |ζ|²/L`, from `Q_shift`, `Green.Q_orthogonal` and
`Green.Q_capacity`. -/
theorem capacity (ζ : ℂ) : X.Qvhat ζ = X.Qv + normSq ζ / X.Lc := by
  have hshift := Q_shift (μ := volume.restrict (Ioi 0)) X.W X.φ X.wv ζ X.int_Wv X.int_Wφv X.int_Wφ
  have horth : ∫ s in Ioi (0:ℝ), ((X.W s * X.φ s : ℝ) : ℂ) * X.wv s = 0 := by
    have hcongr : ∫ s in Ioi (0:ℝ), ((X.W s * X.φ s : ℝ) : ℂ) * X.wv s =
        ∫ s in Ioi (0:ℝ), ((1 / X.Lc : ℝ) : ℂ) * X.wv s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have h1 := X.hF s hs
      have h2 := X.hG s hs
      have h3 := X.hLpos
      simp only [φ, X.hW s hs]
      congr 2
      field_simp
    rw [hcongr, MeasureTheory.integral_const_mul,
      integral_Ioi_of_hasDerivAt_of_tendsto X.hv0 X.hv X.int_wv X.hvinf, X.hvz]
    simp
  have hcap : ∫ s in Ioi (0:ℝ), X.W s * X.φ s ^ 2 = 1 / X.Lc := by
    rw [← Green.Q_capacity X.hF X.hG X.hLdef X.hLpos.ne']
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [φ, X.hW s hs]
  unfold Qvhat Qv
  rw [hshift, horth, hcap]
  simp
  ring

/-- **Hermitian expansion.** `𝒬(z - μv̂) = 𝒬(z) - 2 Re 𝒬(μv̂, z) + 𝒬(μv̂)`. -/
theorem expand : X.QzMu = X.Qz - 2 * X.ReQmuz + X.Qmuvhat := by
  have hpt : ∀ s, X.W s * normSq (X.wz s - X.wm s) =
      X.W s * normSq (X.wz s) - 2 * (X.W s * ((starRingEnd ℂ) (X.wm s) * X.wz s).re) +
        X.W s * normSq (X.wm s) := fun s => by
    rw [Complex.normSq_sub]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  unfold QzMu Qz ReQmuz Qmuvhat
  simp_rw [hpt]
  have e1 := integral_add (X.int_Wz.sub (X.int_Wmz.const_mul 2)) X.int_Wm
  have e2 := integral_sub X.int_Wz (X.int_Wmz.const_mul 2)
  simp only [Pi.sub_apply] at e1 e2
  rw [e1, e2, MeasureTheory.integral_const_mul]

/-- **The matter square of `𝒢`.** `∫ j|Y₀|²/f + 2 Re ∫ j v̂̄ η α + ∫ f j r² = ∫ (j/f)|Y₀ + f r α/|α||²`
(`Squares.matter_square` integrated along the ray). -/
theorem matter : X.PicJ + 2 * X.jcross + X.frj = X.MatSq := by
  have hpt : ∀ s ∈ Ioi (0:ℝ), X.j s * normSq ((Real.sqrt (X.η s) : ℂ) * X.vhat s) / X.F s +
      2 * (X.j s * X.η s * ((starRingEnd ℂ) (X.vhat s) * X.α s).re) +
      X.F s * X.j s * (Real.sqrt (X.η s) * ‖X.α s‖) ^ 2 =
      X.j s / X.F s * normSq ((Real.sqrt (X.η s) : ℂ) * X.vhat s +
        ((X.F s * (Real.sqrt (X.η s) * ‖X.α s‖) / ‖X.α s‖ : ℝ) : ℂ) * X.α s) := fun s hs => by
    rw [matter_square (X.j s) (X.F s) (X.η s) (X.vhat s) (X.α s) (X.hη s hs) (X.hα s hs)
      (X.hF s hs).ne']
    ring
  unfold PicJ jcross frj MatSq
  have e1 := integral_add X.int_J (X.int_jx.const_mul 2)
  have e2 := integral_add (X.int_J.add (X.int_jx.const_mul 2)) X.int_frj
  simp only [Pi.add_apply] at e1 e2
  rw [← MeasureTheory.integral_const_mul, ← e1, ← e2]
  exact setIntegral_congr_fun measurableSet_Ioi hpt

end RayDirichlet

/-! ## `SquaresHyp` from a fitted cone -/

/-- Sky directions in spherical coordinates `(θ, φ)`. -/
abbrev Sky := ℝ × ℝ

/-- A one-break cone with a fitted comparison triple `(a, b, ζ)` over the concrete sky
`skyProb`. The impact field `b` is an ambient `C²` field tangent to the unit sphere and strictly
subcritical; the comparison intercept and kernel are the Schwarzschild `intercept a |b|`,
`Lker a |b|`. The per-ray Dirichlet data `ray ω` carry the capacity, expansion and matter
identities. The remaining fields are the fitting equations `eq:fit`, the radial identities of
`prop:first` and `prop:green` on each ray, the averaged flux identity `eq:crossG`, the integrated
Picone identity with its far flux `(c - u + a/2)|ζ|²`, and integrability on the sky. -/
structure FittedCone where
  a : ℝ
  ha : 0 < a
  b : V3 → V3
  hb : ContDiff ℝ 2 b
  htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0
  hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2
  ζ : ℂ
  aC : ℝ
  Estar2 : ℝ
  u : Sky → ℝ
  ri : Sky → ℝ
  p0 : Sky → ℝ
  Cm : Sky → ℝ
  Pp : Sky → ℝ
  PicBulk : Sky → ℝ
  M : Sky → M2
  ray : Sky → RayDirichlet
  /-- the Dirichlet kernel of each ray is the Schwarzschild kernel `L(a, |b|)` (`eq:delay`) -/
  hLc : ∀ ω : Sky, (ray ω).Lc = Lker a (Real.sqrt (sqS b ω.1 ω.2))
  /-- `eq:first` (Proposition `prop:first`) -/
  first : Estar2 - (a ^ 2 + aC ^ 2) / (2 * a) =
    ∫ ω, (ri ω ^ 2 * p0 ω + Cm ω + Pp ω + (ray ω).frj) ∂skyProb
  /-- `eq:greenresult` (Proposition `prop:green`) on each ray -/
  green : ∀ ω : Sky, Pp ω = (ray ω).Qz - (ray ω).Qv - (M ω).det / (ray ω).Lc +
    (intercept a (Real.sqrt (sqS b ω.1 ω.2)) - a - divS b ω.1 ω.2 +
      Lker a (Real.sqrt (sqS b ω.1 ω.2)) * detS b ω.1 ω.2)
  /-- `eq:fit`, first equation: `⟨c⟩ = ⟨u⟩` -/
  fit_mean : ∫ ω, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ∫ ω, u ω ∂skyProb
  /-- `eq:fit`, second equation: `M⁺ = ζ` -/
  fit_plus : ∀ ω : Sky, plus (M ω) = ζ
  /-- `eq:crossG` -/
  cross : ∫ ω, ((ray ω).ReQmuz - (ray ω).jcross - (ray ω).Qvhat ζ) ∂skyProb = 0
  /-- the integrated Picone identity with far flux `(c - u + a/2)|ζ|²` (`eq:far`) -/
  picone : ∀ ω : Sky, (ray ω).Qvhat ζ - (ray ω).Qmuvhat =
    PicBulk ω + (ray ω).PicJ + (intercept a (Real.sqrt (sqS b ω.1 ω.2)) - u ω + a / 2) * normSq ζ
  int_integrand : Integrable (fun ω => ri ω ^ 2 * p0 ω + Cm ω +
    ((ray ω).QzMu + PicBulk ω + (ray ω).MatSq) + normSq (minus (M ω)) / (ray ω).Lc) skyProb
  int_cross : Integrable (fun ω => (ray ω).ReQmuz - (ray ω).jcross - (ray ω).Qvhat ζ) skyProb
  int_u : Integrable u skyProb

namespace FittedCone

variable (C : FittedCone)

/-- The per-ray data of `Squares.RayData` attached to a fitted cone. -/
def toRayData : RayData Sky where
  u := C.u
  c := fun ω => intercept C.a (Real.sqrt (sqS C.b ω.1 ω.2))
  ri := C.ri
  p0 := C.p0
  Cm := C.Cm
  L := fun ω => (C.ray ω).Lc
  Qz := fun ω => (C.ray ω).Qz
  Qv := fun ω => (C.ray ω).Qv
  Qvhat := fun ω => (C.ray ω).Qvhat C.ζ
  Qmuvhat := fun ω => (C.ray ω).Qmuvhat
  ReQmuz := fun ω => (C.ray ω).ReQmuz
  QzMu := fun ω => (C.ray ω).QzMu
  jcross := fun ω => (C.ray ω).jcross
  Pp := C.Pp
  divb := fun ω => divS C.b ω.1 ω.2
  LdetH := fun ω => Lker C.a (Real.sqrt (sqS C.b ω.1 ω.2)) * detS C.b ω.1 ω.2
  frj := fun ω => (C.ray ω).frj
  PicBulk := C.PicBulk
  PicJ := fun ω => (C.ray ω).PicJ
  MatSq := fun ω => (C.ray ω).MatSq
  M := C.M

/-- **A fitted one-break cone instantiates `SquaresHyp`.** The sphere input `divergence`
(Stokes and the weighted Bochner identity), the integrability of `c` and of the divergence terms,
and the `capacity`, `expand` and `matter` identities are proved; the remaining fields of
`SquaresHyp` are fields of `FittedCone`. -/
theorem squaresHyp : SquaresHyp skyProb C.toRayData C.a C.aC C.ζ C.Estar2 where
  ha := C.ha
  hL := fun ω => (C.ray ω).hLpos
  first := C.first
  green := C.green
  divergence := sky_divergence_zero C.ha C.hb C.hsub C.htan
  fit_mean := C.fit_mean
  fit_plus := C.fit_plus
  capacity := fun ω => (C.ray ω).capacity C.ζ
  cross := C.cross
  expand := fun ω => (C.ray ω).expand
  picone := C.picone
  matter := fun ω => (C.ray ω).matter
  int_integrand := C.int_integrand
  int_div := integrable_skyProb (continuous_div_sky C.ha C.hb C.hsub).continuousOn
  int_cross := C.int_cross
  int_c := integrable_skyProb (continuous_intercept_sky C.ha C.hb C.hsub).continuousOn
  int_u := C.int_u

/-- `eq:squares` for a fitted cone. -/
theorem thm_squares :
    C.Estar2 - C.aC = (C.a - C.aC) ^ 2 / (2 * C.a) + C.a / 2 * normSq C.ζ +
      ∫ ω, C.toRayData.integrand ω ∂skyProb :=
  Squares.thm_squares C.squaresHyp

lemma G_nonneg (hPic : ∀ ω, 0 ≤ C.PicBulk ω) (hj : ∀ ω s, 0 < s → 0 ≤ (C.ray ω).j s)
    (ω : Sky) : 0 ≤ C.toRayData.G ω := by
  have hW : ∀ s ∈ Ioi (0:ℝ), 0 ≤ (C.ray ω).W s := fun s hs => by
    rw [(C.ray ω).hW s hs]
    have := (C.ray ω).hF s hs
    positivity
  have h1 : 0 ≤ (C.ray ω).QzMu :=
    setIntegral_nonneg measurableSet_Ioi fun s hs => mul_nonneg (hW s hs) (normSq_nonneg _)
  have h2 : 0 ≤ (C.ray ω).MatSq :=
    setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (div_nonneg (hj ω s hs) ((C.ray ω).hF s hs).le) (normSq_nonneg _)
  have h3 := hPic ω
  show 0 ≤ (C.ray ω).QzMu + C.PicBulk ω + (C.ray ω).MatSq
  linarith

/-- **The energy inequality `2𝓔_* ≥ a∘` for a fitted cone**, under `p₀ ≥ 0`, `𝒞 ≥ 0`, a
non-negative Picone bulk and `j ≥ 0`; the positivity of `L` is automatic. -/
theorem energy_ge (hp0 : ∀ ω, 0 ≤ C.p0 ω) (hCm : ∀ ω, 0 ≤ C.Cm ω)
    (hPic : ∀ ω, 0 ≤ C.PicBulk ω) (hj : ∀ ω s, 0 < s → 0 ≤ (C.ray ω).j s) :
    C.aC ≤ C.Estar2 :=
  Squares.energy_ge C.squaresHyp hp0 hCm (C.G_nonneg hPic hj) fun ω => (C.ray ω).hLpos

/-- **Rigidity for a fitted cone.** `2𝓔_* = a∘` forces `a = a∘` and `ζ = 0`. -/
theorem rigidity (hp0 : ∀ ω, 0 ≤ C.p0 ω) (hCm : ∀ ω, 0 ≤ C.Cm ω)
    (hPic : ∀ ω, 0 ≤ C.PicBulk ω) (hj : ∀ ω s, 0 < s → 0 ≤ (C.ray ω).j s)
    (heq : C.Estar2 = C.aC) : C.a = C.aC ∧ C.ζ = 0 :=
  Squares.rigidity C.squaresHyp hp0 hCm (C.G_nonneg hPic hj) (fun ω => (C.ray ω).hLpos) heq

end FittedCone

/-! ## A compiled witness: the flat cone in a round sky -/

/-- `∫_0^∞ s/(s+1)³ ds = 1/2` (the kernel `L(1, 0)` along the comparison ray `R = s + 1`). -/
lemma integral_flat_kernel :
    IntegrableOn (fun s : ℝ => s / (s + 1) ^ 3) (Ioi 0) ∧
      ∫ s in Ioi (0:ℝ), s / (s + 1) ^ 3 = 1 / 2 := by
  set P : ℝ → ℝ := fun s => -(s + 1)⁻¹ + ((s + 1) ^ 2)⁻¹ / 2 with hP
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt P (x / (x + 1) ^ 3) x := fun x hx => by
    have hx0 : (0:ℝ) ≤ x := hx
    have hx1 : x + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => s + 1) 1 x := (hasDerivAt_id x).add_const 1
    have h2 := (h1.inv hx1).neg.add ((((h1.pow 2).inv (by simp [hx1]))).div_const 2)
    convert h2 using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hpos : ∀ x ∈ Ioi (0:ℝ), 0 ≤ x / (x + 1) ^ 3 := fun x hx => by
    have : (0:ℝ) < x := hx
    positivity
  have h1 : Tendsto (fun s : ℝ => s + 1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_id
  have hlim : Tendsto P atTop (𝓝 0) := by
    have a1 : Tendsto (fun s : ℝ => (s + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h1
    have a2 : Tendsto (fun s : ℝ => ((s + 1) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp h1)
    simpa using a1.neg.add (a2.div_const 2)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim, hP]
  norm_num

/-- The Dirichlet data of the flat comparison ray `R = s + 1` with zero sources. -/
def flatRay : RayDirichlet where
  F := fun s => s / (s + 1)
  G := fun s => s + 1
  W := fun s => (s + 1) ^ 2 / (s / (s + 1))
  Lc := 1 / 2
  vg := fun _ => 0
  wv := fun _ => 0
  wz := fun _ => 0
  wm := fun _ => 0
  j := fun _ => 0
  η := fun _ => 1
  vhat := fun _ => 0
  α := fun _ => 1
  hF := fun s hs => by positivity
  hG := fun s hs => by positivity
  hW := fun _ _ => rfl
  hLdef := by
    rw [← integral_flat_kernel.2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have : (0:ℝ) < s := hs
    field_simp
  hLpos := by norm_num
  hv := fun s _ => hasDerivAt_const s 0
  hv0 := continuousWithinAt_const
  hvz := rfl
  hvinf := tendsto_const_nhds
  hη := fun _ _ => one_pos
  hα := fun _ _ => one_ne_zero
  int_wv := integrableOn_zero
  int_Wv := by simp
  int_Wφv := by simp
  int_Wφ := by
    refine IntegrableOn.congr_fun (f := fun s : ℝ => 4 * (s / (s + 1) ^ 3))
      (integral_flat_kernel.1.const_mul 4) (fun s hs => ?_) measurableSet_Ioi
    have : (0:ℝ) < s := hs
    field_simp
    ring
  int_Wz := by simp
  int_Wm := by simp
  int_Wmz := by simp
  int_J := by simp
  int_jx := by simp
  int_frj := by simp

/-- `RayDirichlet` is inhabited with a genuine kernel `L = ∫ s/(s+1)³ = 1/2`. -/
theorem exists_rayDirichlet : ∃ X : RayDirichlet, X.Lc = 1 / 2 ∧ 0 < X.Lc :=
  ⟨flatRay, rfl, flatRay.hLpos⟩

lemma flatRay_zero : flatRay.Qz = 0 ∧ flatRay.Qv = 0 ∧ flatRay.Qvhat 0 = 0 ∧
    flatRay.Qmuvhat = 0 ∧ flatRay.ReQmuz = 0 ∧ flatRay.QzMu = 0 ∧ flatRay.jcross = 0 ∧
    flatRay.frj = 0 ∧ flatRay.PicJ = 0 ∧ flatRay.MatSq = 0 := by
  simp [flatRay, RayDirichlet.Qz, RayDirichlet.Qv, RayDirichlet.Qvhat, RayDirichlet.Qmuvhat,
    RayDirichlet.ReQmuz, RayDirichlet.QzMu, RayDirichlet.jcross, RayDirichlet.frj,
    RayDirichlet.PicJ, RayDirichlet.MatSq]

lemma zero_field_sky (θ φ : ℝ) : sqS (fun _ : V3 => (0 : V3)) θ φ = 0 ∧
    divS (fun _ : V3 => (0 : V3)) θ φ = 0 ∧ detS (fun _ : V3 => (0 : V3)) θ φ = 0 := by
  simp [sqS, divS, detS, Bθ, Bφ, triple_apply]

/-- **A compiled `FittedCone`: the flat cone in a round sky** (`a = a∘ = 1`, `u = r_i = 1`,
`b = 0`, `ζ = 0`, the equality case of `thm:squares`). -/
theorem exists_fittedCone : ∃ C : FittedCone, C.a = 1 ∧ C.aC = 1 ∧ C.Estar2 = 1 ∧ C.ζ = 0 := by
  obtain ⟨hQz, hQv, hQvh, hQm, hRe, hQzM, hjx, hfrj, hPJ, hMS⟩ := flatRay_zero
  have hc : ∀ ω : Sky, intercept 1 (Real.sqrt (sqS (fun _ : V3 => (0 : V3)) ω.1 ω.2)) = 1 :=
    fun ω => by rw [(zero_field_sky ω.1 ω.2).1, Real.sqrt_zero, intercept_zero]
  refine ⟨{
    a := 1
    ha := one_pos
    b := fun _ => 0
    hb := contDiff_const
    htan := fun x _ => by simp
    hsub := fun θ φ => by rw [(zero_field_sky θ φ).1]; exact dc_sq_pos one_pos
    ζ := 0
    aC := 1
    Estar2 := 1
    u := fun _ => 1
    ri := fun _ => 1
    p0 := fun _ => 0
    Cm := fun _ => 0
    Pp := fun _ => 0
    PicBulk := fun _ => 0
    M := fun _ => 0
    ray := fun _ => flatRay
    hLc := fun ω => by
      rw [(zero_field_sky ω.1 ω.2).1, Real.sqrt_zero, BochnerFit.Lker_zero one_pos]
      simp [flatRay]
    first := by simp [hfrj]
    green := fun ω => by
      rw [hc, hQz, hQv, (zero_field_sky ω.1 ω.2).2.1, (zero_field_sky ω.1 ω.2).2.2]
      simp
    fit_mean := by simp_rw [hc]
    fit_plus := fun _ => by simp [plus]; rfl
    cross := by simp [hRe, hjx, hQvh]
    picone := fun ω => by rw [hQvh, hQm, hPJ]; simp
    int_integrand := by simp [hQzM, hMS, minus]
    int_cross := by simp [hRe, hjx, hQvh]
    int_u := integrable_const _ }, rfl, rfl, rfl, rfl⟩

end

end NullPenrose.CoframeTransport
