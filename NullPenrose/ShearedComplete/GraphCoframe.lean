module

public import NullPenrose.ShearedComplete.MovingBreak

/-!
# An ambient coframe with a graph break

At a unit direction `n` the tangent block of `C(s,n)` is the adjugate of the coframe.
Inside the break write `C=(s+u)Id+(T-s)D` with a regular angular field `D`. Smooth
one-sided data with the prescribed trace admit this representation by division by a
defining function. The proof recovers the derivative jumps and handles the moving graph
without assuming a continuous angular derivative across it.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)

/-- Focusing and the matched terminal expansion force `r(s)-s` to increase. -/
lemma monotone_excess (X : ShearRay) :
    MonotoneOn (fun t => X.r t - t) (Icc 0 X.T) := by
  have hm : AntitoneOn X.r₁ (Icc 0 X.T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (X.continuousOn_r₁.mono Icc_subset_Ici_self) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (X.hasDerivAt_r₁ hs.1 hs.2.ne).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(X.hasDerivAt_r₁ hs.1 hs.2.ne).deriv, X.focus_off hs.1 hs.2.ne]
      have hσ : 0 ≤ X.σ2 s := div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [X.hj0 s]) (X.r_pos hs.1.le).le
  have hd : ∀ s ∈ Ioo 0 X.T,
      HasDerivAt (fun t => X.r t - t) (X.r₁ s - 1) s :=
    fun s hs => (X.hasDerivAt_r hs.1.le hs.2.ne).sub (hasDerivAt_id' s)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    ((X.continuousOn_r.mono Icc_subset_Ici_self).sub (continuousOn_id' _)) ?_ ?_
  · rw [interior_Icc]
    exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    rw [(hd s hs).deriv, sub_nonneg, ← X.r₁_tail le_rfl]
    exact hm (Ioo_subset_Icc_self hs) ⟨X.hT.le, le_rfl⟩ hs.2.le

/-- The initial radius is bounded by the tail intercept, by focusing. -/
lemma radius_le_intercept (X : ShearRay) : X.r 0 ≤ X.u := by
  have h := monotone_excess X
  simpa [X.r_tail le_rfl] using h ⟨le_rfl, X.hT.le⟩ ⟨X.hT.le, le_rfl⟩ X.hT.le

/-! ## The inner derivative of a comparison coframe -/

lemma frame_deriv_left (N : NonzeroImpactRay) (i j : Fin 2) :
    HasDerivWithinAt (fun s => frame N s i j)
      (ofPM (N.X.α₁ N.X.T) (N.X.β₁ N.X.T) i j) (Iic N.X.T) N.X.T := by
  let S := Ioo 0 N.X.T
  let f (s : ℝ) := ofPM (N.X.α₁ s) (N.X.β₁ s) i j
  have hh : ∀ s ∈ S, HasDerivAt (fun t => frame N t i j) (f s) s :=
    fun s hs => NonzeroImpactRay.hasDerivAt_ofPM (N.X.hα s hs.1.le)
      (N.X.hβ s ⟨hs.1.le, hs.2⟩) i j
  have hc : ContinuousOn f (Icc 0 N.X.T) :=
    NonzeroImpactRay.continuousOn_ofPM (N.X.hα₁c.mono Icc_subset_Ici_self) N.X.hβ₁c i j
  have hm : S ∈ 𝓝[<] N.X.T := Ioo_mem_nhdsLT N.X.hT
  refine hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun s hs => (hh s hs).differentiableAt.differentiableWithinAt)
    ((continuousOn_frame N i j _ N.X.hT.le).mono (fun _ hs => hs.1.le)) hm ?_
  have ht : Tendsto f (𝓝[<] N.X.T) (𝓝 (f N.X.T)) :=
    (hc _ ⟨N.X.hT.le, le_rfl⟩).mono_of_mem_nhdsWithin (mem_of_superset hm Ioo_subset_Icc_self)
  exact ht.congr' (eventually_of_mem hm fun s hs => (hh s hs).deriv.symm)

/-- The coefficient of the defining function `T-s` at the seam is the derivative jump. -/
lemma jump_of_expansion (N : NonzeroImpactRay) {D : ℝ → M2}
    (hc : ∀ i j, Continuous fun s => D s i j)
    (he : ∀ s ∈ Icc 0 N.X.T,
      frame N s = (s + N.X.u) • (1 : M2) + (N.X.T - s) • D s) :
    jump N = D N.X.T := by
  ext i j
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Iio (a := N.X.T))).mp
    ((frame_deriv_left N i j).mono Iio_subset_Iic_self)
  have h : Tendsto (slope (fun s => frame N s i j) N.X.T) (𝓝[<] N.X.T)
      (𝓝 ((1 : M2) i j - D N.X.T i j)) := by
    refine (tendsto_const_nhds.sub (hc i j).continuousWithinAt).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT N.X.hT] with s hs
    rw [slope_def_field, he s (Ioo_subset_Icc_self hs), he _ ⟨N.X.hT.le, le_rfl⟩]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hs.2.ne]
    ring
  rw [jump, Matrix.sub_apply, ← tendsto_nhds_unique h ht]
  ring

/-! ## Ambient angular fields -/

def innerMap (u T : V3 → ℝ) (D : ℝ → V3 → Endo) (s : ℝ) (x : V3) : Endo :=
  (s + u x) • ContinuousLinearMap.id ℝ V3 + (T x - s) • D s x

def outerMap (u : V3 → ℝ) (s : ℝ) (x : V3) : Endo :=
  (s + u x) • ContinuousLinearMap.id ℝ V3

lemma adj_affine (a b : ℝ) (A : M2) :
    adj (a • (1 : M2) + b • A) = a • (1 : M2) + b • adj A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]

lemma block_id (b : V3 → V3) (θ φ : ℝ) :
    block (ehat b θ φ) (ContinuousLinearMap.id ℝ V3) = 1 := by
  ext i j
  simp [block, Matrix.one_apply, ehat_dot, eq_comm (a := j) (b := i)]

lemma block_smul (U : Fin 2 → V3) (a : ℝ) (A : Endo) :
    block U (a • A) = a • block U A := by
  ext i j
  simp [block, smul_dotProduct]

lemma block_add (U : Fin 2 → V3) (A B : Endo) :
    block U (A + B) = block U A + block U B := by
  ext i j
  simp [block, add_dotProduct]

/-- A global coframe realizing the given comparison rays. The impact field is allowed to
vanish. The two-frame is chosen pointwise and may spin discontinuously. -/
structure GraphCoframe where
  a : ℝ
  b : V3 → V3
  hb : ContDiff ℝ 2 b
  htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0
  u : V3 → ℝ
  T : V3 → ℝ
  hu : ContDiff ℝ 1 u
  hT : ContDiff ℝ 1 T
  D : ℝ → V3 → Endo
  U : Set V3
  hU : ∀ θ φ, U ∈ 𝓝 (nVec θ φ)
  hD : Regular U D
  ray : ℝ × ℝ → NonzeroImpactRay
  aligned : ∀ ω, Aligned (ray ω) a b ω.1 ω.2
  radius : ∀ ω, (ray ω).X.u = u (nVec ω.1 ω.2)
  graph : ∀ ω, (ray ω).X.T = T (nVec ω.1 ω.2)
  realize : ∀ ω, ∀ s ∈ Icc 0 (ray ω).X.T, Represents (ehat b ω.1 ω.2) (nVec ω.1 ω.2)
    (innerMap u T D s (nVec ω.1 ω.2)) (frame (ray ω) s)

namespace GraphCoframe

variable (G : GraphCoframe)

lemma ha : 0 < G.a := (G.aligned (0,0)).ha ▸ (G.ray (0,0)).hr.ha

lemma hb1 : ContDiff ℝ 1 G.b := G.hb.of_le (by norm_num)

lemma hsub (θ φ : ℝ) : sqS G.b θ φ < dc G.a ^ 2 := (G.aligned (θ,φ)).hy.2

lemma hpos (θ φ : ℝ) : 0 < G.T (nVec θ φ) :=
  G.graph (θ,φ) ▸ (G.ray (θ,φ)).X.hT

lemma upos (θ φ : ℝ) : 0 < G.u (nVec θ φ) := by
  have hr := (G.ray (θ,φ)).X.r_pos le_rfl
  exact G.radius (θ,φ) ▸ hr.trans_le (radius_le_intercept _)

lemma expansion (ω : ℝ × ℝ) (s : ℝ) (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    frame (G.ray ω) s = (s + (G.ray ω).X.u) • (1 : M2) +
      ((G.ray ω).X.T - s) • adj (block (ehat G.b ω.1 ω.2) (G.D s (nVec ω.1 ω.2))) := by
  have h := congrArg adj (G.realize ω s hs).matrix
  rw [adj_adj, innerMap, block_add, block_smul, block_smul, block_id, adj_affine] at h
  rw [G.radius, G.graph]
  exact h.symm

lemma jump_eq (ω : ℝ × ℝ) :
    jump (G.ray ω) = adj (block (ehat G.b ω.1 ω.2) (G.D (G.ray ω).X.T (nVec ω.1 ω.2))) := by
  refine jump_of_expansion (G.ray ω)
    (D := fun s => adj (block (ehat G.b ω.1 ω.2) (G.D s (nVec ω.1 ω.2)))) ?_ (G.expansion ω)
  have hc := G.hD.slice (mem_of_mem_nhds (G.hU ω.1 ω.2))
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adj, block] <;> fun_prop


/-- The angular frame at a fixed sky point. -/
def Uhat (ω : ℝ × ℝ) := ehat G.b ω.1 ω.2

/-- The graph covector in the adapted frame. -/
def slopeT (ω : ℝ × ℝ) : Plane := fun i =>
  fderiv ℝ G.T (nVec ω.1 ω.2) (G.Uhat ω i)

/-- The tail gradient in the adapted frame. -/
def slopeU (ω : ℝ × ℝ) : Plane := fun i =>
  fderiv ℝ G.u (nVec ω.1 ω.2) (G.Uhat ω i)

/-- Covariant angular derivative of the inner branch. -/
def innerJet (ω : ℝ × ℝ) (s : ℝ) : Jet :=
  jet (G.Uhat ω) (nVec ω.1 ω.2) (innerMap G.u G.T G.D s)

def outerJet (ω : ℝ × ℝ) : Jet := fun i => G.slopeU ω i • (1 : M2)

/-- The angular derivative on each side, taking the inner trace at the break. -/
def d (ω : ℝ × ℝ) (s : ℝ) : Jet :=
  if s ≤ (G.ray ω).X.T then G.innerJet ω s else G.outerJet ω

lemma hd_tail (ω : ℝ × ℝ) : ∃ g : Plane, ∀ᶠ s in atTop, L (G.d ω s) = g := by
  refine ⟨L (G.outerJet ω), ?_⟩
  filter_upwards [eventually_gt_atTop (G.ray ω).X.T] with s hs
  rw [d, ite_eq_right hs.not_ge]

lemma dout {s : ℝ} {x : V3} :
    HasFDerivAt (outerMap G.u s)
      ((fderiv ℝ G.u x).smulRight (ContinuousLinearMap.id ℝ V3)) x :=
  ((G.hu.differentiable one_ne_zero x).hasFDerivAt.const_add s).smul_const
    (ContinuousLinearMap.id ℝ V3)

lemma din (s : ℝ) {x : V3} (hx : x ∈ G.U) :
    HasFDerivAt (innerMap G.u G.T G.D s)
      ((fderiv ℝ G.u x).smulRight (ContinuousLinearMap.id ℝ V3) +
       ((G.T x - s) • fderiv ℝ (G.D s) x + (fderiv ℝ G.T x).smulRight (G.D s x))) x :=
  G.dout.add (((G.hT.differentiable one_ne_zero x).hasFDerivAt.sub_const s).smul
    (G.hD.diff s x hx).hasFDerivAt)

lemma outerJet_eq (ω : ℝ × ℝ) (s : ℝ) :
    jet (G.Uhat ω) (nVec ω.1 ω.2) (outerMap G.u s) = G.outerJet ω := by
  ext i j k
  rw [jet, (G.dout (s := s) (x := nVec ω.1 ω.2)).fderiv, ContinuousLinearMap.smulRight_apply,
    block_smul]
  unfold Uhat
  rw [block_id]
  fin_cases j <;> fin_cases k <;> simp [adj, outerJet, slopeU, Uhat]

lemma innerJet_T (ω : ℝ × ℝ) (i : Fin 2) :
    G.innerJet ω (G.ray ω).X.T i =
      G.outerJet ω i + G.slopeT ω i • jump (G.ray ω) := by
  have hx := mem_of_mem_nhds (G.hU ω.1 ω.2)
  rw [innerJet, jet, (G.din _ hx).fderiv, add_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, ← G.graph, sub_self, smul_apply, zero_smul, zero_add,
    block_add, block_smul, block_smul, G.jump_eq]
  unfold Uhat
  rw [block_id, adj_affine]
  rfl

lemma innerJet_cont (ω : ℝ × ℝ) (i j k : Fin 2) :
    Continuous fun s => G.innerJet ω s i j k := by
  have hx := mem_of_mem_nhds (G.hU ω.1 ω.2)
  have hc := G.hD.slice hx
  have hd := G.hD.dslice hx
  have hm : Continuous (fun s => fderiv ℝ (innerMap G.u G.T G.D s) (nVec ω.1 ω.2)
      (G.Uhat ω i)) := by
    simp only [(G.din _ hx).fderiv, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply]
    exact continuous_const.add
      ((continuous_const.sub continuous_id |>.smul (hd.clm_apply continuous_const)).add
        ((continuous_const (y := G.slopeT ω i)).smul hc))
  fin_cases j <;> fin_cases k <;> simp [innerJet, jet, adj, block] <;> fun_prop

/-- The connection is continuous on either side. Its graph pullback `w-B* dT`
has one common trace. -/
def Connection (ω : ℝ × ℝ) (w : ℝ → Plane) : Prop :=
  (∀ i, ContinuousOn (fun s => w s i) (Icc 0 (G.ray ω).X.T)) ∧
  ∃ W : ℝ → Plane, (∀ i, ContinuousOn (fun s => W s i) (Ici (G.ray ω).X.T)) ∧
    (∀ s, (G.ray ω).X.T < s → W s = w s) ∧
    ∀ i, ((G.ray ω).X.T + (G.ray ω).X.u) * (W (G.ray ω).X.T i - w (G.ray ω).X.T i) =
      jump (G.ray ω) 0 i * G.slopeT ω 0 + jump (G.ray ω) 1 i * G.slopeT ω 1

/-- Differentiating the coframe at fixed affine time gives exactly the graph jump
required by the rotating exchange. -/
theorem joint (ω : ℝ × ℝ) {w : ℝ → Plane} (hw : G.Connection ω w) :
    Joint (G.ray ω) (G.d ω) w := by
  obtain ⟨hc, W, hW, he, hWj⟩ := hw
  refine ⟨?_, hc, fun _ => G.outerJet ω, W, G.slopeT ω,
    fun _ _ _ => continuousOn_const, hW, ?_, ?_, hWj⟩
  · intro i j k
    refine (G.innerJet_cont ω i j k).continuousOn.congr ?_
    intro s hs
    simp only [d, ite_eq_left hs.2]
  · intro s hs
    exact ⟨by rw [d, ite_eq_right hs.not_ge], he _ hs⟩
  · intro i
    rw [d, ite_eq_left le_rfl, G.innerJet_T, add_sub_cancel_right]


/-! ## The area element in a fixed polar frame -/

lemma rotate_block (A : Endo) (b : V3 → V3) (θ φ : ℝ) :
    block (ehat b θ φ) A = (Rot (ψ b θ φ)).transpose *
      block ![eθ θ φ, eφ θ φ] A * Rot (ψ b θ φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, Rot, ehat, Matrix.mul_apply, Fin.sum_univ_two,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul] <;> ring

lemma area_eq (ω : ℝ × ℝ) (s : ℝ) (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    (G.ray ω).X.r s ^ 2 =
      (block ![eθ ω.1 ω.2, eφ ω.1 ω.2] (innerMap G.u G.T G.D s (nVec ω.1 ω.2))).det := by
  have h := congrArg Matrix.det (G.realize ω s hs).matrix
  rw [rotate_block, det_conj_rot] at h
  rw [h, (G.ray ω).X.r_sq hs.1, ← RotRay.Dt_eq, ← frame_det]
  simp [adj, Matrix.det_fin_two]
  ring

lemma map_continuous {X : Type*} [TopologicalSpace X]
    {s : X → ℝ} {y : X → ℝ × ℝ} (hs : Continuous s) (hy : Continuous y) :
    Continuous fun p => innerMap G.u G.T G.D (s p) (nVec (y p).1 (y p).2) := by
  have h := continuous_nVec.comp hy
  have hc : Continuous fun p => G.D (s p) (nVec (y p).1 (y p).2) :=
    G.hD.continuous.comp_continuous (h.prodMk hs)
      (fun _ => ⟨mem_of_mem_nhds (G.hU _ _), trivial⟩)
  exact ((hs.add (G.hu.continuous.comp h)).smul
    (continuous_const (y := ContinuousLinearMap.id ℝ V3))).add
    (((G.hT.continuous.comp h).sub hs).smul hc)

open NullPenrose.Characteristic.RotRay in
lemma determinant_continuous {X : Type*} [TopologicalSpace X]
    {s : X → ℝ} {y : X → ℝ × ℝ} (hs : Continuous s) (hy : Continuous y)
    (hr : ∀ p, s p ∈ Icc 0 (G.ray (y p)).X.T) :
    Continuous fun p => Dt (G.ray (y p)) (s p) := by
  have hC := G.map_continuous hs hy
  have he : (fun p => Dt (G.ray (y p)) (s p)) = fun p =>
      (block ![eθ (y p).1 (y p).2, eφ (y p).1 (y p).2]
        (innerMap G.u G.T G.D (s p) (nVec (y p).1 (y p).2))).det := by
    funext p
    rw [← G.area_eq _ _ (hr p), (G.ray (y p)).X.r_sq (hr p).1, Dt_eq]
  rw [he]
  have hc := continuous_eθ.comp hy
  have hd := continuous_eφ.comp hy
  simp only [Matrix.det_fin_two, block, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact (((hC.clm_apply hc).dotProduct hc).mul ((hC.clm_apply hd).dotProduct hd)).sub
    (((hC.clm_apply hd).dotProduct hc).mul ((hC.clm_apply hc).dotProduct hd))

lemma ri_continuous : Continuous fun ω : ℝ × ℝ => (G.ray ω).X.r 0 := by
  have h := G.determinant_continuous (continuous_const (y := (0 : ℝ))) continuous_id
    (fun ω => ⟨le_rfl, (G.ray ω).X.hT.le⟩)
  exact h.sqrt.congr fun ω => by rw [RotRay.Dt_eq]; rfl

lemma u_continuous : Continuous fun ω : ℝ × ℝ => (G.ray ω).X.u := by
  simp only [G.radius]
  exact G.hu.continuous.comp continuous_nVec

end GraphCoframe

end

end NullPenrose.Characteristic.Momentum
