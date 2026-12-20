module

public import NullPenrose.Characteristic.QuasilinearGrid
public import Mathlib

/-!
# Convergent sampling on periodic spatial grids

Integer lifts of floor coordinates produce a convergent representative
of each sample even at the period cuts. A common refining ultrafilter
gives simultaneous cluster values for every bounded finite-dimensional
array. All consistency estimates below hold on the full mesh sequence.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Limit

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : MatrixField F} {f : Point × F × V → F} {v : Point → V} {a b δ : ℝ}

def index (N : ℕ) (x : Space) (j : Axis) : ℤ := ⌊(N:ℝ)*x j⌋

def sample (N : ℕ) (x : Space) : Grid N := fun j => (index N x j : ZMod N)

def site (N : ℕ) (x : Space) : Space := fun j => (index N x j : ℝ)/(N:ℝ)

def axis (j : Axis) : Space := Pi.single j 1

theorem sample_period (N : ℕ) (x : Space) (z : Axis → ℤ) :
    sample N (fun j => x j + (z j : ℝ)) = sample N x := by
  funext j
  have hi : (N:ℝ) * (z j : ℝ) = (((N:ℤ) * z j : ℤ) : ℝ) := by push_cast; rfl
  simp only [sample,index,mul_add,hi,Int.floor_add_intCast]
  push_cast
  simp

variable (N : ℕ) [NeZero N]

theorem positive : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)

theorem mesh_period (t : ℝ) (x : Space) :
    ∃ z, (t,site N x) = translate (t,gridPoint (sample N x)) z := by
  refine ⟨fun j => index N x j / (N : ℤ),Prod.ext rfl ?_⟩
  funext j
  have he := (ZMod.val_intCast (n := N) (index N x j))
  have hv : (((sample N x j).val : ℤ)) + (N:ℤ)*(index N x j / (N:ℤ)) = index N x j := by
    rw [sample,he,Int.emod_add_mul_ediv]
  have hd := congrArg (Int.cast (R := ℝ)) hv
  push_cast at hd
  change (index N x j : ℝ) / (N:ℝ) =
    ((sample N x j).val : ℝ) / (N:ℝ) + ((index N x j / (N:ℤ) : ℤ) : ℝ)
  have hn := positive N
  field_simp
  linarith

theorem site_error (x : Space) (j : Axis) : |site N x j - x j| ≤ (N:ℝ)⁻¹ := by
  have hn := positive N
  rw [abs_le]
  unfold site index
  constructor <;> field_simp <;>
    linarith [Int.floor_le ((N:ℝ)*x j), Int.lt_floor_add_one ((N:ℝ)*x j)]

def offset (N : ℕ) (x : Space) (j : Axis) (s : ℝ) :=
  index N (x + s • axis j) j - index N x j

omit [NeZero N] in
theorem sample_shift (x : Space) (j : Axis) (s : ℝ) :
    sample N (x + s • axis j) = sample N x + offset N x j s • (Pi.single j 1 : Grid N) := by
  funext k
  by_cases he : k = j
  · subst k
    simp [sample,offset,zsmul_eq_mul]
  simp [sample,index,axis,Pi.single_eq_of_ne he]

omit [NeZero N] in
theorem offset_eq (x : Space) (j : Axis) (s : ℝ) :
    (offset N x j s : ℝ)/(N:ℝ) = site N (x + s • axis j) j - site N x j := by
  rw [offset,Int.cast_sub,sub_div,site,site]

def meshFilter : Filter ℕ := (Ultrafilter.of atTop).toFilter

instance : meshFilter.NeBot := Ultrafilter.neBot _

theorem mesh_le : meshFilter ≤ atTop := Ultrafilter.of_le _

theorem mesh_small : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹) meshFilter (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mono_left
    mesh_le

theorem mesh_approaches (x : Space) :
    Tendsto (fun n => site (n+1) x) meshFilter (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ mesh_small
  filter_upwards with n
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (positive (n+1)).le)).mpr
  intro j
  rw [Real.norm_eq_abs]
  exact site_error _ _ _

theorem offset_approaches (x : Space) (j : Axis) (s : ℝ) :
    Tendsto (fun n => (offset (n+1) x j s : ℝ)/((n+1:ℕ):ℝ)) meshFilter (𝓝 s) := by
  simp_rw [offset_eq]
  simpa [axis] using (tendsto_pi_nhds.mp (mesh_approaches (x + s • axis j)) j).sub
    (tendsto_pi_nhds.mp (mesh_approaches x) j)

theorem extract [FiniteDimensional ℝ F] (u : ℕ → F) (K : ℝ) (h : ∀ n, ‖u n‖ ≤ K) :
    ∃ x, Tendsto u meshFilter (𝓝 x) := by
  let := FiniteDimensional.proper ℝ F
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:F) K).ultrafilter_le_nhds
    ((Ultrafilter.of atTop).map u) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact Eventually.of_forall fun n => by simpa using h n)
  exact ⟨x,by rwa [Ultrafilter.coe_map] at hx⟩

end Limit

end NullPenrose.Characteristic.Quasilinear
