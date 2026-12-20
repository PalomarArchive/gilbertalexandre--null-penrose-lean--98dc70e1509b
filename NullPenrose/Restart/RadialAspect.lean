module

public import NullPenrose.Restart.RadialNull
public import NullPenrose.Restart.RadialMaxwell

/-!
# The intrinsic charged observation on round sections of the radial chart
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.RadialChart

noncomputable section

open Matrix Function Set Filter Topology
open scoped ContDiff


def angles : Finset Index := {2,3}

/-- Angular Riemann component Rᵏ₃₂₃ computed in the induced metric.
The metric is block diagonal, so the angular Christoffel symbols of
the induced metric agree with the corresponding ambient symbols. -/
def sectional (g : Point → Mat) (p : Point) (k : Index) :=
  let Γ := christoffel g
  pd 2 (fun q => Γ q k 3 3) p - pd 3 (fun q => Γ q k 2 3) p +
    ∑ m ∈ angles, (Γ p k 2 m * Γ p m 3 3 - Γ p k 3 m * Γ p m 2 3)

def gauss (g : Point → Mat) (p : Point) :=
  (∑ k ∈ angles, g p 2 k * sectional g p k) /
    (g p 2 2 * g p 3 3 - g p 2 3 * g p 3 2)

def normalConnection (g : Point → Mat) (N : Point → Point) (p : Point) (i : Index) :=
  -pair (g p) (covariant g outgoing p i) (N p)

def Z (g : Point → Mat) (N : Point → Point) (p : Point) (i : Index) :=
  normalConnection g N p i - pd i (fun q => Real.log (expansion g outgoing q)) p

def normSq (g : Point → Mat) (z : Point → Point) (p : Point) :=
  ∑ i ∈ angles, ∑ j ∈ angles, (g p)⁻¹ i j * z p i * z p j

def divScreen (g : Point → Mat) (z : Point → Point) (p : Point) :=
  ∑ i ∈ angles, ∑ j ∈ angles, (g p)⁻¹ i j *
    (pd i (fun q => z q j) p - ∑ k ∈ angles, christoffel g p k i j * z p k)

namespace Profile

variable (P : Profile)

theorem sectional_eq (p : Point) :
    sectional P.metric p 2 = σ (p 2) (p 3)^2 := by
  obtain ⟨hx,hz,_,_⟩ := logarithmic (p 2) (p 3)
  have hn := hx.neg.deriv
  simp only [Pi.neg_def] at hn
  simp only [sectional,P.connection]
  simp [angles,gammaTable,pd,-neg_mul,hz.deriv,hn]
  linear_combination spherical (p 2) (p 3)

theorem gauss_eq (p : Point) : gauss P.metric p = 1 / P.r (p 0)^2 := by
  have hp := P.pos (p 0)
  have hc := scale_pos (p 2) (p 3)
  simp only [gauss,angles,Finset.sum_insert (by decide : (2:Index) ∉ ({3} : Finset Index)),
    Finset.sum_singleton,P.sectional_eq]
  simp [metric,metricTable,height]
  field_simp


theorem Z_zero (p : Point) (i : Index) (hi : i ∈ angles) :
    Z P.metric P.inward p i = 0 := by
  simp only [Z,normalConnection,P.torsion p i hi,P.outgoing_expansion]
  simp only [angles,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> simp [pd]

theorem norm_zero (p : Point) : normSq P.metric (Z P.metric P.inward) p = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  rw [P.Z_zero p i hi,mul_zero,zero_mul]

theorem divergence_zero (p : Point) :
    divScreen P.metric (Z P.metric P.inward) p = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  have hh : ∀ q, Z P.metric P.inward q j = 0 := fun q => P.Z_zero q j hj
  have hk : (∑ k ∈ angles, christoffel P.metric p k i j * Z P.metric P.inward p k) = 0 :=
    Finset.sum_eq_zero fun k h => by rw [P.Z_zero p k h,mul_zero]
  rw [hk]
  simp [pd,hh]

/-- The charged integrand of the sphere average, prior to division by two. -/
def aspect (Q ν : ℝ) (p : Point) :=
  let z := Z P.metric P.inward
  let E := pair (P.field Q p) generator (P.inward p)
  let B := P.field Q p 2 3 / P.height p
  P.r (p 0)^3 * (gauss P.metric p +
    expansion P.metric outgoing p * expansion P.metric P.inward p / 2 +
    divScreen P.metric z p + normSq P.metric z p / 3 + ν + E^2 + B^2)

theorem electric (Q : ℝ) (p : Point) :
    pair (P.field Q p) generator (P.inward p) = Q / P.r (p 0)^2 := by
  simp [pair,dotProduct,mulVec,Fin.sum_univ_four,generator,field,electricTable,
    inward,transverse]

theorem aspect_eq (Q ν : ℝ) (p : Point) :
    P.aspect Q ν p =
      P.r (p 0) * (1 - P.a (p 0) * deriv P.r (p 0) ^ 2) + ν * P.r (p 0)^3 + Q^2 / P.r (p 0) := by
  have hp := P.pos (p 0)
  simp only [aspect,P.gauss_eq,P.outgoing_expansion,P.inward_expansion,P.norm_zero,
    P.divergence_zero,P.electric]
  simp [field,electricTable]
  field_simp
  ring

end Profile

end

end NullPenrose.ShearedFit.RN.RadialChart
