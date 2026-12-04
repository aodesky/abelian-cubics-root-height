import Cubic.QuadraticCorrespondence.KummerIsogenyMap
import Cubic.QuadraticCorrespondence.GeometricQuotientFibres
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Algebra.Rat

/-!
# The fibres of the isogeny `φ` are `C₃`-torsors

`ker φ = ker π = C₃` is derived as in the remark: since `ι ∘ π = φ` and `ι` is an isomorphism,
`ker φ = ker π`, and over a field containing `E` the fibres of `π` are the `C₃`-orbits
(`GeometricQuotientFibres.quotientPoint_eq_iff`). An integral domain is reduced to the
algebraic closure of its fraction field.

For `α ∈ Eˣ`, the fibre `φ⁻¹(α)` of `φ(z) = z² z̄⁻¹` is stable under multiplication by
`C₃ = {1, ζ, ζ²}`. Over an integral domain any two of its points differ by a unique element
of `C₃` (since `ker φ = C₃`), and over an algebraically closed field it is nonempty, so it
consists of exactly three geometric points permuted simply transitively by `C₃`.
Nonemptiness comes from the lift of the rational point `ι⁻¹(α)` of `T` to the cover,
through `φ⁻¹(α) = π⁻¹(ι⁻¹(α))`.
-/

noncomputable section

namespace Cubic.QuadraticCorrespondence.KummerIsogenyFibres

open scoped TensorProduct
open CyclotomicField KummerIsogenyMap RationalCoverFunctor RationalCoefficientFormula
open Cubic.OrbitParametrization.CyclicGroupAlgebra

/-- The fibre `φ⁻¹(α)` on `A`-points. -/
def fibre (A : Type*) [CommRing A] [Algebra ℚ A] (α : Eˣ) : Set (E ⊗[ℚ] A)ˣ :=
  {z | isogeny A z = baseUnit A α}

section Kernel

/-- Over a field containing `E`, `ker φ = ker π = C₃`: by `ι ∘ π = φ` and injectivity of `ι`,
`φ(z) = 1` means `π(h) = π(1)` for the point `h` of the cover with `χ₁(h) = z`, and the
fibres of `π` are the `C₃`-orbits. -/
theorem isogeny_eq_one_iff_of_field (K : Type*) [Field K] [Algebra ℚ K] [Algebra E K]
    [IsScalarTower ℚ E K] (z : (E ⊗[ℚ] K)ˣ) :
    isogeny K z = 1 ↔ ∃ i, z = cyclicPoint K i := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  constructor
  · intro hz
    set h := (coverUnitEquiv K).symm z
    have hhz : coverUnitEquiv K h = z := (coverUnitEquiv K).apply_symm_apply z
    have hπ : RationalQuotientFunctor.quotientPoint K h =
        RationalQuotientFunctor.quotientPoint K 1 := by
      apply (CyclotomicRestrictionScalars.quotientRestrictionScalarsEquiv K).injective
      rw [isogeny_coverUnitEquiv K h, isogeny_coverUnitEquiv K 1, hhz, hz,
        map_one (coverUnitEquiv K), map_one (isogeny K)]
    obtain ⟨i, hi⟩ := (GeometricQuotientFibres.quotientPoint_eq_iff h 1).mp hπ
    refine ⟨i, ?_⟩
    rw [← hhz, hi, mul_one]
    rfl
  · rintro ⟨i, rfl⟩
    exact isogeny_cyclicPoint K i

/-- Kernel elements over `A` are detected in any algebraically closed field receiving `A`. -/
theorem exists_cyclicPoint_of_embedding {A : Type*} [CommRing A] [Algebra ℚ A]
    (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosed K] (j : A →ₐ[ℚ] K)
    (hj : Function.Injective j) {z : (E ⊗[ℚ] A)ˣ} (hz : isogeny A z = 1) :
    ∃ i, z = cyclicPoint A i := by
  let e : E →ₐ[ℚ] K := IsAlgClosed.lift
  letI : Algebra E K := e.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq (fun q => (e.commutes q).symm)
  obtain ⟨i, hi⟩ := (isogeny_eq_one_iff_of_field K (baseChange A j z)).mp (by
    rw [isogeny_baseChange, hz, map_one])
  refine ⟨i, baseChange_injective A j hj ?_⟩
  rw [hi, baseChange_cyclicPoint]

/-- Over an integral domain `A`, `ker φ = ker π = C₃`. The points are compared in the algebraic
closure `K` of the fraction field, which receives `E`, through the injective base change
`(E ⊗ A)ˣ → (E ⊗ K)ˣ`. -/
theorem isogeny_eq_one_iff (A : Type*) [CommRing A] [IsDomain A] [Algebra ℚ A]
    (z : (E ⊗[ℚ] A)ˣ) : isogeny A z = 1 ↔ ∃ i, z = cyclicPoint A i := by
  constructor
  · intro hz
    let K := AlgebraicClosure (FractionRing A)
    let jr : A →+* K := (algebraMap (FractionRing A) K).comp (algebraMap A (FractionRing A))
    let j : A →ₐ[ℚ] K :=
      { jr with commutes' := fun q => jr.map_rat_algebraMap q }
    have hj : Function.Injective j := by
      change Function.Injective jr
      rw [RingHom.coe_comp]
      exact (algebraMap (FractionRing A) K).injective.comp
        (IsFractionRing.injective A (FractionRing A))
    exact exists_cyclicPoint_of_embedding K j hj hz
  · rintro ⟨i, rfl⟩
    exact isogeny_cyclicPoint A i

end Kernel

section Torsor

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem mem_fibre {α : Eˣ} {z : (E ⊗[ℚ] A)ˣ} : z ∈ fibre A α ↔ isogeny A z = baseUnit A α :=
  Iff.rfl

/-- `C₃` acts on each fibre. -/
theorem cyclicPoint_mul_mem {α : Eˣ} {z : (E ⊗[ℚ] A)ˣ} (hz : z ∈ fibre A α)
    (i : Multiplicative (ZMod 3)) : cyclicPoint A i * z ∈ fibre A α := by
  rw [mem_fibre, map_mul, isogeny_cyclicPoint, one_mul]
  exact hz

variable [IsDomain A]

theorem exists_shift {α : Eˣ} {z w : (E ⊗[ℚ] A)ˣ} (hz : z ∈ fibre A α) (hw : w ∈ fibre A α) :
    ∃ i, w = cyclicPoint A i * z := by
  obtain ⟨i, hi⟩ := (isogeny_eq_one_iff A (w * z⁻¹)).mp (by
    rw [map_mul, map_inv, mem_fibre.mp hz, mem_fibre.mp hw, mul_inv_cancel])
  exact ⟨i, by rw [← hi, inv_mul_cancel_right]⟩

theorem shift_unique {z : (E ⊗[ℚ] A)ˣ} {i j : Multiplicative (ZMod 3)}
    (hc : cyclicPoint A i * z = cyclicPoint A j * z) : i = j :=
  cyclicPoint_injective A (mul_right_cancel hc)

/-- `C₃` permutes each fibre simply transitively. -/
theorem existsUnique_shift {α : Eˣ} {z w : (E ⊗[ℚ] A)ˣ} (hz : z ∈ fibre A α)
    (hw : w ∈ fibre A α) : ∃! i, w = cyclicPoint A i * z := by
  obtain ⟨i, hi⟩ := exists_shift hz hw
  exact ⟨i, hi, fun j hj => shift_unique (hj.symm.trans hi)⟩

end Torsor

section Geometric

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- Over an algebraically closed `E`-field, the rational point `ι⁻¹(α)` lifts to the cover. -/
theorem exists_lift_point [Algebra E K] [IsScalarTower ℚ E K] [IsAlgClosed K] (α : Eˣ) :
    ∃ h : traceOneUnits K, isogeny K (coverUnitEquiv K h) = baseUnit K α := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨h, hh⟩ := GeometricQuotientFibres.quotientPoint_surjective (K := K)
    ((Algebra.ofId ℚ K).comp (parameterEquiv.symm α))
  exact ⟨h, (isogeny_eq_baseUnit_iff K α h).mpr hh⟩

/-- Every algebraically closed field over `ℚ` receives `E`. -/
def embedding [IsAlgClosed K] : E →ₐ[ℚ] K := IsAlgClosed.lift

theorem fibre_nonempty [IsAlgClosed K] (α : Eˣ) : (fibre K α).Nonempty := by
  letI : Algebra E K := (embedding K).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ E K :=
    IsScalarTower.of_algebraMap_eq (fun q => ((embedding K).commutes q).symm)
  obtain ⟨h, hh⟩ := exists_lift_point K α
  exact ⟨coverUnitEquiv K h, hh⟩

/-- The `C₃`-orbit map of a point of the fibre is a bijection onto the fibre. -/
def orbitEquiv [IsAlgClosed K] (α : Eˣ) :
    Multiplicative (ZMod 3) ≃ fibre K α := by
  classical
  let z := (fibre_nonempty K α).some
  have hz : z ∈ fibre K α := (fibre_nonempty K α).some_mem
  refine Equiv.ofBijective (fun i => ⟨cyclicPoint K i * z, cyclicPoint_mul_mem hz i⟩) ⟨?_, ?_⟩
  · intro i j hc
    exact shift_unique (congrArg Subtype.val hc)
  · rintro ⟨w, hw⟩
    obtain ⟨i, hi⟩ := exists_shift hz hw
    exact ⟨i, Subtype.ext hi.symm⟩

/-- `φ⁻¹(α)` consists of three geometric points. -/
theorem fibre_card [IsAlgClosed K] (α : Eˣ) : Nat.card (fibre K α) = 3 := by
  rw [← Nat.card_congr (orbitEquiv K α), Nat.card_eq_fintype_card]
  rfl

end Geometric

end Cubic.QuadraticCorrespondence.KummerIsogenyFibres
