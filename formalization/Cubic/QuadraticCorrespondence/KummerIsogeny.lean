import Cubic.QuadraticCorrespondence.KummerIsogenyFibres
import Cubic.QuadraticCorrespondence.QuotientGaloisAction
import Cubic.QuadraticCorrespondence.GroupAlgebraSplitting
import Cubic.QuadraticCorrespondence.KummerIsogenyCohomology
import CubicTargets.QuadraticCorrespondence.KummerIsogeny
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Proof of `rem:kummerIsogeny`

The fibre derivation of the formula of `prop:cyclotomicParametrization`. Let `K` be a field
containing `E`, `α ∈ Eˣ` with norm `N`, and `h ∈ 𝒢₁(K)` a point of `φ⁻¹(α)`, with
`(r₁, r₂) = (χ₁(h), χ₂(h))`.

* `first_sq_mul_inv`, `second_sq_mul_inv`: `r₁² r₂⁻¹ = α` and `r₂² r₁⁻¹ = ᾱ`;
  `first_mul_second`, `first_cube`, `second_cube`: `r₁r₂ = N`, `r₁³ = Nα`, `r₂³ = Nᾱ`.
* `cover_eq_idempotents`, `coefficient_eq`: `h = v₀' + r₁ v₁' + r₂ v₂'`, whose coefficient of
  `σ^j` is `(1 + ζ^{-j} r₁ + ζ^j r₂)/3`. The idempotents `v_j'` are characterized by their
  character values (`toSpectral_idempotent₀` and its companions).
* `polynomial_eq_prod`: these coefficients are the roots of the characteristic polynomial `f`
  of `ι⁻¹(α)`; the descent of `e₂, e₃` from the cover is
  `DescendedCoefficients.quotientPoint_linearCoefficient` and `…constantCoefficient`.
* `twentySeven_mul_eq`: expanding the product and using `r₁r₂ = N` and
  `r₁³ + r₂³ = N(α + ᾱ)` gives `27f = ∏ⱼ (3t - 1 - ζ^{-j} r₁ - ζ^j r₂)
  = (3t-1)³ - 3N(3t-1) - N(α+ᾱ)`.
* `coefficient_formula`: the proposition's formula, proved this way. This is a second proof;
  it does not use `RationalCoefficientFormula.characteristicPolynomial_eq`.

The assembly `«rem:kummerIsogeny»` is at the end of this file.
-/

noncomputable section

namespace Cubic.QuadraticCorrespondence.KummerIsogeny

open scoped TensorProduct
open Polynomial
open CyclotomicField CyclotomicTorusGalois CyclotomicRestrictionScalars KummerIsogenyMap
open KummerIsogenyFibres RationalCoverFunctor RationalCoefficientFormula
open Cubic.OrbitParametrization.CyclicGroupAlgebra Cubic.ToricHeights.TraceOneCharacters

section Fibre

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra E K] [IsScalarTower ℚ E K]

/-- The image of `ζ` in `K`. -/
abbrev zetaK : K := algebraMap E K zeta

omit [Algebra ℚ K] [IsScalarTower ℚ E K] in
theorem zetaK_relation : (zetaK : K) ^ 2 + zetaK + 1 = 0 :=
  SplitCoverFunctor.root_relation zeta zeta_relation

omit [Algebra ℚ K] [IsScalarTower ℚ E K] in
theorem zetaK_cube : (zetaK : K) ^ 3 = 1 := root_cube _ zetaK_relation

omit [Algebra ℚ K] [IsScalarTower ℚ E K] in
theorem zetaK_ne_zero : (zetaK : K) ≠ 0 := by
  intro hc
  have := zetaK_cube (K := K)
  rw [hc] at this
  norm_num at this

omit [Algebra ℚ K] [IsScalarTower ℚ E K] in
theorem zetaK_inv : (zetaK : K)⁻¹ = zetaK ^ 2 := by
  rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right]
  rw [← pow_succ, zetaK_cube]

omit [Algebra E K] [IsScalarTower ℚ E K] in
theorem charZero : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective

omit [Algebra E K] [IsScalarTower ℚ E K] [Algebra ℚ K] in
theorem coordinates_zero (x y z : K) : coordinates K x y z 0 = x := by
  simp [coordinates, show (2 : ZMod 3) ≠ 0 by decide]

omit [Algebra E K] [IsScalarTower ℚ E K] [Algebra ℚ K] in
theorem coordinates_one (x y z : K) : coordinates K x y z 1 = y := by
  simp [coordinates, show (2 : ZMod 3) ≠ 1 by decide]

omit [Algebra E K] [IsScalarTower ℚ E K] [Algebra ℚ K] in
theorem coordinates_two (x y z : K) : coordinates K x y z 2 = z := by
  simp [coordinates, show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide]

/-- `r₁ = χ₁(h)`. -/
def firstValue (h : traceOneUnits K) : K := (firstCharacter zetaK zetaK_relation h : K)

/-- `r₂ = χ₂(h)`. -/
def secondValue (h : traceOneUnits K) : K := (secondCharacter zetaK zetaK_relation h : K)

omit [Algebra ℚ K] [IsScalarTower ℚ E K] in
theorem firstValue_ne_zero (h : traceOneUnits K) : firstValue h ≠ 0 := Units.ne_zero _

omit [Algebra ℚ K] [IsScalarTower ℚ E K] in
theorem secondValue_ne_zero (h : traceOneUnits K) : secondValue h ≠ 0 := Units.ne_zero _

/-- `v₀' = (1 + σ + σ²)/3`. -/
def idempotent₀ : GroupAlgebra K := coordinates K (1 / 3) (1 / 3) (1 / 3)

/-- `v₁' = (1 + ζ²σ + ζσ²)/3`. -/
def idempotent₁ : GroupAlgebra K := coordinates K (1 / 3) (zetaK ^ 2 / 3) (zetaK / 3)

/-- `v₂' = (1 + ζσ + ζ²σ²)/3`. -/
def idempotent₂ : GroupAlgebra K := coordinates K (1 / 3) (zetaK / 3) (zetaK ^ 2 / 3)

local notation "spec" => GroupAlgebraSplitting.toSpectral (zetaK : K) zetaK_relation

omit [IsScalarTower ℚ E K] in
/-- The characters `(χ₀, χ₁, χ₂)` take the values `(1, 0, 0)` on `v₀'`. Since the character
map is an algebra isomorphism (`GroupAlgebraSplitting.spectralEquiv`), the `v_j'` are
orthogonal idempotents with sum `1`. -/
theorem toSpectral_idempotent₀ : spec (idempotent₀ (K := K)) = (1, 0, 0) := by
  haveI := charZero (K := K)
  have hc := zetaK_relation (K := K)
  rw [idempotent₀, GroupAlgebraSplitting.toSpectral_coordinates]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp
  · ring
  · linear_combination (1 / 3 : K) * hc
  · linear_combination (1 / 3 : K) * hc

omit [IsScalarTower ℚ E K] in
theorem toSpectral_idempotent₁ : spec (idempotent₁ (K := K)) = (0, 1, 0) := by
  haveI := charZero (K := K)
  have hc := zetaK_relation (K := K)
  have h3 := zetaK_cube (K := K)
  rw [idempotent₁, GroupAlgebraSplitting.toSpectral_coordinates]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp
  · linear_combination (1 / 3 : K) * hc
  · linear_combination (2 / 3 : K) * h3
  · linear_combination (1 / 3 : K) * hc + (1 / 3 : K) * zetaK * h3

omit [IsScalarTower ℚ E K] in
theorem toSpectral_idempotent₂ : spec (idempotent₂ (K := K)) = (0, 0, 1) := by
  haveI := charZero (K := K)
  have hc := zetaK_relation (K := K)
  have h3 := zetaK_cube (K := K)
  rw [idempotent₂, GroupAlgebraSplitting.toSpectral_coordinates]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp
  · linear_combination (1 / 3 : K) * hc
  · linear_combination (1 / 3 : K) * hc + (1 / 3 : K) * zetaK * h3
  · linear_combination (2 / 3 : K) * h3

omit [Algebra ℚ K] [IsScalarTower ℚ E K] in
theorem toSpectral_cover (h : traceOneUnits K) :
    spec (h.val : GroupAlgebra K) = (1, firstValue h, secondValue h) := by
  refine Prod.ext (augmentation_traceOneUnit K h) (Prod.ext rfl rfl)

omit [IsScalarTower ℚ E K] in
/-- `h = v₀' + r₁ v₁' + r₂ v₂'`, since `χ₀(h) = 1` and the `v_j'` are the idempotents of the
character decomposition. -/
theorem cover_eq_idempotents (h : traceOneUnits K) :
    (h.val : GroupAlgebra K) =
      idempotent₀ + firstValue h • idempotent₁ + secondValue h • idempotent₂ := by
  apply (GroupAlgebraSplitting.spectralEquiv (zetaK : K) zetaK_relation).injective
  change spec _ = spec _
  rw [toSpectral_cover, map_add, map_add, map_smul, map_smul, toSpectral_idempotent₀,
    toSpectral_idempotent₁, toSpectral_idempotent₂]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

omit [IsScalarTower ℚ E K] in
/-- The coefficient of `σ^j` in `h` is `(1 + ζ^{-j} r₁ + ζ^j r₂)/3`. -/
theorem coefficient_eq (h : traceOneUnits K) (j : ZMod 3) :
    (h.val : GroupAlgebra K) j =
      (1 + zetaK⁻¹ ^ j.val * firstValue h + zetaK ^ j.val * secondValue h) / 3 := by
  rw [cover_eq_idempotents h, zetaK_inv]
  erw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
  simp only [smul_eq_mul]
  have h3 := zetaK_cube (K := K)
  haveI := charZero (K := K)
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · simp only [idempotent₀, idempotent₁, idempotent₂, coordinates_zero]
    change _ = (1 + (zetaK ^ 2) ^ 0 * _ + zetaK ^ 0 * _) / 3
    ring
  · simp only [idempotent₀, idempotent₁, idempotent₂, coordinates_one]
    change _ = (1 + (zetaK ^ 2) ^ 1 * _ + zetaK ^ 1 * _) / 3
    ring
  · simp only [idempotent₀, idempotent₁, idempotent₂, coordinates_two]
    change _ = (1 + (zetaK ^ 2) ^ 2 * _ + zetaK ^ 2 * _) / 3
    linear_combination (-(firstValue h / 3)) * zetaK * h3

open GeometricQuotientFibres in
theorem collapse_coverUnitEquiv (h : traceOneUnits K) :
    collapse (coverUnitEquiv K h : E ⊗[ℚ] K) = firstValue h := by
  rw [coverUnitEquiv_val]
  simp only [map_add, collapse, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, map_one,
    AlgHom.id_apply, one_mul, map_pow, firstValue, firstCharacter, character_val]
  ring

open GeometricQuotientFibres in
theorem collapse_conjugate_coverUnitEquiv (h : traceOneUnits K) :
    collapse (baseChangeConjugation K (coverUnitEquiv K h : E ⊗[ℚ] K)) = secondValue h := by
  have h4 : (zetaK : K) ^ 4 = zetaK := root_fourth _ zetaK_relation
  rw [coverUnitEquiv_val]
  simp only [map_add, CyclotomicScalarDescent.conjugation_tmul, map_one, map_pow,
    conjugation_zeta_sq, collapse, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
    AlgHom.id_apply, one_mul, secondValue, secondCharacter_val]
  rw [← pow_mul]
  change (h.val : GroupAlgebra K) 0 + zetaK ^ 2 * _ + zetaK ^ 4 * _ = _
  rw [h4]
  ring

open GeometricQuotientFibres in
theorem collapse_baseUnit (c : Eˣ) :
    collapse (baseUnit K c : E ⊗[ℚ] K) = algebraMap E K c :=
  collapse.commutes (c : E)

variable {α : Eˣ} {h : traceOneUnits K}

open GeometricQuotientFibres in
/-- `r₁² r₂⁻¹ = α`. -/
theorem first_sq_mul_inv (hh : isogeny K (coverUnitEquiv K h) = baseUnit K α) :
    firstValue h ^ 2 * (secondValue h)⁻¹ = algebraMap E K α := by
  have hc := congrArg (fun u : (E ⊗[ℚ] K)ˣ => collapse (u : E ⊗[ℚ] K)) hh
  simp only [isogeny_apply, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
    map_units_inv] at hc
  rw [collapse_coverUnitEquiv, collapse_baseUnit] at hc
  rwa [show collapse (conjugateUnit K (coverUnitEquiv K h) : E ⊗[ℚ] K) = secondValue h from
    collapse_conjugate_coverUnitEquiv h] at hc

open GeometricQuotientFibres in
/-- `r₂² r₁⁻¹ = ᾱ`. -/
theorem second_sq_mul_inv (hh : isogeny K (coverUnitEquiv K h) = baseUnit K α) :
    secondValue h ^ 2 * (firstValue h)⁻¹ = algebraMap E K (conjugation α) := by
  have hc := congrArg (fun u : (E ⊗[ℚ] K)ˣ => collapse (conjugateUnit K u : E ⊗[ℚ] K)) hh
  simp only [conjugateUnit_isogeny, conjugateUnit_baseUnit, Units.val_mul,
    Units.val_pow_eq_pow_val, map_mul, map_pow, map_units_inv] at hc
  rw [collapse_baseUnit, collapse_coverUnitEquiv] at hc
  rwa [show collapse (conjugateUnit K (coverUnitEquiv K h) : E ⊗[ℚ] K) = secondValue h from
    collapse_conjugate_coverUnitEquiv h] at hc

theorem norm_algebraMap (α : Eˣ) :
    algebraMap ℚ K (Algebra.norm ℚ (α : E)) =
      algebraMap E K α * algebraMap E K (conjugation α) := by
  rw [IsScalarTower.algebraMap_apply ℚ E K, norm_eq_mul_conjugation, map_mul]

/-- `r₁r₂ = N`. -/
theorem first_mul_second (hh : isogeny K (coverUnitEquiv K h) = baseUnit K α) :
    firstValue h * secondValue h = algebraMap ℚ K (Algebra.norm ℚ (α : E)) := by
  rw [norm_algebraMap, ← first_sq_mul_inv hh, ← second_sq_mul_inv hh]
  field_simp [firstValue_ne_zero h, secondValue_ne_zero h]

/-- `r₁³ = Nα`. -/
theorem first_cube (hh : isogeny K (coverUnitEquiv K h) = baseUnit K α) :
    firstValue h ^ 3 = algebraMap ℚ K (Algebra.norm ℚ (α : E)) * algebraMap E K α := by
  rw [← first_mul_second hh, ← first_sq_mul_inv hh]
  field_simp [secondValue_ne_zero h]

/-- `r₂³ = Nᾱ`. -/
theorem second_cube (hh : isogeny K (coverUnitEquiv K h) = baseUnit K α) :
    secondValue h ^ 3 =
      algebraMap ℚ K (Algebra.norm ℚ (α : E)) * algebraMap E K (conjugation α) := by
  rw [← first_mul_second hh, ← second_sq_mul_inv hh]
  field_simp [firstValue_ne_zero h]

omit [IsScalarTower ℚ E K] in
/-- The coefficients `(1 + ζ^{-j} r₁ + ζ^j r₂)/3` of `h` are the roots of the characteristic
polynomial `f` of `ι⁻¹(α)`. -/
theorem polynomial_eq_prod (hh : isogeny K (coverUnitEquiv K h) = baseUnit K α) :
    (DescendedCoefficients.characteristicPolynomial (parameterEquiv.symm α)).map
        (algebraMap ℚ K) =
      ∏ j : Fin 3, (X - C ((1 + zetaK⁻¹ ^ (j : ℕ) * firstValue h +
        zetaK ^ (j : ℕ) * secondValue h) / 3)) := by
  haveI := charZero (K := K)
  have hp := (isogeny_eq_baseUnit_iff K α h).mp hh
  rw [QuotientGaloisAction.polynomial_eq_prod _ h hp, Fin.prod_univ_three,
    coefficient_eq h 0, coefficient_eq h 1, coefficient_eq h 2]
  rfl

/-- Expanding the product and using `r₁r₂ = N` and `r₁³ + r₂³ = N(α + ᾱ)`:
`27f = ∏ⱼ (3t - 1 - ζ^{-j} r₁ - ζ^j r₂) = (3t-1)³ - 3N(3t-1) - N(α+ᾱ)`. -/
theorem twentySeven_mul_eq (hh : isogeny K (coverUnitEquiv K h) = baseUnit K α) :
    C 27 * (DescendedCoefficients.characteristicPolynomial (parameterEquiv.symm α)).map
        (algebraMap ℚ K) =
      ∏ j : Fin 3, (C 3 * X - 1 - C (zetaK⁻¹ ^ (j : ℕ) * firstValue h +
        zetaK ^ (j : ℕ) * secondValue h)) ∧
    ∏ j : Fin 3, (C 3 * X - 1 - C (zetaK⁻¹ ^ (j : ℕ) * firstValue h +
        zetaK ^ (j : ℕ) * secondValue h)) =
      (C 3 * X - 1) ^ 3 - C (3 * algebraMap ℚ K (Algebra.norm ℚ (α : E))) * (C 3 * X - 1) -
        C (algebraMap ℚ K (Algebra.norm ℚ (α : E)) *
          (algebraMap E K α + algebraMap E K (conjugation α))) := by
  haveI := charZero (K := K)
  haveI : Infinite K := Infinite.of_injective _ (algebraMap ℚ K).injective
  have hz := zetaK_relation (K := K)
  have hrs := first_mul_second hh
  have hr3 := first_cube hh
  have hs3 := second_cube hh
  have h4 : ((zetaK : K) ^ 2) ^ 2 = zetaK := by rw [← pow_mul]; exact root_fourth _ hz
  rw [polynomial_eq_prod hh]
  constructor
  · apply Polynomial.funext
    intro t
    simp only [Fin.prod_univ_three, eval_mul, eval_sub, eval_C, eval_X, eval_one]
    field_simp
    ring
  · apply Polynomial.funext
    intro t
    simp only [Fin.prod_univ_three, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_pow,
      zetaK_inv, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, h4]
    set r₁ := firstValue h
    set r₂ := secondValue h
    set Z : K := zetaK
    set U : K := 3 * t - 1
    linear_combination (-(r₁ + r₂ - U) * (r₁ ^ 2 * Z - r₁ ^ 2 + r₁ * r₂ * Z ^ 2 - r₁ * r₂ * Z + r₁ * r₂ -
      r₁ * U + r₂ ^ 2 * Z - r₂ ^ 2 - r₂ * U)) * hz -
      3 * U * hrs - hr3 - hs3

end Fibre

private theorem cubic_identity (N T : ℚ) :
    C 27 * CorrespondencePolynomials.cubic ((1 - N) / 3) ((N * (3 - T) - 1) / 27) =
      (C 3 * X - 1) ^ 3 - C (3 * N) * (C 3 * X - 1) - C (N * T) := by
  apply Polynomial.funext
  intro t
  simp only [CorrespondencePolynomials.cubic, eval_mul, eval_sub, eval_add, eval_C, eval_X,
    eval_one, eval_pow]
  ring

/-- The formula of `prop:cyclotomicParametrization`, derived from the fibres of `φ`: lift
`ι⁻¹(α)` to a geometric point `h` of `φ⁻¹(α)` and apply `twentySeven_mul_eq`. -/
theorem coefficient_formula (p : CyclotomicTorusGalois.quotientFixedRing →ₐ[ℚ] ℚ) :
    DescendedCoefficients.characteristicPolynomial p =
      CorrespondencePolynomials.cubic ((1 - Algebra.norm ℚ (parameterEquiv p : E)) / 3)
        ((Algebra.norm ℚ (parameterEquiv p : E) *
          (3 - Algebra.trace ℚ E (parameterEquiv p : E)) - 1) / 27) := by
  set α := parameterEquiv p
  set N := Algebra.norm ℚ (α : E)
  set T := Algebra.trace ℚ E (α : E)
  have hp : p = parameterEquiv.symm α := (parameterEquiv.symm_apply_apply p).symm
  let K := AlgebraicClosure E
  obtain ⟨h, hh⟩ := KummerIsogenyFibres.exists_lift_point K α
  obtain ⟨h1, h2⟩ := twentySeven_mul_eq hh
  have hT : algebraMap E K α + algebraMap E K (conjugation α) = algebraMap ℚ K T := by
    rw [IsScalarTower.algebraMap_apply ℚ E K, trace_eq_add_conjugation, map_add]
  have key : (C 27 * DescendedCoefficients.characteristicPolynomial p).map (algebraMap ℚ K) =
      ((C 3 * X - 1) ^ 3 - C (3 * N) * (C 3 * X - 1) - C (N * T)).map (algebraMap ℚ K) := by
    rw [Polynomial.map_mul, map_C, hp]
    convert h1.trans h2 using 1
    rw [hT]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      Polynomial.map_one, map_mul, map_ofNat, Polynomial.map_ofNat]
    rfl
  have key' := Polynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective key
  apply mul_left_cancel₀ (show (C 27 : ℚ[X]) ≠ 0 by simp)
  rw [key', cubic_identity]

theorem «rem:kummerIsogeny» : CubicTargets.QuadraticCorrespondence.KummerIsogeny.Claim where
  cover_identification A _ _ h := coverUnitEquiv_val A h
  cyclic_identification A _ _ i := cyclicPoint_val A i
  composite A _ _ h := isogeny_coverUnitEquiv A h
  kernel A _ _ _ z := KummerIsogenyFibres.isogeny_eq_one_iff A z
  fibre_eq A _ _ α h := isogeny_eq_baseUnit_iff A α h
  fibre_torsor K _ _ _ α :=
    ⟨fibre_card K α, fun _ hz i => cyclicPoint_mul_mem hz i,
      fun _ _ hz hw => existsUnique_shift hz hw⟩
  fibre_formula _ _ _ _ _ _ h hh :=
    ⟨first_sq_mul_inv hh, second_sq_mul_inv hh, first_mul_second hh, first_cube hh,
      second_cube hh, cover_eq_idempotents h, coefficient_eq h, polynomial_eq_prod hh,
      (twentySeven_mul_eq hh).1, (twentySeven_mul_eq hh).2⟩
  coefficient_formula := coefficient_formula
  galois_trivial τ i := KummerIsogenyCohomology.galoisAction_cyclicPoint τ i
  rational_isogeny w := isogeny_baseUnit ℚ w
  kummer := ⟨KummerIsogenyCohomology.torsorClassEquiv,
    fun α _ hx τ => KummerIsogenyCohomology.torsorClass_spec α τ hx⟩

end Cubic.QuadraticCorrespondence.KummerIsogeny
