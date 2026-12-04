import Cubic.QuadraticCorrespondence.RationalQuotientFunctor
import Cubic.QuadraticCorrespondence.RationalCoefficientFormula

/-!
# The isogeny `z ↦ z² z̄⁻¹` of `R^E_ℚ 𝔾_m`

Definitions and first properties for `rem:kummerIsogeny`.

* `isogeny A` is the map `φ(z) = z² z̄⁻¹` on `(E ⊗ A)ˣ`, the points of `R^E_ℚ 𝔾_m` with
  coefficients in a commutative rational algebra `A`.
* The cover `𝒢₁` is identified with `R^E_ℚ 𝔾_m` by `RationalCoverFunctor.coverUnitEquiv`,
  which is `h ↦ χ₁(h) = h₀ + h₁ζ + h₂ζ²` (`coverUnitEquiv_val`). It takes `C₃` to
  `{1, ζ, ζ²}` (`cyclicPoint_val`).
* `isogeny_coverUnitEquiv`: the quotient map `π` followed by the isomorphism `ι` of
  `prop:cyclotomicParametrization` is `φ`.
* `isogeny_eq_baseUnit_iff`: the fibre `φ⁻¹(α)` is `π⁻¹(ι⁻¹(α))`.
-/

noncomputable section

namespace Cubic.QuadraticCorrespondence.KummerIsogenyMap

open scoped TensorProduct
open CyclotomicField CyclotomicTorusGalois CyclotomicRestrictionScalars
open RationalCoverFunctor RationalQuotientFunctor
open Cubic.OrbitParametrization.CyclicGroupAlgebra

/-- An identity in commutative groups, applied below to unit groups whose instances
`rw` does not match syntactically. -/
theorem pow_two_mul_inv {G : Type*} [CommGroup G] (z w a b : G) :
    (z * w) ^ 2 * (a * b)⁻¹ = z ^ 2 * a⁻¹ * (w ^ 2 * b⁻¹) := by
  rw [mul_pow, mul_inv]; ac_rfl

section Defs

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The isogeny `φ(z) = z² z̄⁻¹` of `R^E_ℚ 𝔾_m` on `A`-points. -/
def isogeny : (E ⊗[ℚ] A)ˣ →* (E ⊗[ℚ] A)ˣ where
  toFun z := z ^ 2 * (conjugateUnit A z)⁻¹
  map_one' := by simp [conjugateUnit]
  map_mul' z w := by
    have hc : conjugateUnit A (z * w) = conjugateUnit A z * conjugateUnit A w :=
      map_mul (Units.map (baseChangeConjugation A).toMonoidHom) z w
    rw [hc]
    exact pow_two_mul_inv z w _ _

/-- The isogeny on rational points, `Eˣ → Eˣ`. -/
def rationalIsogeny : Eˣ →* Eˣ where
  toFun z := z ^ 2 * (Units.map conjugation.toMonoidHom z)⁻¹
  map_one' := by simp
  map_mul' z w := by
    rw [map_mul]
    exact pow_two_mul_inv z w _ _

/-- `E ⊂ E ⊗ A`, `c ↦ c ⊗ 1`, on units. -/
def baseUnit : Eˣ →* (E ⊗[ℚ] A)ˣ := Units.map (algebraMap E (E ⊗[ℚ] A)).toMonoidHom

/-- The map of `A`-points induced by a homomorphism of coefficient algebras. -/
def baseChange {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) :
    (E ⊗[ℚ] A)ˣ →* (E ⊗[ℚ] B)ˣ :=
  Units.map (Algebra.TensorProduct.map (AlgHom.id E E) φ).toMonoidHom

/-- `ζ` as a unit of `E`. -/
def zetaUnit : Eˣ := SplitCoverFunctor.rootUnit zeta zeta_relation

/-- The image of `C₃` in `R^E_ℚ 𝔾_m(A)` under `h ↦ χ₁(h)`. -/
def cyclicPoint : Multiplicative (ZMod 3) →* (E ⊗[ℚ] A)ˣ :=
  (coverUnitEquiv A).toMonoidHom.comp (cyclicUnits A)

end Defs

section Basic

variable (A : Type*) [CommRing A] [Algebra ℚ A]

theorem isogeny_apply (z : (E ⊗[ℚ] A)ˣ) :
    isogeny A z = z ^ 2 * (conjugateUnit A z)⁻¹ := rfl

theorem conjugate_algebraMap (c : E) :
    baseChangeConjugation A (algebraMap E (E ⊗[ℚ] A) c) = algebraMap E (E ⊗[ℚ] A) (conjugation c) :=
  baseChangeConjugation_algebraMap A c

/-- The identification of `𝒢₁` with `R^E_ℚ 𝔾_m` is `h ↦ χ₁(h) = h₀ + h₁ζ + h₂ζ²`. -/
theorem coverUnitEquiv_val (h : traceOneUnits A) :
    (coverUnitEquiv A h : E ⊗[ℚ] A) =
      (1 : E) ⊗ₜ[ℚ] (h.val : GroupAlgebra A) 0 + zeta ⊗ₜ[ℚ] (h.val : GroupAlgebra A) 1 +
        (zeta ^ 2) ⊗ₜ[ℚ] (h.val : GroupAlgebra A) 2 := by
  have hc := congrArg (fun u : (E ⊗[ℚ] A)ˣ => (u : E ⊗[ℚ] A)) (restrictionScalars_rationalCover A h)
  change (coverUnitEquiv A h : E ⊗[ℚ] A) = _ at hc
  rw [hc, SplitCoverFunctor.charactersOverAlgebra_apply]
  simp only [Cubic.ToricHeights.TraceOneCharacters.firstCharacter, character_val,
    CyclotomicCoverDescent.extendCover, mapUnits_coefficient]
  simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_pow]

/-- `C₃` is identified with `{1, ζ, ζ²}`. -/
theorem cyclicPoint_val (i : Multiplicative (ZMod 3)) :
    (cyclicPoint A i : E ⊗[ℚ] A) = algebraMap E (E ⊗[ℚ] A) (zeta ^ i.toAdd.val) := by
  have hc := congrArg (fun u : (E ⊗[ℚ] A)ˣ => (u : E ⊗[ℚ] A))
    (restrictionScalars_rationalCover A (cyclicUnits A i))
  change (cyclicPoint A i : E ⊗[ℚ] A) = _ at hc
  rw [hc, SplitCoverFunctor.charactersOverAlgebra_apply]
  simp only [Cubic.ToricHeights.TraceOneCharacters.firstCharacter,
    CyclotomicCoverDescent.extendCover, mapUnits_cyclicUnits, character_cyclicUnits, map_pow]

theorem baseUnit_val (c : Eˣ) : (baseUnit A c : E ⊗[ℚ] A) = algebraMap E (E ⊗[ℚ] A) c := rfl

theorem cyclicPoint_eq_baseUnit (i : Multiplicative (ZMod 3)) :
    cyclicPoint A i = baseUnit A (zetaUnit ^ i.toAdd.val) := by
  apply Units.ext
  rw [cyclicPoint_val, baseUnit_val]
  simp [zetaUnit, SplitCoverFunctor.rootUnit]

/-- `ι ∘ π = φ`: the quotient map followed by the isomorphism of the proposition is the isogeny. -/
theorem isogeny_coverUnitEquiv (h : traceOneUnits A) :
    quotientRestrictionScalarsEquiv A (quotientPoint A h) = isogeny A (coverUnitEquiv A h) := by
  rw [quotientPoint_unit_formula, div_eq_mul_inv]
  rfl

theorem conjugateUnit_baseUnit (c : Eˣ) :
    conjugateUnit A (baseUnit A c) = baseUnit A (Units.map conjugation.toMonoidHom c) := by
  apply Units.ext
  exact conjugate_algebraMap A c

theorem conjugateUnit_isogeny (z : (E ⊗[ℚ] A)ˣ) :
    conjugateUnit A (isogeny A z) = conjugateUnit A z ^ 2 * z⁻¹ := by
  have hc : conjugateUnit A (conjugateUnit A z) = z := conjugateUnit_involutive A z
  rw [isogeny_apply]
  change Units.map (baseChangeConjugation A).toMonoidHom _ = _
  rw [map_mul, map_pow, map_inv]
  change conjugateUnit A z ^ 2 * (conjugateUnit A (conjugateUnit A z))⁻¹ = _
  rw [hc]

theorem isogeny_baseUnit (c : Eˣ) :
    isogeny A (baseUnit A c) = baseUnit A (rationalIsogeny c) := by
  rw [isogeny_apply, conjugateUnit_baseUnit]
  simp [rationalIsogeny, map_mul, map_pow, map_inv]

theorem rationalIsogeny_zetaUnit : rationalIsogeny zetaUnit = 1 := by
  apply Units.ext
  have hz : (zetaUnit : E) = zeta := rfl
  simp only [rationalIsogeny, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_one, hz]
  change zeta ^ 2 * (conjugation zeta)⁻¹ = 1
  rw [conjugation_zeta_sq]
  exact mul_inv_cancel₀ (pow_ne_zero 2 (zeta_primitive.ne_zero (by norm_num)))

/-- `C₃ ⊂ ker φ`. -/
theorem isogeny_cyclicPoint (i : Multiplicative (ZMod 3)) : isogeny A (cyclicPoint A i) = 1 := by
  rw [cyclicPoint_eq_baseUnit, isogeny_baseUnit, map_pow, rationalIsogeny_zetaUnit, one_pow,
    map_one]

end Basic

section Naturality

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

theorem conjugation_map (φ : A →ₐ[ℚ] B) (x : E ⊗[ℚ] A) :
    baseChangeConjugation B (Algebra.TensorProduct.map (AlgHom.id E E) φ x) =
      Algebra.TensorProduct.map (AlgHom.id E E) φ (baseChangeConjugation A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem conjugateUnit_baseChange (φ : A →ₐ[ℚ] B) (z : (E ⊗[ℚ] A)ˣ) :
    conjugateUnit B (baseChange A φ z) = baseChange A φ (conjugateUnit A z) :=
  Units.ext (conjugation_map φ z)

/-- `φ` is a morphism of group functors. -/
theorem isogeny_baseChange (φ : A →ₐ[ℚ] B) (z : (E ⊗[ℚ] A)ˣ) :
    isogeny B (baseChange A φ z) = baseChange A φ (isogeny A z) := by
  rw [isogeny_apply, isogeny_apply, conjugateUnit_baseChange, map_mul, map_pow, map_inv]

theorem baseChange_baseUnit (φ : A →ₐ[ℚ] B) (c : Eˣ) :
    baseChange A φ (baseUnit A c) = baseUnit B c := by
  apply Units.ext
  change Algebra.TensorProduct.map (AlgHom.id E E) φ ((c : E) ⊗ₜ[ℚ] (1 : A)) = (c : E) ⊗ₜ[ℚ] (1 : B)
  simp

theorem baseChange_cyclicPoint (φ : A →ₐ[ℚ] B) (i : Multiplicative (ZMod 3)) :
    baseChange A φ (cyclicPoint A i) = cyclicPoint B i := by
  rw [cyclicPoint_eq_baseUnit, cyclicPoint_eq_baseUnit, baseChange_baseUnit]

theorem coverUnitEquiv_mapUnits (φ : A →ₐ[ℚ] B) (h : traceOneUnits A) :
    coverUnitEquiv B (mapUnits φ.toRingHom h) = baseChange A φ (coverUnitEquiv A h) :=
  RationalCoverFunctor.coverUnitEquiv_mapUnits A φ h

end Naturality

section Fibre

variable (A : Type*) [CommRing A] [Algebra ℚ A]

open RationalCoefficientFormula in
/-- The point `ι⁻¹(α) ∈ T(ℚ)` corresponds to `α ⊗ 1` under `ι`. -/
theorem quotientRestrictionScalarsEquiv_symm (α : Eˣ) :
    quotientRestrictionScalarsEquiv ℚ (parameterEquiv.symm α) =
      Units.map (Algebra.TensorProduct.rid ℚ E E).symm.toMonoidHom α := by
  apply Units.ext
  have hc := congrArg (fun u : Eˣ => (u : E)) (parameterEquiv.apply_symm_apply α)
  change Algebra.TensorProduct.rid ℚ E E
    (quotientRestrictionScalarsEquiv ℚ (parameterEquiv.symm α) : E ⊗[ℚ] ℚ) = α at hc
  apply (Algebra.TensorProduct.rid ℚ E E).injective
  rw [hc]
  simp

open RationalCoefficientFormula in
/-- `φ⁻¹(α) = π⁻¹(ι⁻¹(α))`, with `𝒢₁` identified with `R^E_ℚ 𝔾_m` by `h ↦ χ₁(h)`. -/
theorem isogeny_eq_baseUnit_iff (α : Eˣ) (h : traceOneUnits A) :
    isogeny A (coverUnitEquiv A h) = baseUnit A α ↔
      quotientPoint A h = (Algebra.ofId ℚ A).comp (parameterEquiv.symm α) := by
  rw [← isogeny_coverUnitEquiv, ← (quotientRestrictionScalarsEquiv A).injective.eq_iff,
    quotientRestrictionScalarsEquiv_comp, quotientRestrictionScalarsEquiv_symm]
  have hc : Units.map (Algebra.TensorProduct.map (AlgHom.id E E) (Algebra.ofId ℚ A)).toMonoidHom
      (Units.map (Algebra.TensorProduct.rid ℚ E E).symm.toMonoidHom α) = baseUnit A α := by
    apply Units.ext
    change Algebra.TensorProduct.map (AlgHom.id E E) (Algebra.ofId ℚ A)
      ((Algebra.TensorProduct.rid ℚ E E).symm (α : E)) = (α : E) ⊗ₜ[ℚ] (1 : A)
    simp
  rw [hc]

end Fibre

section Kernel

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- Every element of `E ⊗ A` is `1 ⊗ a + √-3 ⊗ b`. -/
theorem exists_decomposition (x : E ⊗[ℚ] A) :
    ∃ a b : A, x = (1 : E) ⊗ₜ[ℚ] a + sqrtNegThree ⊗ₜ[ℚ] b :=
  QuadraticDescent.exists_tensor_decomposition sqrtNegThree exists_sqrtNegThree_linear x

private theorem half_two (d : A) (hc : 2 * d = 0) : d = 0 := by
  have h2 : algebraMap ℚ A (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num
  calc d = algebraMap ℚ A (1 / 2) * 2 * d := by rw [h2, one_mul]
    _ = 0 := by rw [mul_assoc, hc, mul_zero]

theorem decomposition_eq_zero {d e : A}
    (h : (1 : E) ⊗ₜ[ℚ] d + sqrtNegThree ⊗ₜ[ℚ] e = 0) : d = 0 ∧ e = 0 := by
  have hc := congrArg (baseChangeConjugation A) h
  simp only [map_add, CyclotomicScalarDescent.conjugation_tmul, map_one,
    conjugation_sqrtNegThree, map_zero, TensorProduct.neg_tmul] at hc
  have hd : (1 : E) ⊗ₜ[ℚ] (2 * d) = 0 := by
    rw [two_mul, TensorProduct.tmul_add]
    linear_combination (exp := 1) h + hc
  have hd0 : d = 0 := half_two A d
    (CyclotomicScalarDescent.includeRight_injective A (by simpa using hd))
  subst hd0
  have he : sqrtNegThree ⊗ₜ[ℚ] e = 0 := by simpa using h
  have he3 : (1 : E) ⊗ₜ[ℚ] (-3 * e) = 0 := by
    have := congrArg (fun x => (sqrtNegThree ⊗ₜ[ℚ] (1 : A)) * x) he
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_zero] at this
    rw [← pow_two, sqrtNegThree_sq] at this
    rw [show (-3 : A) * e = (-3 : ℚ) • e by rw [Algebra.smul_def]; simp [map_ofNat],
      ← TensorProduct.smul_tmul, show ((-3 : ℚ) • (1 : E)) = -3 by simp]
    exact this
  refine ⟨rfl, ?_⟩
  have h3 : -3 * e = 0 := CyclotomicScalarDescent.includeRight_injective A (by simpa using he3)
  have h2 : 2 * e = 0 := by
    have : 2 * e = algebraMap ℚ A (-2 / 3) * (-3 * e) := by
      rw [← mul_assoc, ← map_ofNat (algebraMap ℚ A) 3, ← map_neg, ← map_mul]; norm_num [map_ofNat]
    rw [this, h3, mul_zero]
  exact half_two A e h2

theorem decomposition_unique {a b a' b' : A}
    (hc : (1 : E) ⊗ₜ[ℚ] a + sqrtNegThree ⊗ₜ[ℚ] b = (1 : E) ⊗ₜ[ℚ] a' + sqrtNegThree ⊗ₜ[ℚ] b') :
    a = a' ∧ b = b' := by
  have h0 : (1 : E) ⊗ₜ[ℚ] (a - a') + sqrtNegThree ⊗ₜ[ℚ] (b - b') = 0 := by
    rw [TensorProduct.tmul_sub, TensorProduct.tmul_sub]
    linear_combination (exp := 1) hc
  obtain ⟨h1, h2⟩ := decomposition_eq_zero A h0
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-- `u + v√-3 ∈ E` in the decomposition of `E ⊗ A`. -/
theorem algebraMap_linear (u v : ℚ) :
    algebraMap E (E ⊗[ℚ] A) (algebraMap ℚ E u + algebraMap ℚ E v * sqrtNegThree) =
      (1 : E) ⊗ₜ[ℚ] algebraMap ℚ A u + sqrtNegThree ⊗ₜ[ℚ] algebraMap ℚ A v := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one u,
    Algebra.algebraMap_eq_smul_one v, Algebra.algebraMap_eq_smul_one u,
    Algebra.algebraMap_eq_smul_one v, smul_mul_assoc, one_mul]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, TensorProduct.add_tmul,
    TensorProduct.smul_tmul]

/-- Base change along an injective homomorphism is injective on `E ⊗ A`. -/
theorem tensorMap_injective {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
    (hφ : Function.Injective φ) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id E E) φ) := by
  intro x y hxy
  obtain ⟨a, b, rfl⟩ := exists_decomposition A x
  obtain ⟨a', b', rfl⟩ := exists_decomposition A y
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at hxy
  obtain ⟨h1, h2⟩ := decomposition_unique B hxy
  rw [hφ h1, hφ h2]

theorem baseChange_injective {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
    (hφ : Function.Injective φ) : Function.Injective (baseChange A φ) := fun _ _ hc =>
  Units.ext (tensorMap_injective A φ hφ (congrArg Units.val hc))

theorem cyclicPoint_injective [Nontrivial A] : Function.Injective (cyclicPoint A) :=
  (coverUnitEquiv A).injective.comp (cyclicUnits_injective A)

end Kernel

end Cubic.QuadraticCorrespondence.KummerIsogenyMap
