import Cubic.QuadraticCorrespondence.KummerIsogenyMap
import CubicTargets.QuadraticCorrespondence.CyclotomicParametrization
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.ZMod

/-!
# Target for `rem:kummerIsogeny`

Notation, all from `prop:cyclotomicParametrization` and its formalization:

* `𝒢₁(A) = traceOneUnits A`, the augmentation-one units of `A[C₃]`, with `C₃` embedded by
  `cyclicUnits`; `T(A) = quotientFixedRing →ₐ[ℚ] A`; `π = quotientPoint`.
* `R^E_ℚ 𝔾_m(A) = (E ⊗ A)ˣ`; `𝒢₁ ≅ R^E_ℚ 𝔾_m` is `coverUnitEquiv`, `h ↦ χ₁(h)`.
* The isomorphism `ι : T → 𝒢₁` of the proof, followed by `𝒢₁ ≅ R^E_ℚ 𝔾_m`, is
  `quotientRestrictionScalarsEquiv` (the specified isomorphism of the proposition); on
  rational points it is `parameterEquiv`.
* `φ = isogeny`, `z ↦ z² z̄⁻¹`; on `Eˣ` it is `rationalIsogeny`.

Clauses, in the order of the remark:

1. `cover_identification`, `cyclic_identification`: `𝒢₁ ≅ R^E_ℚ 𝔾_m` through
   `h ↦ χ₁(h) = h₀ + h₁ζ + h₂ζ²`, taking `C₃` to `{1, ζ, ζ²}`.
   `composite`: `ι ∘ π = φ`. `kernel`: `ker φ = ker π = C₃`, on points over every integral domain.
   `fibre_eq`: `φ⁻¹(α) = π⁻¹(ι⁻¹(α))`. `fibre_torsor`: over every algebraically closed field
   the fibre has three points, permuted simply transitively by `C₃`.
2. `fibre_formula`: for a point `h` of `φ⁻¹(α)` over a field `K ⊇ E`, with
   `(r₁, r₂) = (χ₁(h), χ₂(h))`: `r₁²r₂⁻¹ = α`, `r₂²r₁⁻¹ = ᾱ`, `r₁r₂ = N`, `r₁³ = Nα`,
   `r₂³ = Nᾱ`;
   `h = v₀' + r₁ v₁' + r₂ v₂'` with coefficient of `σ^j` equal to
   `(1 + ζ^{-j} r₁ + ζ^j r₂)/3`;
   these are the roots of the characteristic polynomial `f` of `ι⁻¹(α)`; and
   `27f = ∏ⱼ (3t - 1 - ζ^{-j} r₁ - ζ^j r₂) = (3t-1)³ - 3N(3t-1) - N(α+ᾱ)`.
   `coefficient_formula`: the formula of the proposition (proved from the fibres).
3. `galois_trivial`: `Gal(ℚ̄/ℚ)` acts trivially on `C₃ ⊂ R^E_ℚ 𝔾_m(ℚ̄)`, so
   `H¹(ℚ, C₃)` is the group of continuous homomorphisms `Gal(ℚ̄/ℚ) → C₃`, with the Krull
   topology and `C₃` discrete. `rational_isogeny`: `φ` on rational points is
   `rationalIsogeny`. `kummer`: an isomorphism `Eˣ/φ(Eˣ) ≅ H¹(ℚ, C₃)` taking `α` to the class
   of the torsor `φ⁻¹(α)`, i.e. to `τ ↦ c(τ)` with `τ x = c(τ) x` for each geometric point
   `x` of `φ⁻¹(α)`.

The closing sentence about `F^×/(F^×)³ ≅ H¹(F, μ₃)` is an analogy and is not formalized.
-/

noncomputable section

namespace CubicTargets.QuadraticCorrespondence.KummerIsogeny

open scoped TensorProduct
open Polynomial
open Cubic.QuadraticCorrespondence
open CyclotomicField CyclotomicRestrictionScalars RationalCoverFunctor RationalQuotientFunctor
open RationalCoefficientFormula KummerIsogenyMap
open Cubic.OrbitParametrization.CyclicGroupAlgebra Cubic.ToricHeights.TraceOneCharacters

/-- `ℚ̄`. -/
abbrev Qbar := AlgebraicClosure ℚ

/-- The absolute Galois group `Gal(ℚ̄/ℚ)` with its Krull topology. -/
abbrev GaloisGroup := Qbar ≃ₐ[ℚ] Qbar

/-- `GaloisGroup` is mathlib's absolute Galois group of `ℚ`, with the same topology. -/
example : Field.absoluteGaloisGroup ℚ = GaloisGroup := rfl

example : (inferInstance : TopologicalSpace (Field.absoluteGaloisGroup ℚ)) =
    (inferInstance : TopologicalSpace GaloisGroup) := rfl

/-- The Galois action on `R^E_ℚ 𝔾_m(ℚ̄) = (E ⊗ ℚ̄)ˣ`. -/
def galoisAction (τ : GaloisGroup) : (E ⊗[ℚ] Qbar)ˣ →* (E ⊗[ℚ] Qbar)ˣ :=
  baseChange Qbar τ.toAlgHom

/-- The fibre-derivation conclusions for one point `h` of `φ⁻¹(α)` over a field `K ⊇ E`. -/
def FibreFormula (K : Type) [Field K] [Algebra ℚ K] [Algebra E K] [IsScalarTower ℚ E K]
    (α : Eˣ) (h : traceOneUnits K) : Prop :=
  let ζ : K := algebraMap E K zeta
  let hζ := SplitCoverFunctor.root_relation (R := K) zeta zeta_relation
  let r₁ : K := firstCharacter ζ hζ h
  let r₂ : K := secondCharacter ζ hζ h
  let N : K := algebraMap ℚ K (Algebra.norm ℚ (α : E))
  let a : K := algebraMap E K α
  let ab : K := algebraMap E K (conjugation α)
  let f := DescendedCoefficients.characteristicPolynomial (parameterEquiv.symm α)
  r₁ ^ 2 * r₂⁻¹ = a ∧ r₂ ^ 2 * r₁⁻¹ = ab ∧
  r₁ * r₂ = N ∧ r₁ ^ 3 = N * a ∧ r₂ ^ 3 = N * ab ∧
  (h.val : GroupAlgebra K) =
    coordinates K (1 / 3) (1 / 3) (1 / 3) + r₁ • coordinates K (1 / 3) (ζ ^ 2 / 3) (ζ / 3) +
      r₂ • coordinates K (1 / 3) (ζ / 3) (ζ ^ 2 / 3) ∧
  (∀ j : ZMod 3, (h.val : GroupAlgebra K) j = (1 + ζ⁻¹ ^ j.val * r₁ + ζ ^ j.val * r₂) / 3) ∧
  f.map (algebraMap ℚ K) =
    ∏ j : Fin 3, (X - C ((1 + ζ⁻¹ ^ (j : ℕ) * r₁ + ζ ^ (j : ℕ) * r₂) / 3)) ∧
  C 27 * f.map (algebraMap ℚ K) = ∏ j : Fin 3, (C 3 * X - 1 - C (ζ⁻¹ ^ (j : ℕ) * r₁ + ζ ^ (j : ℕ) * r₂)) ∧
  ∏ j : Fin 3, (C 3 * X - 1 - C (ζ⁻¹ ^ (j : ℕ) * r₁ + ζ ^ (j : ℕ) * r₂)) =
    (C 3 * X - 1) ^ 3 - C (3 * N) * (C 3 * X - 1) - C (N * (a + ab))

structure Claim : Prop where
  cover_identification : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (h : traceOneUnits A),
    (coverUnitEquiv A h : E ⊗[ℚ] A) =
      (1 : E) ⊗ₜ[ℚ] (h.val : GroupAlgebra A) 0 + zeta ⊗ₜ[ℚ] (h.val : GroupAlgebra A) 1 +
        (zeta ^ 2) ⊗ₜ[ℚ] (h.val : GroupAlgebra A) 2
  cyclic_identification : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (i : Multiplicative (ZMod 3)),
    (coverUnitEquiv A (cyclicUnits A i) : E ⊗[ℚ] A) = algebraMap E (E ⊗[ℚ] A) (zeta ^ i.toAdd.val)
  composite : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (h : traceOneUnits A),
    quotientRestrictionScalarsEquiv A (quotientPoint A h) = isogeny A (coverUnitEquiv A h)
  kernel : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℚ A] (z : (E ⊗[ℚ] A)ˣ),
    isogeny A z = 1 ↔ ∃ i, z = coverUnitEquiv A (cyclicUnits A i)
  fibre_eq : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (α : Eˣ) (h : traceOneUnits A),
    isogeny A (coverUnitEquiv A h) = baseUnit A α ↔
      quotientPoint A h = (Algebra.ofId ℚ A).comp (parameterEquiv.symm α)
  fibre_torsor : ∀ (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K] (α : Eˣ),
    Nat.card {z : (E ⊗[ℚ] K)ˣ // isogeny K z = baseUnit K α} = 3 ∧
    (∀ z : (E ⊗[ℚ] K)ˣ, isogeny K z = baseUnit K α → ∀ i,
      isogeny K (coverUnitEquiv K (cyclicUnits K i) * z) = baseUnit K α) ∧
    (∀ z w : (E ⊗[ℚ] K)ˣ, isogeny K z = baseUnit K α → isogeny K w = baseUnit K α →
      ∃! i, w = coverUnitEquiv K (cyclicUnits K i) * z)
  fibre_formula : ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra E K] [IsScalarTower ℚ E K]
    (α : Eˣ) (h : traceOneUnits K), isogeny K (coverUnitEquiv K h) = baseUnit K α →
      FibreFormula K α h
  coefficient_formula : ∀ p : CyclotomicTorusGalois.quotientFixedRing →ₐ[ℚ] ℚ,
    DescendedCoefficients.characteristicPolynomial p =
      CorrespondencePolynomials.cubic ((1 - Algebra.norm ℚ (parameterEquiv p : E)) / 3)
        ((Algebra.norm ℚ (parameterEquiv p : E) *
          (3 - Algebra.trace ℚ E (parameterEquiv p : E)) - 1) / 27)
  galois_trivial : ∀ (τ : GaloisGroup) (i : Multiplicative (ZMod 3)),
    galoisAction τ (coverUnitEquiv Qbar (cyclicUnits Qbar i)) =
      coverUnitEquiv Qbar (cyclicUnits Qbar i)
  rational_isogeny : ∀ w : Eˣ, isogeny ℚ (baseUnit ℚ w) = baseUnit ℚ (rationalIsogeny w)
  kummer : ∃ Φ : (Eˣ ⧸ (rationalIsogeny).range) ≃*
      ContinuousMonoidHom GaloisGroup (Multiplicative (ZMod 3)),
    ∀ (α : Eˣ) (x : (E ⊗[ℚ] Qbar)ˣ), isogeny Qbar x = baseUnit Qbar α →
      ∀ τ : GaloisGroup, galoisAction τ x =
        coverUnitEquiv Qbar (cyclicUnits Qbar (Φ (QuotientGroup.mk α) τ)) * x

end CubicTargets.QuadraticCorrespondence.KummerIsogeny
