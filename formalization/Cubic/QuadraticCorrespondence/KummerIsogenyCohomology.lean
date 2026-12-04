import Cubic.QuadraticCorrespondence.KummerIsogenyFibres
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.ZMod

/-!
# `Eˣ/φ(Eˣ) ≅ H¹(ℚ, C₃)`

Let `Ω` be an algebraic closure of `ℚ` and `G = Gal(Ω/ℚ)` with its Krull topology. The group
`G` acts on `R^E_ℚ 𝔾_m(Ω) = (E ⊗ Ω)ˣ` through `Ω`, commuting with `φ`, and trivially on
`C₃ = {1, ζ, ζ²}` (`galoisAction_cyclicPoint`). With trivial action on the discrete group
`C₃`, a continuous `1`-cocycle is a continuous homomorphism and every coboundary is trivial,
so `H¹(ℚ, C₃)` is the group of continuous homomorphisms `G → C₃`.

For `α ∈ Eˣ` the fibre `φ⁻¹(α)(Ω)` is a `C₃`-torsor with a compatible `G`-action, and its
class is `τ ↦ c(τ)`, where `τ x = c(τ) x` for any `x ∈ φ⁻¹(α)(Ω)` (`torsorCocycle_spec`;
independent of `x`). `torsorClassHom : Eˣ →* (G →ₜ* C₃)` collects these classes.

* `ker_torsorClassHom`: the kernel is `φ(Eˣ)`. A trivial class gives a `G`-fixed point of
  `φ⁻¹(α)(Ω)`, which is rational because `Ω^G = ℚ`.
* `torsorClassHom_surjective`: Shapiro's lemma and Hilbert's Theorem 90, i.e.
  `H¹(ℚ, R^E_ℚ 𝔾_m) = H¹(E, 𝔾_m) = 0`, applied to the image of a class `c` in
  `H¹(ℚ, R^E_ℚ 𝔾_m)`. Concretely: `c` factors through a finite Galois extension `L ∋ ζ`;
  Hilbert 90 for `L/ℚ(ζ)` (mathlib's `isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`)
  gives `β` with `h β = ζ^{c(h)} β` for `h` fixing `ζ` (`exists_kummer`); Shapiro's
  induction from `Gal(Ω/ℚ(ζ))` to `G` turns `β` into a point `x ∈ (E ⊗ Ω)ˣ` with
  `τ x = c(τ) x` for all `τ` (`exists_trivializing_point`). Then `α = φ(x)` is `G`-fixed,
  hence in `Eˣ`, and has class `c`.
-/

noncomputable section

namespace Cubic.QuadraticCorrespondence.KummerIsogenyCohomology

open scoped TensorProduct
open CyclotomicField KummerIsogenyMap KummerIsogenyFibres RationalCoverFunctor
open Cubic.OrbitParametrization.CyclicGroupAlgebra Cubic.ToricHeights.TraceOneCharacters

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]

/-- The Galois action on `R^E_ℚ 𝔾_m(Ω) = (E ⊗ Ω)ˣ`. -/
def galoisAction (τ : Ω ≃ₐ[ℚ] Ω) : (E ⊗[ℚ] Ω)ˣ →* (E ⊗[ℚ] Ω)ˣ := baseChange Ω τ.toAlgHom

section Action

omit [IsAlgClosure ℚ Ω]

theorem galoisAction_val_decomposition (τ : Ω ≃ₐ[ℚ] Ω) (z : (E ⊗[ℚ] Ω)ˣ) (a b : Ω)
    (h : (z : E ⊗[ℚ] Ω) = (1 : E) ⊗ₜ[ℚ] a + sqrtNegThree ⊗ₜ[ℚ] b) :
    (galoisAction τ z : E ⊗[ℚ] Ω) = (1 : E) ⊗ₜ[ℚ] τ a + sqrtNegThree ⊗ₜ[ℚ] τ b := by
  change Algebra.TensorProduct.map (AlgHom.id E E) τ.toAlgHom (z : E ⊗[ℚ] Ω) = _
  rw [h]
  simp

theorem galoisAction_mul (τ₁ τ₂ : Ω ≃ₐ[ℚ] Ω) (z : (E ⊗[ℚ] Ω)ˣ) :
    galoisAction (τ₁ * τ₂) z = galoisAction τ₁ (galoisAction τ₂ z) := by
  apply Units.ext
  obtain ⟨a, b, h⟩ := exists_decomposition Ω (z : E ⊗[ℚ] Ω)
  rw [galoisAction_val_decomposition _ _ a b h,
    galoisAction_val_decomposition _ _ _ _ (galoisAction_val_decomposition _ _ a b h)]
  rfl

theorem galoisAction_one (z : (E ⊗[ℚ] Ω)ˣ) : galoisAction 1 z = z := by
  apply Units.ext
  obtain ⟨a, b, h⟩ := exists_decomposition Ω (z : E ⊗[ℚ] Ω)
  rw [galoisAction_val_decomposition _ _ a b h, h]
  rfl

/-- `G` acts trivially on `C₃ = {1, ζ, ζ²}`. -/
theorem galoisAction_cyclicPoint (τ : Ω ≃ₐ[ℚ] Ω) (i : Multiplicative (ZMod 3)) :
    galoisAction τ (cyclicPoint Ω i) = cyclicPoint Ω i :=
  baseChange_cyclicPoint τ.toAlgHom i

theorem galoisAction_baseUnit (τ : Ω ≃ₐ[ℚ] Ω) (c : Eˣ) :
    galoisAction τ (baseUnit Ω c) = baseUnit Ω c :=
  baseChange_baseUnit τ.toAlgHom c

/-- `φ` commutes with the Galois action. -/
theorem isogeny_galoisAction (τ : Ω ≃ₐ[ℚ] Ω) (z : (E ⊗[ℚ] Ω)ˣ) :
    isogeny Ω (galoisAction τ z) = galoisAction τ (isogeny Ω z) :=
  isogeny_baseChange τ.toAlgHom z

theorem galoisAction_mem_fibre (τ : Ω ≃ₐ[ℚ] Ω) {α : Eˣ} {z : (E ⊗[ℚ] Ω)ˣ}
    (hz : z ∈ fibre Ω α) : galoisAction τ z ∈ fibre Ω α := by
  rw [mem_fibre, isogeny_galoisAction, mem_fibre.mp hz, galoisAction_baseUnit]

end Action

/-- A point of `(E ⊗ Ω)ˣ` fixed by `G` is rational, since `Ω^G = ℚ`. -/
theorem exists_baseUnit_of_fixed (z : (E ⊗[ℚ] Ω)ˣ) (hz : ∀ τ, galoisAction τ z = z) :
    ∃ w : Eˣ, z = baseUnit Ω w := by
  haveI : Nontrivial (E ⊗[ℚ] Ω) :=
    (CyclotomicScalarDescent.includeRight_injective Ω).nontrivial
  obtain ⟨a, b, h⟩ := exists_decomposition Ω (z : E ⊗[ℚ] Ω)
  have hfix : ∀ τ : Ω ≃ₐ[ℚ] Ω, τ a = a ∧ τ b = b := by
    intro τ
    have := congrArg Units.val (hz τ)
    rw [galoisAction_val_decomposition τ z a b h, h] at this
    exact decomposition_unique Ω this
  obtain ⟨u, hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) a).mpr
    (fun τ => (hfix τ).1)
  obtain ⟨v, hv⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) b).mpr
    (fun τ => (hfix τ).2)
  set x : E := algebraMap ℚ E u + algebraMap ℚ E v * sqrtNegThree
  have hx : algebraMap E (E ⊗[ℚ] Ω) x = (z : E ⊗[ℚ] Ω) := by
    rw [h, ← hu, ← hv]
    exact algebraMap_linear Ω u v
  have hx0 : x ≠ 0 := by
    intro h0
    apply z.ne_zero
    rw [← hx, h0, map_zero]
  exact ⟨Units.mk0 x hx0, Units.ext hx.symm⟩

omit [IsAlgClosure ℚ Ω] in
/-- `Eˣ → R^E_ℚ 𝔾_m(Ω)` is injective. -/
theorem baseUnit_injective : Function.Injective (baseUnit Ω) := by
  intro c d h
  apply Units.ext
  exact Algebra.TensorProduct.includeLeft_injective (S := E) (algebraMap ℚ Ω).injective
    (congrArg Units.val h)

section Torsor

/-- A chosen geometric point of `φ⁻¹(α)`. -/
def basePoint (α : Eˣ) : (E ⊗[ℚ] Ω)ˣ :=
  haveI := IsAlgClosure.isAlgClosed ℚ (K := Ω)
  (fibre_nonempty Ω α).some

theorem basePoint_mem (α : Eˣ) : basePoint (Ω := Ω) α ∈ fibre Ω α :=
  haveI := IsAlgClosure.isAlgClosed ℚ (K := Ω)
  (fibre_nonempty Ω α).some_mem

theorem exists_torsorCocycle (α : Eˣ) (τ : Ω ≃ₐ[ℚ] Ω) :
    ∃ i, galoisAction τ (basePoint α) = cyclicPoint Ω i * basePoint α :=
  exists_shift (basePoint_mem α) (galoisAction_mem_fibre τ (basePoint_mem α))

/-- The cocycle of the torsor `φ⁻¹(α)`: `τ x = c(τ) x`. -/
def torsorCocycle (α : Eˣ) (τ : Ω ≃ₐ[ℚ] Ω) : Multiplicative (ZMod 3) :=
  (exists_torsorCocycle α τ).choose

/-- The cocycle does not depend on the point of the torsor. -/
theorem torsorCocycle_spec (α : Eˣ) (τ : Ω ≃ₐ[ℚ] Ω) {x : (E ⊗[ℚ] Ω)ˣ} (hx : x ∈ fibre Ω α) :
    galoisAction τ x = cyclicPoint Ω (torsorCocycle α τ) * x := by
  obtain ⟨j, rfl⟩ := exists_shift (basePoint_mem α) hx
  rw [map_mul, galoisAction_cyclicPoint, (exists_torsorCocycle α τ).choose_spec]
  exact mul_left_comm (cyclicPoint Ω j) (cyclicPoint Ω (torsorCocycle α τ)) (basePoint α)

theorem torsorCocycle_eq {α : Eˣ} {τ : Ω ≃ₐ[ℚ] Ω} {x : (E ⊗[ℚ] Ω)ˣ} (hx : x ∈ fibre Ω α)
    {i : Multiplicative (ZMod 3)} (h : galoisAction τ x = cyclicPoint Ω i * x) :
    torsorCocycle α τ = i :=
  shift_unique ((torsorCocycle_spec α τ hx).symm.trans h)

/-- With trivial action on `C₃` the cocycle is a homomorphism. -/
def torsorCocycleHom (α : Eˣ) : (Ω ≃ₐ[ℚ] Ω) →* Multiplicative (ZMod 3) where
  toFun := torsorCocycle α
  map_one' := torsorCocycle_eq (basePoint_mem α) (by rw [galoisAction_one, map_one, one_mul])
  map_mul' τ₁ τ₂ := by
    apply torsorCocycle_eq (basePoint_mem α)
    rw [galoisAction_mul, torsorCocycle_spec α τ₂ (basePoint_mem α), map_mul,
      galoisAction_cyclicPoint, torsorCocycle_spec α τ₁ (basePoint_mem α), map_mul]
    rw [← mul_assoc]
    exact congrArg (· * basePoint α) (mul_comm (cyclicPoint Ω (torsorCocycle α τ₂))
      (cyclicPoint Ω (torsorCocycle α τ₁)))

/-- The cocycle is continuous: it is trivial on the open subgroup fixing the coordinates of
a point of the torsor. -/
theorem torsorCocycleHom_continuous (α : Eˣ) : Continuous (torsorCocycleHom (Ω := Ω) α) := by
  haveI : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
  obtain ⟨a, b, h⟩ := exists_decomposition Ω (basePoint (Ω := Ω) α : E ⊗[ℚ] Ω)
  let F : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {a, b}
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsIntegral.isIntegral x))
  have hle : F.fixingSubgroup ≤ (torsorCocycleHom (Ω := Ω) α).ker := by
    intro τ hτ
    have ha : τ a = a := (IntermediateField.mem_fixingSubgroup_iff F τ).mp hτ a
      (IntermediateField.subset_adjoin ℚ _ (by simp))
    have hb : τ b = b := (IntermediateField.mem_fixingSubgroup_iff F τ).mp hτ b
      (IntermediateField.subset_adjoin ℚ _ (by simp))
    rw [MonoidHom.mem_ker]
    apply torsorCocycle_eq (basePoint_mem α)
    rw [map_one, one_mul]
    apply Units.ext
    rw [galoisAction_val_decomposition τ _ a b h, ha, hb, h]
  have hopen : IsOpen ((torsorCocycleHom (Ω := Ω) α).ker : Set (Ω ≃ₐ[ℚ] Ω)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen F)
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, nhds_discrete (Multiplicative (ZMod 3)), Filter.tendsto_pure]
  filter_upwards [hopen.mem_nhds (one_mem _)] with τ hτ
  rw [map_one]
  exact hτ

/-- The class of the torsor `φ⁻¹(α)` in `H¹(ℚ, C₃) = Hom_cont(G, C₃)`. -/
def torsorClass (α : Eˣ) : ContinuousMonoidHom (Ω ≃ₐ[ℚ] Ω) (Multiplicative (ZMod 3)) :=
  ⟨torsorCocycleHom α, torsorCocycleHom_continuous α⟩

theorem torsorClass_apply (α : Eˣ) (τ : Ω ≃ₐ[ℚ] Ω) :
    torsorClass α τ = torsorCocycle α τ := rfl

theorem torsorClass_spec (α : Eˣ) (τ : Ω ≃ₐ[ℚ] Ω) {x : (E ⊗[ℚ] Ω)ˣ} (hx : x ∈ fibre Ω α) :
    galoisAction τ x = cyclicPoint Ω (torsorClass α τ) * x :=
  torsorCocycle_spec α τ hx

/-- `α ↦` the class of `φ⁻¹(α)` is a homomorphism. -/
def torsorClassHom : Eˣ →* ContinuousMonoidHom (Ω ≃ₐ[ℚ] Ω) (Multiplicative (ZMod 3)) where
  toFun := torsorClass
  map_one' := by
    apply ContinuousMonoidHom.ext
    intro τ
    change torsorCocycle 1 τ = 1
    have h1 : (1 : (E ⊗[ℚ] Ω)ˣ) ∈ fibre Ω 1 := by rw [mem_fibre, map_one, map_one]
    exact torsorCocycle_eq h1 (by rw [map_one, map_one, one_mul])
  map_mul' α β := by
    apply ContinuousMonoidHom.ext
    intro τ
    have hx := basePoint_mem (Ω := Ω) α
    have hy := basePoint_mem (Ω := Ω) β
    have hxy : basePoint (Ω := Ω) α * basePoint β ∈ fibre Ω (α * β) := by
      rw [mem_fibre, map_mul, mem_fibre.mp hx, mem_fibre.mp hy, map_mul]
    change torsorCocycle (α * β) τ = torsorCocycle α τ * torsorCocycle β τ
    apply torsorCocycle_eq hxy
    rw [map_mul, torsorCocycle_spec α τ hx, torsorCocycle_spec β τ hy, map_mul]
    exact mul_mul_mul_comm (cyclicPoint Ω (torsorCocycle α τ)) (basePoint α)
      (cyclicPoint Ω (torsorCocycle β τ)) (basePoint β)

theorem torsorClass_eq_one_iff (α : Eˣ) :
    torsorClass (Ω := Ω) α = 1 ↔ α ∈ (rationalIsogeny).range := by
  constructor
  · intro h
    have hfix : ∀ τ, galoisAction τ (basePoint (Ω := Ω) α) = basePoint α := by
      intro τ
      rw [torsorClass_spec α τ (basePoint_mem α), h]
      simp
    obtain ⟨w, hw⟩ := exists_baseUnit_of_fixed _ hfix
    refine ⟨w, baseUnit_injective (Ω := Ω) ?_⟩
    rw [← isogeny_baseUnit, ← hw]
    exact basePoint_mem α
  · rintro ⟨w, rfl⟩
    have hx : baseUnit Ω w ∈ fibre Ω (rationalIsogeny w) := by
      rw [mem_fibre, isogeny_baseUnit]
    apply ContinuousMonoidHom.ext
    intro τ
    change torsorCocycle _ τ = 1
    exact torsorCocycle_eq hx (by rw [galoisAction_baseUnit, map_one, one_mul])

theorem ker_torsorClassHom :
    (torsorClassHom (Ω := Ω)).ker = (rationalIsogeny).range := by
  ext α
  exact torsorClass_eq_one_iff α

end Torsor

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- A Kummer element from Hilbert's Theorem 90. Let `K/k` be a Galois extension (possibly
infinite, with the Krull topology), `ω ∈ K` with `ω³ = 1`, and `c : Gal(K/k) → C₃` a
continuous homomorphism. Then there is `β ≠ 0` with `h β = ω^{c(h)} β` for every `h` fixing
`ω`. The homomorphism `c` factors through a finite Galois extension `L ⊆ K` containing `ω`,
and mathlib's Hilbert 90 is applied to `L/k(ω)`. -/
theorem exists_kummer {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]
    (ω : K) (hω3 : ω ^ 3 = 1)
    (c : ContinuousMonoidHom (K ≃ₐ[k] K) (Multiplicative (ZMod 3))) :
    ∃ β : K, β ≠ 0 ∧ ∀ h : K ≃ₐ[k] K, h ω = ω → h β = rootCharacter K ω hω3 (c h) * β := by
  classical
  let U : Subgroup (K ≃ₐ[k] K) := (c : (K ≃ₐ[k] K) →* Multiplicative (ZMod 3)).ker
  have hUopen : IsOpen (U : Set (K ≃ₐ[k] K)) := by
    have : (U : Set (K ≃ₐ[k] K)) = c ⁻¹' {1} := by
      ext τ; simp [U, MonoidHom.mem_ker]
    rw [this]
    exact (isOpen_discrete _).preimage c.continuous
  have hUclosed := Subgroup.isClosed_of_isOpen U hUopen
  let L₀ : IntermediateField k K := IntermediateField.fixedField U
  have hfix : L₀.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, hUclosed⟩
  haveI : FiniteDimensional k L₀ :=
    (InfiniteGalois.isOpen_iff_finite L₀).mp (by rw [hfix]; exact hUopen)
  haveI : IsGalois k L₀ :=
    (InfiniteGalois.normal_iff_isGalois L₀).mp (by rw [hfix]; exact MonoidHom.normal_ker _)
  let K₀ := FiniteGaloisIntermediateField.adjoin k ({ω} : Set K)
  let L : IntermediateField k K := L₀ ⊔ (K₀ : IntermediateField k K)
  have hωL : ω ∈ L :=
    (le_sup_right : (K₀ : IntermediateField k K) ≤ L)
      (FiniteGaloisIntermediateField.subset_adjoin k _ (Set.mem_singleton _))
  have hLU : L.fixingSubgroup ≤ U :=
    hfix ▸ IntermediateField.fixingSubgroup_antitone le_sup_left
  have hagree : ∀ h₁ h₂ : K ≃ₐ[k] K, (∀ x ∈ L, h₁ x = h₂ x) → c h₁ = c h₂ := by
    intro h₁ h₂ hx
    have hmem : h₂⁻¹ * h₁ ∈ L.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hxL
      rw [AlgEquiv.mul_apply, hx x hxL, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have h1 := hLU hmem
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  let ωL : L := ⟨ω, hωL⟩
  have hωL3 : ωL ^ 3 = 1 := Subtype.ext (by simpa using hω3)
  let ψL : Multiplicative (ZMod 3) →* Lˣ := (rootCharacter L ωL hωL3).toHomUnits
  have hψL : ∀ i, ((ψL i : L) : K) = rootCharacter K ω hω3 i := by
    intro i
    change ((ωL ^ i.toAdd.val : L) : K) = ω ^ i.toAdd.val
    simp [ωL]
  let F : IntermediateField k L := IntermediateField.adjoin k {ωL}
  haveI : FiniteDimensional F L := FiniteDimensional.right k F L
  have hFfix : ∀ e : L ≃ₐ[F] L, e ωL = ωL := fun e =>
    e.commutes ⟨ωL, IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩
  let lift : (L ≃ₐ[k] L) → (K ≃ₐ[k] K) := fun e => e.liftNormal K
  have hlift : ∀ (e : L ≃ₐ[k] L) (x : L), lift e x = e x := fun e x =>
    AlgEquiv.liftNormal_commutes e K x
  let f : (L ≃ₐ[F] L) → Lˣ := fun e => ψL (c (lift (e.restrictScalars k)))
  have hcocycle : groupCohomology.IsMulCocycle₁ f := by
    intro e₁ e₂
    have hc : c (lift ((e₁ * e₂).restrictScalars k)) =
        c (lift (e₁.restrictScalars k)) * c (lift (e₂.restrictScalars k)) := by
      rw [← map_mul]
      apply hagree
      intro x hx
      rw [AlgEquiv.mul_apply, show x = ((⟨x, hx⟩ : L) : K) from rfl, hlift, hlift, hlift]
      rfl
    have hsmul : ∀ i, e₁ • ψL i = ψL i := by
      intro i
      rw [AlgEquiv.smul_units_def]
      apply Units.ext
      change e₁ (ωL ^ i.toAdd.val) = ωL ^ i.toAdd.val
      rw [map_pow, hFfix]
    change ψL _ = e₁ • ψL _ * ψL _
    rw [hsmul, hc, map_mul, mul_comm]
  obtain ⟨β', hβ'⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hcocycle
  refine ⟨((β' : L) : K), by simp, ?_⟩
  intro h hh
  let e : L ≃ₐ[k] L := h.restrictNormal L
  have he : ∀ x : L, ((e x : L) : K) = h x := fun x => AlgEquiv.restrictNormal_commutes h L x
  have heω : e ωL = ωL := Subtype.ext (by rw [he]; exact hh)
  have heF : ∀ y : L, y ∈ F → e y = y := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact heω
    | algebraMap x => exact e.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let eF : L ≃ₐ[F] L :=
    { e with commutes' := fun y => heF _ y.property }
  have hres : eF.restrictScalars k = e := AlgEquiv.ext fun _ => rfl
  have hce : c (lift e) = c h := hagree _ _ (fun x hx => by
    rw [show x = ((⟨x, hx⟩ : L) : K) from rfl, hlift, he])
  have hb := hβ' eF
  rw [AlgEquiv.smul_units_def, div_eq_iff_eq_mul] at hb
  have hf : f eF = ψL (c h) := by
    change ψL (c (lift (eF.restrictScalars k))) = _
    rw [hres, hce]
  rw [hf] at hb
  have hb' := congrArg (fun u : Lˣ => ((u : L) : K)) hb
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_mul] at hb'
  rw [show ((eF (β' : L) : L) : K) = h (β' : L) from he _] at hb'
  rw [hb', MulMemClass.coe_mul, hψL]

section Kummer

variable [Algebra E Ω] [IsScalarTower ℚ E Ω]

/-- The image of `ζ` in `Ω` under the chosen embedding of `E`. -/
abbrev omega : Ω := algebraMap E Ω zeta

omit [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] in
theorem omega_relation : (omega : Ω) ^ 2 + omega + 1 = 0 :=
  SplitCoverFunctor.root_relation zeta zeta_relation

omit [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] in
theorem omega_cube : (omega : Ω) ^ 3 = 1 := root_cube _ omega_relation

/-- `k ↦ ζ^k` in `Ω`. -/
abbrev psi : Multiplicative (ZMod 3) →* Ω := rootCharacter Ω omega omega_cube

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] [Algebra ℚ Ω] in
theorem psi_cube (k : Multiplicative (ZMod 3)) : psi (Ω := Ω) k ^ 3 = 1 := by
  rw [← map_pow, show k ^ 3 = 1 by
    simpa only [show Fintype.card (Multiplicative (ZMod 3)) = 3 from rfl] using
      pow_card_eq_one (x := k), map_one]

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] [Algebra ℚ Ω] in
theorem psi_ne_zero (k : Multiplicative (ZMod 3)) : psi (Ω := Ω) k ≠ 0 := by
  intro h
  have := psi_cube (Ω := Ω) k
  rw [h] at this
  norm_num at this

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] in
theorem galois_omega (τ : Ω ≃ₐ[ℚ] Ω) : τ omega = omega ∨ τ omega = omega ^ 2 := by
  have h : (τ omega) ^ 2 + τ omega + 1 = 0 := by
    have := congrArg τ (omega_relation (Ω := Ω))
    simpa using this
  have h3 := omega_cube (Ω := Ω)
  have : (τ omega - omega) * (τ omega - omega ^ 2) = 0 := by
    linear_combination h - τ omega * omega_relation (Ω := Ω) + h3
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h1)

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] in
theorem galois_psi_of_fixed {τ : Ω ≃ₐ[ℚ] Ω} (hτ : τ omega = omega) (k : Multiplicative (ZMod 3)) :
    τ (psi k) = psi k := by
  change τ (omega ^ k.toAdd.val) = omega ^ k.toAdd.val
  rw [map_pow, hτ]

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] in
theorem galois_psi_of_conj {τ : Ω ≃ₐ[ℚ] Ω} (hτ : τ omega = omega ^ 2)
    (k : Multiplicative (ZMod 3)) : τ (psi k) = psi k ^ 2 := by
  change τ (omega ^ k.toAdd.val) = (omega ^ k.toAdd.val) ^ 2
  rw [map_pow, hτ, ← pow_mul, ← pow_mul, mul_comm]

omit [IsScalarTower ℚ E Ω] in
theorem exists_conj : ∃ τ₀ : Ω ≃ₐ[ℚ] Ω, τ₀ omega = omega ^ 2 := by
  have hnot : (omega : Ω) ∉ Set.range (algebraMap ℚ Ω) := by
    rintro ⟨q, hq⟩
    have h := omega_relation (Ω := Ω)
    rw [← hq, ← map_pow, ← map_add, ← map_one (algebraMap ℚ Ω), ← map_add,
      ← map_zero (algebraMap ℚ Ω)] at h
    have hq' := (algebraMap ℚ Ω).injective h
    nlinarith [sq_nonneg (q + 1 / 2)]
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at hnot
  push_neg at hnot
  obtain ⟨τ, hτ⟩ := hnot
  exact ⟨τ, (galois_omega τ).resolve_left hτ⟩

omit [IsScalarTower ℚ E Ω] in
/-- `exists_kummer` for `ℚ̄/ℚ` and `ω`, the image of `ζ`. -/
theorem exists_kummer_omega (c : ContinuousMonoidHom (Ω ≃ₐ[ℚ] Ω) (Multiplicative (ZMod 3))) :
    ∃ β : Ω, β ≠ 0 ∧ ∀ h : Ω ≃ₐ[ℚ] Ω, h omega = omega → h β = psi (c h) * β :=
  exists_kummer omega omega_cube c

omit [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] in
theorem omega_fourth : (omega : Ω) ^ 4 = omega := root_fourth _ omega_relation

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] [Algebra ℚ Ω] in
theorem psi_inv (i : Multiplicative (ZMod 3)) : psi (Ω := Ω) i⁻¹ = psi i ^ 2 := by
  rw [← map_pow]
  congr 1
  have h3 : i ^ 3 = 1 := by
    simpa only [show Fintype.card (Multiplicative (ZMod 3)) = 3 from rfl] using
      pow_card_eq_one (x := i)
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', h3]

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] in
theorem symm_omega {τ₀ : Ω ≃ₐ[ℚ] Ω} (h0 : τ₀ omega = omega ^ 2) : τ₀⁻¹ omega = omega ^ 2 := by
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, map_pow, h0, ← pow_mul, omega_fourth]

local notation "χ₁" => firstCharacter (omega : Ω) omega_relation
local notation "χ₂" => secondCharacter (omega : Ω) omega_relation

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] in
theorem first_mapUnits (τ : Ω ≃ₐ[ℚ] Ω) (g : traceOneUnits Ω) :
    (χ₁ (mapUnits τ.toAlgHom.toRingHom g) : Ω) =
      τ ((g.val : GroupAlgebra Ω) 0) + τ ((g.val : GroupAlgebra Ω) 1) * omega +
        τ ((g.val : GroupAlgebra Ω) 2) * omega ^ 2 := by
  simp only [firstCharacter, character_val, mapUnits_coefficient]
  rfl

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] in
theorem second_mapUnits (τ : Ω ≃ₐ[ℚ] Ω) (g : traceOneUnits Ω) :
    (χ₂ (mapUnits τ.toAlgHom.toRingHom g) : Ω) =
      τ ((g.val : GroupAlgebra Ω) 0) + τ ((g.val : GroupAlgebra Ω) 1) * omega ^ 2 +
        τ ((g.val : GroupAlgebra Ω) 2) * omega := by
  rw [secondCharacter_val]
  simp only [mapUnits_coefficient]
  rfl

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] in
/-- How `G` moves the characters: through `τ` if `τ` fixes `ζ`, swapping them otherwise. -/
theorem characters_mapUnits (τ : Ω ≃ₐ[ℚ] Ω) (g : traceOneUnits Ω) :
    (τ omega = omega → (χ₁ (mapUnits τ.toAlgHom.toRingHom g) : Ω) = τ (χ₁ g) ∧
      (χ₂ (mapUnits τ.toAlgHom.toRingHom g) : Ω) = τ (χ₂ g)) ∧
    (τ omega = omega ^ 2 → (χ₁ (mapUnits τ.toAlgHom.toRingHom g) : Ω) = τ (χ₂ g) ∧
      (χ₂ (mapUnits τ.toAlgHom.toRingHom g) : Ω) = τ (χ₁ g)) := by
  have h4 := omega_fourth (Ω := Ω)
  rw [first_mapUnits, second_mapUnits, secondCharacter_val, firstCharacter, character_val]
  refine ⟨fun hτ => ⟨?_, ?_⟩, fun hτ => ⟨?_, ?_⟩⟩ <;>
    simp only [map_add, map_mul, map_pow, hτ] <;> rw [← pow_mul] <;> norm_num [h4]

omit [IsAlgClosure ℚ Ω] [IsScalarTower ℚ E Ω] [Algebra ℚ Ω] in
theorem characters_cyclic_mul (i : Multiplicative (ZMod 3)) (g : traceOneUnits Ω) :
    (χ₁ (cyclicUnits Ω i * g) : Ω) = psi i * χ₁ g ∧
      (χ₂ (cyclicUnits Ω i * g) : Ω) = psi i ^ 2 * χ₂ g := by
  constructor
  · rw [map_mul, Units.val_mul, firstCharacter, character_cyclicUnits]
    rfl
  · rw [map_mul, Units.val_mul, secondCharacter, character_cyclicUnits, ← pow_mul, mul_comm 2,
      pow_mul]
    rfl

omit [IsScalarTower ℚ E Ω] in
/-- Shapiro's lemma: from the Hilbert 90 element `β` for `ℚ(ζ)`, a point `g` of the cover with
`τ g = c(τ) g` for all `τ ∈ G`, i.e. `c` becomes trivial in `H¹(ℚ, R^E_ℚ 𝔾_m)`. -/
theorem exists_trivializing_cover
    (c : ContinuousMonoidHom (Ω ≃ₐ[ℚ] Ω) (Multiplicative (ZMod 3))) :
    ∃ g : traceOneUnits Ω, ∀ τ : Ω ≃ₐ[ℚ] Ω,
      mapUnits τ.toAlgHom.toRingHom g = cyclicUnits Ω (c τ) * g := by
  obtain ⟨β, hβ0, hβ⟩ := exists_kummer_omega c
  obtain ⟨τ₀, h0⟩ := exists_conj (Ω := Ω)
  have h0' := symm_omega h0
  set k₀ := c τ₀
  set s : Ω := psi k₀ ^ 2 * τ₀⁻¹ β
  have hs : s ≠ 0 := mul_ne_zero (pow_ne_zero 2 (psi_ne_zero k₀)) (by simpa using hβ0)
  have h3 := psi_cube (Ω := Ω) k₀
  -- conjugating by `τ₀` preserves the subgroup fixing `ζ` and the value of `c`
  have hconj : ∀ h : Ω ≃ₐ[ℚ] Ω, h omega = omega →
      h (τ₀⁻¹ β) = psi (c h) ^ 2 * τ₀⁻¹ β := by
    intro h hh
    have hh' : (τ₀ * h * τ₀⁻¹) omega = omega := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h0', map_pow, hh, map_pow, h0, ← pow_mul,
        omega_fourth]
    have hc : c (τ₀ * h * τ₀⁻¹) = c h := by
      rw [map_mul, map_mul, map_inv, mul_comm (c τ₀), mul_assoc, mul_inv_cancel, mul_one]
    have := hβ _ hh'
    rw [hc] at this
    have key : h (τ₀⁻¹ β) = τ₀⁻¹ ((τ₀ * h * τ₀⁻¹) β) := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    rw [key, this, map_mul, galois_psi_of_conj h0']
  let g := (GroupAlgebraSplitting.charactersEquiv (omega : Ω) omega_relation).symm
    (Units.mk0 β hβ0, Units.mk0 s hs)
  have hg : (χ₁ g : Ω) = β ∧ (χ₂ g : Ω) = s := by
    have h := (GroupAlgebraSplitting.charactersEquiv (omega : Ω) omega_relation).apply_symm_apply
      (Units.mk0 β hβ0, Units.mk0 s hs)
    exact ⟨congrArg (fun q : Ωˣ × Ωˣ => (q.1 : Ω)) h, congrArg (fun q : Ωˣ × Ωˣ => (q.2 : Ω)) h⟩
  refine ⟨g, fun τ => ?_⟩
  apply GroupAlgebraSplitting.characters_injective (omega : Ω) omega_relation
  have hcyc := characters_cyclic_mul (c τ) g
  have hmap := characters_mapUnits τ g
  rw [hg.1, hg.2] at hcyc hmap
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · change (χ₁ _ : Ω) = (χ₁ _ : Ω)
    rw [hcyc.1]
    rcases galois_omega τ with hτ | hτ
    · rw [(hmap.1 hτ).1, hβ τ hτ]
    · rw [(hmap.2 hτ).1]
      have hh : (τ * τ₀⁻¹) omega = omega := by
        rw [AlgEquiv.mul_apply, h0', map_pow, hτ, ← pow_mul, omega_fourth]
      have hc : c (τ * τ₀⁻¹) = c τ * k₀⁻¹ := by rw [map_mul, map_inv]
      have e1 : τ (τ₀⁻¹ β) = psi (c τ * k₀⁻¹) * β := by
        rw [← hc, ← hβ _ hh, AlgEquiv.mul_apply]
      rw [map_mul, e1, map_pow, galois_psi_of_conj hτ, map_mul, psi_inv]
      linear_combination ((psi k₀ ^ 3 + 1) * psi (c τ) * β) * h3
  · change (χ₂ _ : Ω) = (χ₂ _ : Ω)
    rw [hcyc.2]
    rcases galois_omega τ with hτ | hτ
    · rw [(hmap.1 hτ).2, map_mul, map_pow, galois_psi_of_fixed hτ, hconj τ hτ]
      ring
    · rw [(hmap.2 hτ).2]
      set h := τ * τ₀⁻¹
      have hh : h omega = omega := by
        rw [AlgEquiv.mul_apply, h0', map_pow, hτ, ← pow_mul, omega_fourth]
      have hc : c h = c τ * k₀⁻¹ := by rw [map_mul, map_inv]
      have hh0 : (τ₀ * τ₀) omega = omega := by
        rw [AlgEquiv.mul_apply, h0, map_pow, h0, ← pow_mul, omega_fourth]
      have e0 : τ₀ β = psi (k₀ * k₀) ^ 2 * τ₀⁻¹ β := by
        have := hβ _ hh0
        rw [map_mul] at this
        have key : τ₀ β = τ₀⁻¹ ((τ₀ * τ₀) β) := by
          rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
        rw [key, this, map_mul, galois_psi_of_conj h0', map_mul]
      have hτeq : τ β = h (τ₀ β) := by
        rw [show h = τ * τ₀⁻¹ from rfl, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
          AlgEquiv.symm_apply_apply]
      rw [hτeq, e0, map_mul, map_pow, galois_psi_of_fixed hh, hconj h hh, hc, map_mul, map_mul,
        psi_inv]
      linear_combination (psi k₀ ^ 2 * (psi k₀ ^ 3 + 1) * psi (c τ) ^ 2 * τ₀⁻¹ β) * h3

end Kummer

/-- Every class in `H¹(ℚ, C₃)` is the class of a torsor `φ⁻¹(α)`: its image in
`H¹(ℚ, R^E_ℚ 𝔾_m)` vanishes (`exists_trivializing_cover`), and the coboundary exact
sequence then produces `α`. -/
theorem torsorClassHom_surjective : Function.Surjective (torsorClassHom (Ω := Ω)) := by
  intro c
  haveI := IsAlgClosure.isAlgClosed ℚ (K := Ω)
  letI : Algebra E Ω := (embedding Ω).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ E Ω :=
    IsScalarTower.of_algebraMap_eq (fun q => ((embedding Ω).commutes q).symm)
  obtain ⟨g, hg⟩ := exists_trivializing_cover c
  set x := coverUnitEquiv Ω g
  have hx : ∀ τ, galoisAction τ x = cyclicPoint Ω (c τ) * x := by
    intro τ
    have h1 := KummerIsogenyMap.coverUnitEquiv_mapUnits (A := Ω) τ.toAlgHom g
    rw [hg τ, map_mul] at h1
    exact h1.symm
  have hfixed : ∀ τ, galoisAction τ (isogeny Ω x) = isogeny Ω x := by
    intro τ
    rw [← isogeny_galoisAction, hx, map_mul, isogeny_cyclicPoint, one_mul]
  obtain ⟨α, hα⟩ := exists_baseUnit_of_fixed _ hfixed
  refine ⟨α, ContinuousMonoidHom.ext fun τ => ?_⟩
  exact torsorCocycle_eq (α := α) hα (hx τ)

/-- `Eˣ/φ(Eˣ) ≅ H¹(ℚ, C₃)`, `α ↦` the class of the torsor `φ⁻¹(α)`. -/
def torsorClassEquiv :
    (Eˣ ⧸ (rationalIsogeny).range) ≃* ContinuousMonoidHom (Ω ≃ₐ[ℚ] Ω) (Multiplicative (ZMod 3)) :=
  (QuotientGroup.quotientMulEquivOfEq ker_torsorClassHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ torsorClassHom_surjective)

theorem torsorClassEquiv_mk (α : Eˣ) :
    torsorClassEquiv (Ω := Ω) (QuotientGroup.mk α) = torsorClass α := rfl

end Cubic.QuadraticCorrespondence.KummerIsogenyCohomology
