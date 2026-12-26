/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Ruy J. G. B. de Queiroz, Anjolina Grisi de Oliveira
-/
module

public import PathCategoryExtensionality.PiCandidates
public import PathCategoryExtensionality.PiComposites
public import PathCategoryExtensionality.PiFaithful

/-!
# Two corollaries for exponentials, without choices

`PiComposites.lean` and `PiFaithful.lean` prove Corollaries D and E for chosen pullbacks `Fp` and
with cells.  This file states them with the definitions of `Definitions.lean` only.

* `IsExponential.isStrongExponential_of_fibration`: the homotopy Pi-type that van den Berg and
  Moerdijk (arXiv:1603.02456, Proposition 5.5) form from a fibration `p : Z ⟶ Y` and an exponential
  of `X` and `Y` is a strong homotopy exponential of `X` and `Z`, for any pullback of `p`.
* `IsExponential.full_and_faithful`: evaluation is full and faithful on homotopies, for any path
  objects and any action of the evaluation on paths.
-/

@[expose] public section

namespace PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

/-- Isomorphic families over the same object have the same Pi-types. -/
theorem IsPi.ofIso {E J I X X' : C} {e : E ⟶ J} [IsFib e] {g : I ⟶ J} [IsFib g] {f : X ⟶ I}
    [IsFib f] {f' : X' ⟶ I} [IsFib f'] {ε : Fp e g ⟶ X} (hε : IsPi e g f ε) {φ : X ⟶ X'}
    {ψ : X' ⟶ X} (φψ : φ ≫ ψ = 𝟙 X) (ψφ : ψ ≫ φ = 𝟙 X') (hφ : φ ≫ f' = f) (hψ : ψ ≫ f = f') :
    IsPi e g f' (ε ≫ φ) where
  over := by rw [Category.assoc, hφ, hε.over]
  exists_lam d x hx := by
    obtain ⟨a, h, c⟩ := hε.exists_lam d (x ≫ ψ) (by rw [Category.assoc, hψ, hx])
    refine ⟨a, h, ?_⟩
    have := c.post (p' := f') φ (𝟙 _) (by rw [hφ, Category.comp_id])
    simpa only [valueAt, Category.assoc, ψφ, Category.comp_id] using this
  ext d a a' h h' c := by
    refine hε.ext d a a' h h' ?_
    have := c.post (p' := f) ψ (𝟙 _) (by rw [hψ, Category.comp_id])
    simpa only [valueAt, Category.assoc, φψ, Category.comp_id] using this

/-- **Corollary D, for any pullback.**  Let all ordinary homotopy Pi-types exist, let `ε` be an
ordinary homotopy exponential of `X` and `Y`, and let `a : P ⟶ E ⊗ X` be a pullback of a fibration
`p : Z ⟶ Y` along `ε`.  Then every ordinary homotopy Pi-type of `a` along the projection
`E ⊗ X ⟶ E` is a strong homotopy exponential of `X` and `Z`. -/
theorem IsExponential.isStrongExponential_of_fibration (hC : HasOrdinaryPi C) {E X Y Z P : C}
    {ε : E ⊗ X ⟶ Y} (hε : IsExponential ε) {p : Z ⟶ Y} (hp : PathCategory.Fib p) {a : P ⟶ E ⊗ X}
    {b : P ⟶ Z} (sq : IsPullback a b ε p) (A : PiCandidate a (fst E X)) (hA : A.IsOrdinary) :
    IsStrongExponential
      (A.isPullback.lift (fst A.E X) (A.e ▷ X) (whiskerRight_fst _ _).symm ≫ A.ε ≫ b) := by
  have : IsFib p := ⟨hp⟩
  have : IsFib a := ⟨PathCategory.fib_pullback sq hp⟩
  have h := hε.isStrongExponential_of_isPi hC.hasPi (hA.isPi.ofIso
    (φ := Fp.lift a b sq.w) (ψ := sq.lift (Fp.fst ε p) (Fp.snd ε p) (Fp.w _ _))
    (sq.hom_ext (by simp) (by simp)) (Fp.ext (by simp) (by simp)) (Fp.lift_fst _ _ _)
    (sq.lift_fst _ _ _))
  convert h using 1
  rw [Category.assoc, Fp.lift_snd, PiCandidate.eval, ← Category.assoc, ← Category.assoc,
    ← Category.assoc]
  congr 2
  exact A.isPullback.hom_ext (by simp) (by simp)

/-- **Corollary E, on homotopies.**  Let all ordinary homotopy Pi-types exist, and let `ε` be an
ordinary homotopy exponential.  For any action of `ε` on paths, evaluation is full, and two
homotopies with the same end points are homotopic over the end points exactly if their values
are. -/
theorem IsExponential.full_and_faithful (hC : HasOrdinaryPi C) {E X Y : C} {ε : E ⊗ X ⟶ Y}
    (hε : IsExponential ε) {P : PathObject E} {Q : PathObject X} {O : PathObject Y}
    (M : PathMap ε P Q O) : M.IsFull ∧ ∀ (T : C) (K K' : T ⟶ P.obj),
      K ≫ P.s = K' ≫ P.s → K ≫ P.t = K' ≫ P.t →
        (FibHomotopic (lift O.s O.t) ((K ⊗ₘ Q.r) ≫ M.map) ((K' ⊗ₘ Q.r) ≫ M.map) ↔
          FibHomotopic (lift P.s P.t) K K') := by
  refine ⟨((isStrongExponential_iff M).1 (hε.isStrongExponential hC.hasPi)).2, ?_⟩
  intro T K K' hs ht
  rw [O.fibHomotopic_iff (M.comp_s rfl) (M.comp_t rfl) (M.comp_s hs.symm) (M.comp_t ht.symm),
    P.fibHomotopic_iff rfl rfl hs.symm ht.symm, M.line_map, M.line_map]
  exact (hε.actCell_bijective hC.hasPi (K ≫ P.s) (K ≫ P.t) rfl rfl).injective.eq_iff

end PathCategories
