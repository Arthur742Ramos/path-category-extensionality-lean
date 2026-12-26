/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Ruy J. G. B. de Queiroz, Anjolina Grisi de Oliveira
-/
module

public import PathCategoryExtensionality

/-!
# Extensionality for homotopy function spaces in path categories: the proofs

The theorems of `Challenge.lean`, proved from the library.  The definitions are those of
`PathCategoryExtensionality/Definitions.lean`, which `Challenge.lean` repeats.
-/

public section

namespace PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

/-! ## The theorems -/

/-- **Theorem A and Corollary C.**  The small groupoids in which loops at the same object commute
and every loop has finite order form a path category, whose fibrations are the isofibrations and
whose weak equivalences are the equivalences of groupoids, such that

* every two objects have an ordinary homotopy exponential;
* the natural numbers and the one-object groupoid of the roots of unity have no strong one;
* for some object `I`, some two fibrations into `I` have no ordinary homotopy exponential in the
  slice over `I`;
* so some two composable fibrations have no ordinary homotopy Pi-type. -/
theorem ordinary_exponentials_not_strong :
    ∃ (_ : CartesianMonoidalCategory TorsionGroupoid) (_ : PathCategory TorsionGroupoid),
      (∀ {A B : TorsionGroupoid} (F : A ⟶ B), PathCategory.Fib F ↔ IsoFib F) ∧
      (∀ {A B : TorsionGroupoid} (F : A ⟶ B), PathCategory.Weq F ↔ Functor.IsEquivalence F) ∧
      (∀ X Y : TorsionGroupoid, ∃ (E : TorsionGroupoid) (ε : E ⊗ X ⟶ Y), IsExponential ε) ∧
      (∀ (E : TorsionGroupoid) (ε : E ⊗ numbers ⟶ loops), ¬ IsStrongExponential ε) ∧
      ¬ HasOrdinarySliceExponentials TorsionGroupoid ∧ ¬ HasOrdinaryPi TorsionGroupoid :=
  ⟨inferInstance, inferInstance, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun X Y => ⟨_, _, evaluate_isExponential X Y⟩, fun _ => not_isStrongExponential,
    fun h => not_hasSliceExponentials_torsionGroupoid (hasOrdinarySliceExponentials_iff.1 h),
    fun h => not_hasPi_torsionGroupoid h.hasPi⟩

/-- **Theorem B, part 1.**  Let `C` be a path category in which, for every object `I`, every two
fibrations into `I` have an ordinary homotopy exponential in the slice over `I`.  Then all these
exponentials are strong: for `x : X ⟶ I` and `y : Y ⟶ I`, every ordinary homotopy Pi-type along `x`
of the constant family `X ×_I Y ⟶ X` is strong. -/
theorem isStrong_of_sliceExponentials {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [PathCategory C] (hC : HasOrdinarySliceExponentials C) {X Y I P : C} {x : X ⟶ I} {y : Y ⟶ I}
    {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q x y) (hx : PathCategory.Fib x)
    (hy : PathCategory.Fib y) (A : PiCandidate p x) (hA : A.IsOrdinary) : A.IsStrong :=
  haveI : IsFib x := ⟨hx⟩
  haveI : IsFib p := ⟨PathCategory.fib_pullback sq hy⟩
  hA.isStrong_of_slices hC sq hy

/-- **Theorem B, part 1, for two objects.**  Under the same assumption on the slices, every ordinary
homotopy exponential of two objects of `C` is strong. -/
theorem isStrongExponential_of_sliceExponentials {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [PathCategory C] (hC : HasOrdinarySliceExponentials C) {E X Y : C}
    (ε : E ⊗ X ⟶ Y) (hε : IsExponential ε) : IsStrongExponential ε :=
  hε.isStrongExponential_of_slices (hasOrdinarySliceExponentials_iff.1 hC)

/-- **Theorem B, part 2.**  Let `C` be a path category in which every two composable fibrations have
an ordinary homotopy Pi-type.  Then every ordinary homotopy Pi-type in `C` is strong. -/
theorem isStrong_of_hasOrdinaryPi {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [PathCategory C] (hC : HasOrdinaryPi C) {X I J : C} {f : X ⟶ I} {g : I ⟶ J}
    (hf : PathCategory.Fib f) (hg : PathCategory.Fib g) (A : PiCandidate f g)
    (hA : A.IsOrdinary) : A.IsStrong :=
  haveI : IsFib f := ⟨hf⟩
  haveI : IsFib g := ⟨hg⟩
  hA.isStrong hC

/-- **An example for Theorem B.**  The small groupoids form a path category, whose fibrations are
the isofibrations and whose weak equivalences are the equivalences of groupoids, in which every two
composable fibrations have an ordinary homotopy Pi-type.  In particular every two fibrations into
the same object have an ordinary homotopy exponential in the slice over it. -/
theorem smallGroupoids_hasOrdinaryPi :
    ∃ (_ : CartesianMonoidalCategory Grpd.{u, u}) (_ : PathCategory Grpd.{u, u}),
      (∀ {A B : Grpd.{u, u}} (F : A ⟶ B), PathCategory.Fib F ↔ IsoFib F) ∧
      (∀ {A B : Grpd.{u, u}} (F : A ⟶ B), PathCategory.Weq F ↔ Functor.IsEquivalence F) ∧
      HasOrdinaryPi Grpd.{u, u} :=
  ⟨inferInstance, inferInstance, fun _ => Iff.rfl, fun _ => Iff.rfl,
    SmallGroupoid.hasPi.hasOrdinaryPi⟩

end PathCategories
