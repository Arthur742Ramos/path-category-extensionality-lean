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
* some two composable fibrations have no ordinary homotopy Pi-type. -/
theorem ordinary_exponentials_not_strong :
    ∃ (_ : CartesianMonoidalCategory TorsionGroupoid) (_ : PathCategory TorsionGroupoid),
      (∀ {A B : TorsionGroupoid} (F : A ⟶ B), PathCategory.Fib F ↔ IsoFib F) ∧
      (∀ {A B : TorsionGroupoid} (F : A ⟶ B), PathCategory.Weq F ↔ Functor.IsEquivalence F) ∧
      (∀ X Y : TorsionGroupoid, ∃ (E : TorsionGroupoid) (ε : E ⊗ X ⟶ Y), IsExponential ε) ∧
      (∀ (E : TorsionGroupoid) (ε : E ⊗ numbers ⟶ loops), ¬ IsStrongExponential ε) ∧
      ¬ HasOrdinaryPi TorsionGroupoid :=
  ⟨inferInstance, inferInstance, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun X Y => ⟨_, _, evaluate_isExponential X Y⟩, fun _ => not_isStrongExponential,
    fun h => not_hasPi_torsionGroupoid h.hasPi⟩

/-- **Theorem B for Pi-types.**  Let `C` be a path category in which every two composable
fibrations have an ordinary homotopy Pi-type.  Then every ordinary homotopy Pi-type in `C` is
strong. -/
theorem isStrong_of_hasOrdinaryPi {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [PathCategory C] (hC : HasOrdinaryPi C) {X I J : C} {f : X ⟶ I} {g : I ⟶ J}
    (hf : PathCategory.Fib f) (hg : PathCategory.Fib g) (A : PiCandidate f g)
    (hA : A.IsOrdinary) : A.IsStrong :=
  haveI : IsFib f := ⟨hf⟩
  haveI : IsFib g := ⟨hg⟩
  hA.isStrong hC

/-- **Theorem B for exponentials.**  Let `C` be a path category in which every two composable
fibrations have an ordinary homotopy Pi-type.  Then every ordinary homotopy exponential in `C` is
strong. -/
theorem isStrongExponential_of_hasOrdinaryPi {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [PathCategory C] (hC : HasOrdinaryPi C) {E X Y : C}
    (ε : E ⊗ X ⟶ Y) (hε : IsExponential ε) : IsStrongExponential ε :=
  hε.isStrongExponential hC.hasPi

/-- **An example for Theorem B.**  The small groupoids form a path category, whose fibrations are
the isofibrations and whose weak equivalences are the equivalences of groupoids, in which every two
composable fibrations have an ordinary homotopy Pi-type. -/
theorem smallGroupoids_hasOrdinaryPi :
    ∃ (_ : CartesianMonoidalCategory Grpd.{u, u}) (_ : PathCategory Grpd.{u, u}),
      (∀ {A B : Grpd.{u, u}} (F : A ⟶ B), PathCategory.Fib F ↔ IsoFib F) ∧
      (∀ {A B : Grpd.{u, u}} (F : A ⟶ B), PathCategory.Weq F ↔ Functor.IsEquivalence F) ∧
      HasOrdinaryPi Grpd.{u, u} :=
  ⟨inferInstance, inferInstance, fun _ => Iff.rfl, fun _ => Iff.rfl,
    SmallGroupoid.hasPi.hasOrdinaryPi⟩

end PathCategories
