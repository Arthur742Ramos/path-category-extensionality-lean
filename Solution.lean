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

/-- **Theorem B, part 3.**  A path category has all ordinary homotopy exponentials in its slices
exactly if it has all ordinary homotopy Pi-types. -/
theorem hasOrdinaryPi_iff_sliceExponentials {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [PathCategory C] :
    HasOrdinarySliceExponentials C ↔ HasOrdinaryPi C :=
  ordinarySlices_iff_ordinaryPi

/-- **Theorem B, part 3, for two exponentials.**  Let `p : B ⟶ A` and `g : A ⟶ J` be fibrations, `P`
a pullback `A ×_J B` and `P'` a pullback `A ×_J A`.  If `B` and `A` have ordinary homotopy
exponentials `B^A` and `A^A` in the slice over `J`, then `p` has an ordinary homotopy Pi-type
along `g`. -/
theorem exists_isOrdinary_of_two_exponentials {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [PathCategory C] {A B J P P' : C} {p : B ⟶ A} {g : A ⟶ J}
    (hp : PathCategory.Fib p) (hg : PathCategory.Fib g) {a : P ⟶ A} {b : P ⟶ B}
    (sq : IsPullback a b g (p ≫ g)) {a' b' : P' ⟶ A} (sq' : IsPullback a' b' g g)
    (S : PiCandidate a g) (hS : S.IsOrdinary) (S' : PiCandidate a' g) (hS' : S'.IsOrdinary) :
    ∃ D : PiCandidate p g, D.IsOrdinary :=
  exists_isOrdinary_of_two hp hg sq sq' S hS S' hS'

/-- **Corollary D.**  Let `C` be a path category in which every two composable fibrations have an
ordinary homotopy Pi-type.  Let `ε : E ⊗ X ⟶ Y` be an ordinary homotopy exponential and `p : Z ⟶ Y`
a fibration.  Pull `p` back along `ε` to `a : P ⟶ E ⊗ X`, and let `A` be an ordinary homotopy
Pi-type of `a` along the projection `E ⊗ X ⟶ E`.  Then `A.E` is a strong homotopy exponential of `X` and
`Z`.  Its evaluation sends `(c, x)` to the second component of the value of `c` at `(A.e c, x)`. -/
theorem isStrongExponential_of_fibration {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [PathCategory C] (hC : HasOrdinaryPi C) {E X Y Z P : C}
    (ε : E ⊗ X ⟶ Y) (hε : IsExponential ε) {p : Z ⟶ Y} (hp : PathCategory.Fib p)
    {a : P ⟶ E ⊗ X} {b : P ⟶ Z} (sq : IsPullback a b ε p) (A : PiCandidate a (fst E X))
    (hA : A.IsOrdinary) :
    IsStrongExponential
      (A.isPullback.lift (fst A.E X) (A.e ▷ X) (whiskerRight_fst _ _).symm ≫ A.ε ≫ b) :=
  hε.isStrongExponential_of_fibration hC hp sq A hA

/-- **Corollary E.**  Let `C` be a path category in which every two composable fibrations have an
ordinary homotopy Pi-type, and let `ε : E ⊗ X ⟶ Y` be an ordinary homotopy exponential.  Then
evaluation is an equivalence from the groupoid of maps `T ⟶ E` to that of maps `T ⊗ X ⟶ Y`.  Written
out, for any path objects `P`, `Q` and `O`, there is an action `M` of `ε` on paths, and for every
such action and every `T`

* every map `T ⊗ X ⟶ Y` is homotopic to the evaluation of a map `T ⟶ E` (essentially surjective);
* every homotopy between the evaluations of two maps is the evaluation of a homotopy between them,
  up to a homotopy over the end points (full);
* two homotopies with the same end points are homotopic over the end points exactly if their
  evaluations are (well defined on classes, and faithful).

The composition of homotopies is not part of the statement. -/
theorem evaluation_isEquivalence {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [PathCategory C] (hC : HasOrdinaryPi C) {E X Y : C} (ε : E ⊗ X ⟶ Y) (hε : IsExponential ε)
    (P : PathObject E) (Q : PathObject X) (O : PathObject Y) :
    Nonempty (PathMap ε P Q O) ∧ ∀ (M : PathMap ε P Q O) (T : C),
      (∀ h : T ⊗ X ⟶ Y, ∃ f : T ⟶ E, Homotopic ((f ▷ X) ≫ ε) h) ∧
      (∀ (f g : T ⟶ E) (H : T ⊗ X ⟶ O.obj),
        H ≫ O.s = (f ▷ X) ≫ ε → H ≫ O.t = (g ▷ X) ≫ ε →
        ∃ K : T ⟶ P.obj, K ≫ P.s = f ∧ K ≫ P.t = g ∧
          FibHomotopic (lift O.s O.t) ((K ⊗ₘ Q.r) ≫ M.map) H) ∧
      (∀ K K' : T ⟶ P.obj, K ≫ P.s = K' ≫ P.s → K ≫ P.t = K' ≫ P.t →
        (FibHomotopic (lift O.s O.t) ((K ⊗ₘ Q.r) ≫ M.map) ((K' ⊗ₘ Q.r) ≫ M.map) ↔
          FibHomotopic (lift P.s P.t) K K')) :=
  ⟨PathMap.nonempty ε P Q O, fun M T => ⟨hε.1 T, (hε.full_and_faithful hC M).1 T,
    (hε.full_and_faithful hC M).2 T⟩⟩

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
