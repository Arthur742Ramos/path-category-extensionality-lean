/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Ruy J. G. B. de Queiroz, Anjolina Grisi de Oliveira
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Basic.Complex.Basic

/-!
# Extensionality for homotopy function spaces in path categories: the statements

Suppose that functions with homotopic values are always homotopic.  Does every homotopy between the
values then come from a homotopy between the functions?  In a path category this asks whether an
*ordinary* homotopy function space is *strong*.  Both notions, and path categories as used here, are
those of

* M. den Besten, *On homotopy exponentials in path categories*, arXiv:2010.14313, Definitions 2.1,
  4.4 and 4.5.  Path categories are due to B. van den Berg and I. Moerdijk, arXiv:1603.02456.

Theorem A and part 1 of Theorem B answer this together.  The function spaces of `C` itself are not
enough, and the function spaces of all slices of `C` are.

* `ordinary_exponentials_not_strong` (Theorem A and Corollary C): **no**, if only the ordinary
  function spaces between any two objects of the path category are given.  After Example 4.9 den
  Besten writes that no example of an ordinary homotopy exponential that is not strong is available,
  and suspects that the two notions differ.  This gives an example of that kind.
* `isStrong_of_sliceExponentials` and `isStrongExponential_of_sliceExponentials` (Theorem B, part
  1): **yes**, if for every object `I` any two fibrations into `I` have an ordinary function space
  over `I`.  Nothing is claimed for a path category that has only some of them.  When functions
  compute strictly this is a theorem of Voevodsky in type theory, written up by Lumsdaine in 2011.
* `isStrong_of_hasOrdinaryPi` (Theorem B, part 2): the same for dependent function spaces, if all
  ordinary homotopy Pi-types exist.
* `hasOrdinaryPi_iff_sliceExponentials` and `exists_isOrdinary_of_two_exponentials` (Theorem B, part
  3): the two assumptions are equivalent.  For fibrations `B ⟶ A ⟶ J`, the exponentials `B^A` and
  `A^A` over `J` are enough for a homotopy Pi-type of `B` along `A ⟶ J`.
* `isStrongExponential_of_fibration` (Corollary D): if all ordinary homotopy Pi-types exist, van den
  Berg and Moerdijk's construction of an exponential from a fibration (Proposition 5.5) works.
* `evaluation_isEquivalence` (Corollary E): under the same assumption, evaluation is an equivalence
  between groupoids of maps, written out for maps and homotopies.
* `smallGroupoids_hasOrdinaryPi`: an example.  The path category of small groupoids, the groupoid
  model of Hofmann and Streicher, satisfies the hypotheses of both parts of Theorem B.

## How the definitions match den Besten's

* `PathCategory` states the seven axioms of Definition 2.1 as nine properties, because axioms 2 and
  5 are split in two.  It also assumes chosen finite products (Mathlib's
  `CartesianMonoidalCategory`), which Definition 2.1 only implies, by axioms 2 and 6.
* Den Besten asks that a functor between groupoids of maps is essentially surjective (weak), also
  essentially injective (ordinary), or essentially surjective and full (strong).  The arrows of
  these groupoids are homotopies up to homotopy over the end points.  Here the conditions are
  written out for maps and homotopies, for every test object `T`.
* The groupoids depend on a choice of path objects, and the action on homotopies on a choice of a
  filler, both only up to equivalence.  The strong forms ask for some choice with the property, so
  that "not strong" excludes every choice.  Pullbacks are not chosen: a condition about `T ×_J I` is
  stated for every pullback.
* An exponential in the slice over `I` is stated as a homotopy Pi-type of a constant family, see
  `HasOrdinarySliceExponentials`.  In a slice only fibrations into `I` are objects, so only they
  test an exponential there.  Here all maps into `I` do.  This makes no difference (van den Berg and
  Moerdijk, Remark 5.3; `isPi_of_fibrations` in the library).

The nine theorem bodies marked `sorry` are the only omissions; `Solution.lean` proves them.
-/

@[expose] public section

namespace PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u v₁ u₁ v₂ u₂

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-! ## Path categories (den Besten, Definitions 2.1, 2.6 and 2.10) -/

/-- A factorization of the diagonal of `X` by a weak equivalence followed by a fibration, for given
classes of weak equivalences and fibrations. -/
structure PathObjectFor (W F : MorphismProperty C) (X : C) where
  /-- The object of paths. -/
  obj : C
  /-- The trivial path. -/
  r : X ⟶ obj
  /-- The start of a path. -/
  s : obj ⟶ X
  /-- The end of a path. -/
  t : obj ⟶ X
  r_s : r ≫ s = 𝟙 X
  r_t : r ≫ t = 𝟙 X
  weq : W r
  fib : F (lift s t)

variable (C) in
/-- **Path categories**: Definition 2.1 of den Besten, arXiv:2010.14313. -/
class PathCategory where
  /-- The fibrations. -/
  Fib : MorphismProperty C
  /-- The weak equivalences. -/
  Weq : MorphismProperty C
  /-- Fibrations are closed under composition. -/
  fib_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Fib f → Fib g → Fib (f ≫ g)
  /-- The pullback of a fibration along any map exists. -/
  exists_pullback {X Y Z : C} (f : X ⟶ Z) (p : Y ⟶ Z) :
    Fib p → ∃ (P : C) (a : P ⟶ X) (b : P ⟶ Y), IsPullback a b f p
  /-- The pullback of a fibration is a fibration. -/
  fib_pullback {P X Y Z : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {p : Y ⟶ Z} :
    IsPullback a b f p → Fib p → Fib a
  /-- The pullback of an acyclic fibration is an acyclic fibration. -/
  acyclic_pullback {P X Y Z : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {p : Y ⟶ Z} :
    IsPullback a b f p → Fib p → Weq p → Weq a
  /-- Weak equivalences satisfy 2-out-of-6. -/
  two_of_six {X Y Z T : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) :
    Weq (f ≫ g) → Weq (g ≫ h) → Weq f ∧ Weq g ∧ Weq h ∧ Weq (f ≫ g ≫ h)
  /-- Isomorphisms are acyclic fibrations. -/
  iso {X Y : C} (f : X ⟶ Y) : IsIso f → Fib f ∧ Weq f
  /-- Every acyclic fibration has a section. -/
  exists_section {X Y : C} (f : X ⟶ Y) : Fib f → Weq f → ∃ σ : Y ⟶ X, σ ≫ f = 𝟙 Y
  /-- The map to the terminal object is a fibration. -/
  fib_terminal (X : C) : Fib (toUnit X)
  /-- Every object has a path object. -/
  exists_path (X : C) : Nonempty (PathObjectFor Weq Fib X)

variable [PathCategory C]

/-- The path objects of `X`. -/
abbrev PathObject (X : C) := PathObjectFor (PathCategory.Weq (C := C)) PathCategory.Fib X

/-- Two maps are homotopic if some path object of `Y` has a map to it with these ends. -/
def Homotopic {X Y : C} (f g : X ⟶ Y) : Prop :=
  ∃ (P : PathObject Y) (H : X ⟶ P.obj), H ≫ P.s = f ∧ H ≫ P.t = g

/-- A path object of `Y` over `I`: a factorization of the diagonal of `Y` in the product over
`I`. -/
structure FibPathObject {Y I : C} (p : Y ⟶ I) where
  /-- The object of paths over `I`. -/
  obj : C
  /-- The trivial path. -/
  r : Y ⟶ obj
  /-- The start of a path. -/
  s : obj ⟶ Y
  /-- The end of a path. -/
  t : obj ⟶ Y
  r_s : r ≫ s = 𝟙 Y
  r_t : r ≫ t = 𝟙 Y
  over : s ≫ p = t ≫ p
  weq : PathCategory.Weq r
  fib {Q : C} (a b : Q ⟶ Y) (h : IsPullback a b p p) : PathCategory.Fib (h.lift s t over)

/-- Two maps with the same composite to `I` are homotopic over `I` if some path object over `I` has
a map to it with these ends. -/
def FibHomotopic {X Y I : C} (p : Y ⟶ I) (f g : X ⟶ Y) : Prop :=
  ∃ (P : FibPathObject p) (H : X ⟶ P.obj), H ≫ P.s = f ∧ H ≫ P.t = g

/-- Two maps into the paths of `Y` over `I` are homotopic *over the end points*, that is, over
`Y ×_I Y`. -/
def FibPathObject.HomotopicRelEnds {X Y I : C} {p : Y ⟶ I} (P : FibPathObject p)
    (H K : X ⟶ P.obj) : Prop :=
  ∃ (Q : C) (a b : Q ⟶ Y) (h : IsPullback a b p p), FibHomotopic (h.lift P.s P.t P.over) H K

/-! ## Homotopy exponentials (den Besten, Definition 4.4) -/

/-- The action of a map `ε` of two arguments on paths: a filler of the square with the trivial paths
and the end points. -/
structure PathMap {E X Y : C} (ε : E ⊗ X ⟶ Y) (P : PathObject E) (Q : PathObject X)
    (O : PathObject Y) where
  /-- The map on paths. -/
  map : P.obj ⊗ Q.obj ⟶ O.obj
  map_s : map ≫ O.s = (P.s ⊗ₘ Q.s) ≫ ε
  map_t : map ≫ O.t = (P.t ⊗ₘ Q.t) ≫ ε
  map_r : FibHomotopic (lift O.s O.t) ((P.r ⊗ₘ Q.r) ≫ map) (ε ≫ O.r)

/-- `ε : E × X ⟶ Y` is a *weak homotopy exponential*: for every `T`, each map `T × X ⟶ Y` is
homotopic to the evaluation of a map `T ⟶ E`. -/
def IsWeakExponential {E X Y : C} (ε : E ⊗ X ⟶ Y) : Prop :=
  ∀ (T : C) (h : T ⊗ X ⟶ Y), ∃ f : T ⟶ E, Homotopic ((f ▷ X) ≫ ε) h

/-- `ε : E × X ⟶ Y` is an (ordinary) *homotopy exponential*: it is a weak one, and for every `T`,
two maps `T ⟶ E` with homotopic evaluations are homotopic. -/
def IsExponential {E X Y : C} (ε : E ⊗ X ⟶ Y) : Prop :=
  IsWeakExponential ε ∧ ∀ (T : C) (f g : T ⟶ E),
    Homotopic ((f ▷ X) ≫ ε) ((g ▷ X) ≫ ε) → Homotopic f g

/-- `ε : E × X ⟶ Y` is a *strong homotopy exponential*: it is a weak one, and for every `T`, each
homotopy between the evaluations of two maps `f` and `g` is the evaluation of a homotopy between `f`
and `g`, up to a homotopy over the end points. -/
def IsStrongExponential {E X Y : C} (ε : E ⊗ X ⟶ Y) : Prop :=
  IsWeakExponential ε ∧ ∃ (P : PathObject E) (Q : PathObject X) (O : PathObject Y)
    (M : PathMap ε P Q O), ∀ (T : C) (f g : T ⟶ E) (H : T ⊗ X ⟶ O.obj),
      H ≫ O.s = (f ▷ X) ≫ ε → H ≫ O.t = (g ▷ X) ≫ ε →
      ∃ K : T ⟶ P.obj, K ≫ P.s = f ∧ K ≫ P.t = g ∧
        FibHomotopic (lift O.s O.t) ((K ⊗ₘ Q.r) ≫ M.map) H

/-! ## Homotopy Pi-types (den Besten, Definition 4.5) -/

/-- What a homotopy Pi-type for `f : X ⟶ I` and `g : I ⟶ J` consists of: a fibration `e : E ⟶ J` and
a map `ε : E ×_J I ⟶ X` over `I`, the evaluation. -/
structure PiCandidate {X I J : C} (f : X ⟶ I) (g : I ⟶ J) where
  /-- The object of dependent functions. -/
  E : C
  /-- The projection to the base. -/
  e : E ⟶ J
  fib : PathCategory.Fib e
  /-- The pullback `E ×_J I`. -/
  dom : C
  /-- The function in a pair of a function and an argument. -/
  fn : dom ⟶ E
  /-- The argument in a pair of a function and an argument. -/
  arg : dom ⟶ I
  isPullback : IsPullback fn arg e g
  /-- The evaluation. -/
  ε : dom ⟶ X
  over : ε ≫ f = arg

namespace PiCandidate

variable {X I J : C} {f : X ⟶ I} {g : I ⟶ J} (A : PiCandidate f g)

/-- The value of a map `a : T ⟶ E` over `d : T ⟶ J`: the map `T ×_J I ⟶ X` over `I` that sends
`(t, i)` to `ε (a t, i)`.  Here `Q` is any pullback `T ×_J I`. -/
noncomputable def value {T Q : C} {d : T ⟶ J} {q₁ : Q ⟶ T} {q₂ : Q ⟶ I}
    (sq : IsPullback q₁ q₂ d g) (a : T ⟶ A.E) (h : a ≫ A.e = d) : Q ⟶ X :=
  A.isPullback.lift (q₁ ≫ a) q₂ (by rw [Category.assoc, h, sq.w]) ≫ A.ε

/-- A *weak homotopy Pi-type*: for every `d : T ⟶ J`, each map `T ×_J I ⟶ X` over `I` is homotopic
over `I` to the value of a map `T ⟶ E` over `J`. -/
def IsWeak : Prop :=
  ∀ {T Q : C} {d : T ⟶ J} {q₁ : Q ⟶ T} {q₂ : Q ⟶ I} (sq : IsPullback q₁ q₂ d g) (x : Q ⟶ X),
    x ≫ f = q₂ → ∃ (a : T ⟶ A.E) (h : a ≫ A.e = d), FibHomotopic f (A.value sq a h) x

/-- An (ordinary) *homotopy Pi-type*: it is a weak one, and for every `d : T ⟶ J`, two maps `T ⟶ E`
over `J` whose values are homotopic over `I` are homotopic over `J`. -/
def IsOrdinary : Prop :=
  A.IsWeak ∧ ∀ {T Q : C} {d : T ⟶ J} {q₁ : Q ⟶ T} {q₂ : Q ⟶ I} (sq : IsPullback q₁ q₂ d g)
    (a a' : T ⟶ A.E) (h : a ≫ A.e = d) (h' : a' ≫ A.e = d),
      FibHomotopic f (A.value sq a h) (A.value sq a' h') → FibHomotopic A.e a a'

/-- The action of the evaluation on homotopies: a map `(p, i) ↦ ε (p, i)` from pairs of a path `p`
in `E` over `J` and an argument `i` to the paths in `X` over `I`.  It is a filler of the square with
the trivial paths and the end points. -/
structure PathMap (P : FibPathObject A.e) (O : FibPathObject f) where
  /-- The pullback of `I` to the paths in `E` over `J`. -/
  dom : C
  /-- The path in a pair of a path and an argument. -/
  path : dom ⟶ P.obj
  /-- The argument in a pair of a path and an argument. -/
  arg : dom ⟶ I
  isPullback : IsPullback path arg (P.s ≫ A.e) g
  /-- The map on paths. -/
  map : dom ⟶ O.obj
  map_s : map ≫ O.s = A.value isPullback P.s rfl
  map_t : map ≫ O.t = A.value isPullback P.t P.over.symm
  map_r : O.HomotopicRelEnds (isPullback.lift (A.fn ≫ P.r) A.arg
    (by rw [Category.assoc, reassoc_of% P.r_s, A.isPullback.w]) ≫ map) (A.ε ≫ O.r)

/-- A *strong homotopy Pi-type*: it is a weak one, and for every `d : T ⟶ J`, each homotopy over `I`
between the values of two maps `a` and `a'` is the value of a homotopy over `J` between `a` and
`a'`, up to a homotopy over the end points. -/
def IsStrong : Prop :=
  A.IsWeak ∧ ∃ (P : FibPathObject A.e) (O : FibPathObject f) (M : A.PathMap P O),
    ∀ {T Q : C} {d : T ⟶ J} {q₁ : Q ⟶ T} {q₂ : Q ⟶ I} (sq : IsPullback q₁ q₂ d g)
      (a a' : T ⟶ A.E) (h : a ≫ A.e = d) (h' : a' ≫ A.e = d) (H : Q ⟶ O.obj),
      H ≫ O.s = A.value sq a h → H ≫ O.t = A.value sq a' h' →
      ∃ (K : T ⟶ P.obj) (hK : K ≫ P.s = a), K ≫ P.t = a' ∧
        O.HomotopicRelEnds (M.isPullback.lift (q₁ ≫ K) q₂
          (by rw [Category.assoc, reassoc_of% hK, h, sq.w]) ≫ M.map) H

end PiCandidate

variable (C) in
/-- The path category has an ordinary homotopy Pi-type for every two composable fibrations. -/
def HasOrdinaryPi : Prop :=
  ∀ {X I J : C} (f : X ⟶ I) (g : I ⟶ J), PathCategory.Fib f → PathCategory.Fib g →
    ∃ A : PiCandidate f g, A.IsOrdinary

variable (C) in
/-- Every two fibrations `x : X ⟶ I` and `y : Y ⟶ I` into the same object have an ordinary homotopy
exponential in the slice over `I`.  A map `T ×_I X ⟶ Y` over `I` is the same as a map
`T ×_I X ⟶ X ×_I Y` over `X`.  So this exponential is a homotopy Pi-type along `x` of the constant
family `Y`, that is, of the projection `p : X ×_I Y ⟶ X`.  Here `P` is any pullback `X ×_I Y`. -/
def HasOrdinarySliceExponentials : Prop :=
  ∀ {X Y I P : C} {x : X ⟶ I} {y : Y ⟶ I} {p : P ⟶ X} {q : P ⟶ Y}, IsPullback p q x y →
    PathCategory.Fib x → PathCategory.Fib y → ∃ A : PiCandidate p x, A.IsOrdinary

/-! ## The groupoids of Theorem A -/

/-- A groupoid is *torsion* if every loop in it has finite order. -/
def Torsion (T : Type u) [Groupoid.{v} T] : Prop :=
  ∀ (x : T) (f : End x), IsOfFinOrder f

/-- A groupoid is *abelian* if any two loops at the same object commute. -/
def Abelian (T : Type u) [Groupoid.{v} T] : Prop :=
  ∀ (x : T) (f g : End x), f * g = g * f

/-- A functor is an *isofibration* if every arrow from the image of `x` is the image of an arrow
from `x`. -/
def IsoFib {A : Type u₁} {B : Type u₂} [Groupoid.{v₁} A] [Groupoid.{v₂} B]
    (F : A ⥤ B) : Prop :=
  ∀ (x : A) {y : B} (g : F.obj x ⟶ y), ∃ (x' : A) (f : x ⟶ x'),
    (⟨F.obj x', F.map f⟩ : Σ y, F.obj x ⟶ y) = ⟨y, g⟩

/-- The small groupoids whose loops have finite order and commute at each object. -/
structure TorsionGroupoid : Type 1 where
  /-- The underlying type. -/
  of : Type
  /-- The groupoid. -/
  [str : Groupoid.{0} of]
  /-- Every loop has finite order. -/
  torsion : Torsion of
  /-- Loops at the same object commute. -/
  comm : Abelian of

attribute [instance] TorsionGroupoid.str

namespace TorsionGroupoid

/-- The maps are the functors. -/
instance : Category TorsionGroupoid where
  Hom A B := A.of ⥤ B.of
  id A := 𝟭 A.of
  comp F G := F ⋙ G

end TorsionGroupoid

/-- The set of natural numbers, as a groupoid with only trivial arrows. -/
def numbers : TorsionGroupoid where
  of := Discrete ℕ
  torsion _ _ := isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, End.ext (Subsingleton.elim _ _)⟩
  comm _ _ _ := End.ext (Subsingleton.elim _ _)

/-- The group of the complex roots of unity: the units of `ℂ` of finite order. -/
abbrev Roots : Type := CommGroup.torsion ℂˣ

/-- The groupoid with one object whose loops are the roots of unity. -/
def loops : TorsionGroupoid where
  of := SingleObj Roots
  torsion _ k := (SingleObj.toEnd Roots).toMonoidHom.isOfFinOrder
    (Submonoid.isOfFinOrder_coe.1 k.asHom.2)
  comm _ f g := End.ext (mul_comm (G := Roots) f.asHom g.asHom)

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
      ¬ HasOrdinarySliceExponentials TorsionGroupoid ∧ ¬ HasOrdinaryPi TorsionGroupoid := by
  sorry

/-- **Theorem B, part 1.**  Let `C` be a path category in which, for every object `I`, every two
fibrations into `I` have an ordinary homotopy exponential in the slice over `I`.  Then all these
exponentials are strong: for `x : X ⟶ I` and `y : Y ⟶ I`, every ordinary homotopy Pi-type along `x`
of the constant family `X ×_I Y ⟶ X` is strong. -/
theorem isStrong_of_sliceExponentials {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [PathCategory C] (hC : HasOrdinarySliceExponentials C) {X Y I P : C} {x : X ⟶ I} {y : Y ⟶ I}
    {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q x y) (hx : PathCategory.Fib x)
    (hy : PathCategory.Fib y) (A : PiCandidate p x) (hA : A.IsOrdinary) : A.IsStrong := by
  sorry

/-- **Theorem B, part 1, for two objects.**  Under the same assumption on the slices, every ordinary
homotopy exponential of two objects of `C` is strong. -/
theorem isStrongExponential_of_sliceExponentials {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [PathCategory C] (hC : HasOrdinarySliceExponentials C) {E X Y : C}
    (ε : E ⊗ X ⟶ Y) (hε : IsExponential ε) : IsStrongExponential ε := by
  sorry

/-- **Theorem B, part 2.**  Let `C` be a path category in which every two composable fibrations have
an ordinary homotopy Pi-type.  Then every ordinary homotopy Pi-type in `C` is strong. -/
theorem isStrong_of_hasOrdinaryPi {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [PathCategory C] (hC : HasOrdinaryPi C) {X I J : C} {f : X ⟶ I} {g : I ⟶ J}
    (hf : PathCategory.Fib f) (hg : PathCategory.Fib g) (A : PiCandidate f g)
    (hA : A.IsOrdinary) : A.IsStrong := by
  sorry

/-- **Theorem B, part 3.**  A path category has all ordinary homotopy exponentials in its slices
exactly if it has all ordinary homotopy Pi-types. -/
theorem hasOrdinaryPi_iff_sliceExponentials {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [PathCategory C] :
    HasOrdinarySliceExponentials C ↔ HasOrdinaryPi C := by
  sorry

/-- **Theorem B, part 3, for two exponentials.**  Let `p : B ⟶ A` and `g : A ⟶ J` be fibrations, `P`
a pullback `A ×_J B` and `P'` a pullback `A ×_J A`.  If `B` and `A` have ordinary homotopy
exponentials `B^A` and `A^A` in the slice over `J`, then `p` has an ordinary homotopy Pi-type
along `g`. -/
theorem exists_isOrdinary_of_two_exponentials {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [PathCategory C] {A B J P P' : C} {p : B ⟶ A} {g : A ⟶ J}
    (hp : PathCategory.Fib p) (hg : PathCategory.Fib g) {a : P ⟶ A} {b : P ⟶ B}
    (sq : IsPullback a b g (p ≫ g)) {a' b' : P' ⟶ A} (sq' : IsPullback a' b' g g)
    (S : PiCandidate a g) (hS : S.IsOrdinary) (S' : PiCandidate a' g) (hS' : S'.IsOrdinary) :
    ∃ D : PiCandidate p g, D.IsOrdinary := by
  sorry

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
      (A.isPullback.lift (fst A.E X) (A.e ▷ X) (whiskerRight_fst _ _).symm ≫ A.ε ≫ b) := by
  sorry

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
          FibHomotopic (lift P.s P.t) K K')) := by
  sorry

/-- **An example for Theorem B.**  The small groupoids form a path category, whose fibrations are
the isofibrations and whose weak equivalences are the equivalences of groupoids, in which every two
composable fibrations have an ordinary homotopy Pi-type.  In particular every two fibrations into
the same object have an ordinary homotopy exponential in the slice over it. -/
theorem smallGroupoids_hasOrdinaryPi :
    ∃ (_ : CartesianMonoidalCategory Grpd.{u, u}) (_ : PathCategory Grpd.{u, u}),
      (∀ {A B : Grpd.{u, u}} (F : A ⟶ B), PathCategory.Fib F ↔ IsoFib F) ∧
      (∀ {A B : Grpd.{u, u}} (F : A ⟶ B), PathCategory.Weq F ↔ Functor.IsEquivalence F) ∧
      HasOrdinaryPi Grpd.{u, u} := by
  sorry

end PathCategories
