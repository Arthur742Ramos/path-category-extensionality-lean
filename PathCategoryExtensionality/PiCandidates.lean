/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Ruy J. G. B. de Queiroz, Anjolina Grisi de Oliveira
-/
module

public import PathCategoryExtensionality.SliceExponentialsStrong

/-!
# The two forms of homotopy Pi-types

`Definitions.lean` states den Besten's Definition 4.5 without any choice of pullbacks or path
objects, for a `PiCandidate`.  The proofs use the forms `IsPi` and `IsStrongPi` of
`HomotopyPi.lean`, for chosen pullbacks `Fp`, chosen path objects `Pa`, and homotopies up to
homotopy over the end points (`Cell`).  This file connects the two.

* `PiCandidate.IsOrdinary.isPi`: an ordinary candidate gives an `IsPi`.
* `HasOrdinaryPi.hasPi`, `HasPi.hasOrdinaryPi` and `hasOrdinarySliceExponentials_iff`: having all of
  them, or all exponentials in the slices, is the same in both forms.
* `PiCandidate.isStrong_of_isStrongPi`: an `IsStrongPi` gives a strong candidate.  The map on paths
  is a representative of the value of the generic path (`Cell.gen`).
* `PiCandidate.IsOrdinary.isStrong`: so in a path category with all ordinary homotopy Pi-types,
  every ordinary homotopy Pi-type is strong.
* `PiCandidate.IsOrdinary.isStrong_of_slices`: the same for the exponentials in the slices.
-/

@[expose] public section

namespace PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

/-- Homotopies over the end points, for the chosen path object. -/
theorem Ho.homotopicRelEnds {X Y I : C} {p : Y ⟶ I} [IsFib p] {H K : X ⟶ Pa p}
    (h : Ho (Pa.m p) H K) : (chosenFibPath p).HomotopicRelEnds H K := by
  refine ⟨_, _, _, Fp.isPullback p p, ?_⟩
  have e : (Fp.isPullback p p).lift (Pa.s p) (Pa.t p) (Pa.s_p p) = Pa.m p :=
    (Fp.isPullback p p).hom_ext (by simp) (by simp)
  change FibHomotopic ((Fp.isPullback p p).lift (Pa.s p) (Pa.t p) (Pa.s_p p)) H K
  rw [e]
  exact h.fibHomotopic

/-! ## Values of cells at points -/

section Values

variable {E J I X T W : C} {e : E ⟶ J} [IsFib e] {g : I ⟶ J} [IsFib g] {f : X ⟶ I} [IsFib f]
  {ε : Fp e g ⟶ X} (hε : ε ≫ f = Fp.snd e g)

/-- The value of a cell of `E` at a point of `I`. -/
noncomputable def cellAt {b b' : W ⟶ E} (c : Cell e b b') (i : W ⟶ I) (w : b ≫ e = i ≫ g)
    (w' : b' ≫ e = i ≫ g) {y y' : W ⟶ X} (m : Fp.lift b i w ≫ ε = y)
    (m' : Fp.lift b' i w' ≫ ε = y') : Cell f y y' :=
  (Cell.pull (Fp.isPullback e g) (y := Fp.lift b i w) (y' := Fp.lift b' i w') (by simp)
    (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _) c).push (isOver_evaluation hε) m m'

theorem cellAt_refl (b : W ⟶ E) (i : W ⟶ I) (w w' : b ≫ e = i ≫ g) {y : W ⟶ X}
    (m : Fp.lift b i w ≫ ε = y) (m' : Fp.lift b i w' ≫ ε = y) :
    cellAt hε (Cell.refl e b) i w w' m m' = Cell.refl f y := by
  rw [cellAt, ← Cell.eq_pull (d := Cell.refl _ _) _ _ _ _ (Cell.push_refl _ _ _ _), Cell.push_refl]

/-- The value of a homotopy, restricted along a map. -/
theorem res_valueCell_at {d : T ⟶ J} {a a' : T ⟶ E} (h : a ≫ e = d) (h' : a' ≫ e = d)
    (c : Cell e a a') (τ : W ⟶ Fp d g) {b b' : W ⟶ E} (n : (τ ≫ Fp.fst d g) ≫ a = b)
    (n' : (τ ≫ Fp.fst d g) ≫ a' = b') {i : W ⟶ I} (hi : τ ≫ Fp.snd d g = i) (w w') {y y' : W ⟶ X}
    (l : τ ≫ valueAt ε d a h = y) (l' : τ ≫ valueAt ε d a' h' = y') (m m') :
    (valueCell ε hε h h' c).res τ l l' = cellAt hε (c.res (τ ≫ Fp.fst d g) n n') i w w' m m' := by
  subst n n' hi
  have k : ∀ (b : T ⟶ E) (q : (Fp.fst d g ≫ b) ≫ e = Fp.snd d g ≫ g)
      (q' : ((τ ≫ Fp.fst d g) ≫ b) ≫ e = (τ ≫ Fp.snd d g) ≫ g),
      τ ≫ Fp.lift (Fp.fst d g ≫ b) (Fp.snd d g) q =
        Fp.lift ((τ ≫ Fp.fst d g) ≫ b) (τ ≫ Fp.snd d g) q' := fun b _ _ =>
    Fp.ext (by simp) (by simp)
  refine (Cell.res_push (isOver_evaluation hε) τ _ (k a _ w) (k a' _ w')).trans ?_
  rw [cellAt, Cell.res_pull (u := (τ ≫ Fp.fst d g) ≫ a) (u' := (τ ≫ Fp.fst d g) ≫ a')
    _ _ _ _ _ _ _ _ (by simp) (by simp), Cell.res_res]

end Values

namespace PiCandidate

variable {X I J : C} {f : X ⟶ I} {g : I ⟶ J} (A : PiCandidate f g)

instance : IsFib A.e := ⟨A.fib⟩

variable [IsFib f] [IsFib g]

/-- The evaluation, on the chosen pullback. -/
noncomputable def eval : Fp A.e g ⟶ X :=
  A.isPullback.lift (Fp.fst _ _) (Fp.snd _ _) (Fp.w _ _) ≫ A.ε

omit [IsFib f] in
theorem eval_over : A.eval ≫ f = Fp.snd _ _ := by rw [eval, Category.assoc, A.over]; simp

section Value

variable {T Q : C} {d : T ⟶ J} {q₁ : Q ⟶ T} {q₂ : Q ⟶ I} (sq : IsPullback q₁ q₂ d g)
  (a : T ⟶ A.E) (h : a ≫ A.e = d)

omit [IsFib f] in
theorem value_fp : A.value (Fp.isPullback d g) a h = valueAt A.eval d a h := by
  rw [value, valueAt, eval, ← Category.assoc]
  congr 1
  exact A.isPullback.hom_ext (by simp) (by simp)

omit [IsFib f] in
theorem lift_valueAt : Fp.lift q₁ q₂ sq.w ≫ valueAt A.eval d a h = A.value sq a h := by
  rw [value, valueAt, eval, ← Category.assoc, ← Category.assoc]
  congr 1
  exact A.isPullback.hom_ext (by simp) (by simp)

omit [IsFib f] in
theorem lift_value :
    sq.lift (Fp.fst d g) (Fp.snd d g) (Fp.w _ _) ≫ A.value sq a h = valueAt A.eval d a h := by
  rw [value, valueAt, eval, ← Category.assoc, ← Category.assoc]
  congr 1
  exact A.isPullback.hom_ext (by simp) (by simp)

end Value

variable {A}

/-- An ordinary candidate is an ordinary homotopy Pi-type for the chosen pullbacks. -/
theorem IsOrdinary.isPi (hA : A.IsOrdinary) : IsPi A.e g f A.eval where
  over := A.eval_over
  exists_lam d x hx := by
    obtain ⟨a, h, k⟩ := hA.1 (Fp.isPullback d g) x hx
    rw [value_fp] at k
    exact ⟨a, h, fibHomotopic_iff_ho.1 k⟩
  ext d a a' h h' k := by
    refine fibHomotopic_iff_ho.1 (hA.2 (Fp.isPullback d g) a a' h h' ?_)
    rw [value_fp, value_fp]
    exact k.fibHomotopic

/-- A strong homotopy Pi-type for the chosen pullbacks and path objects gives a strong candidate. -/
theorem isStrong_of_isStrongPi (hw : A.IsWeak) (hA : IsStrongPi A.e g f A.eval) : A.IsStrong := by
  -- the value of the generic path, and a map that represents it
  obtain ⟨m, ms, mt, hm⟩ := Cell.mk_surjective (valueCell A.eval A.eval_over
    (d := Pa.s A.e ≫ A.e) rfl (Pa.s_p A.e).symm (Cell.gen A.e))
  let M : A.PathMap (chosenFibPath A.e) (chosenFibPath f) :=
    { dom := Fp (Pa.s A.e ≫ A.e) g
      path := Fp.fst _ _
      arg := Fp.snd _ _
      isPullback := Fp.isPullback _ _
      map := m
      map_s := ms.trans (A.value_fp _ _).symm
      map_t := mt.trans (A.value_fp _ _).symm
      map_r := by
        refine Ho.homotopicRelEnds ?_
        change Ho (Pa.m f) ((Fp.isPullback (Pa.s A.e ≫ A.e) g).lift (A.fn ≫ Pa.r A.e) A.arg _ ≫ m)
          (A.ε ≫ Pa.r f)
        have hw : (A.fn ≫ Pa.r A.e) ≫ Pa.s A.e ≫ A.e = A.arg ≫ g := by
          simpa using A.isPullback.w
        have hl : ∀ b, b = A.fn → ∀ q : b ≫ A.e = A.arg ≫ g, Fp.lift b A.arg q ≫ A.eval = A.ε := by
          rintro _ rfl q
          rw [eval, ← Category.assoc, ← Category.id_comp A.ε, ← Category.assoc]
          congr 1
          exact A.isPullback.hom_ext (by simp) (by simp)
        let j : A.dom ⟶ Fp (Pa.s A.e ≫ A.e) g := Fp.lift (A.fn ≫ Pa.r A.e) A.arg hw
        have k : ∀ (b : Pa A.e ⟶ A.E) (hb : b ≫ A.e = Pa.s A.e ≫ A.e), Pa.r A.e ≫ b = 𝟙 _ →
            j ≫ valueAt A.eval _ b hb = A.ε := by
          intro b hb e
          have e' : (A.fn ≫ Pa.r A.e) ≫ b = A.fn := by rw [Category.assoc, e, Category.comp_id]
          rw [← hl _ e' (by rw [Category.assoc _ b, hb, hw]), valueAt, ← Category.assoc]
          congr 1
          exact Fp.ext (by simp [j]) (by simp [j])
        have key := res_valueCell_at A.eval_over (d := Pa.s A.e ≫ A.e) rfl (Pa.s_p A.e).symm
          (Cell.gen A.e) j (b := A.fn) (b' := A.fn) (by simp [j]) (by simp [j]) (i := A.arg)
          (by simp [j]) A.isPullback.w A.isPullback.w (k _ rfl (Pa.r_s _))
          (k _ (Pa.s_p A.e).symm (Pa.r_t _)) (hl _ rfl _) (hl _ rfl _)
        rw [Cell.res_congr (show j ≫ Fp.fst _ _ = A.fn ≫ Pa.r A.e by simp [j]), Cell.gen_r,
          cellAt_refl, hm, Cell.res_mk] at key
        exact Cell.mk_eq.1 key }
  refine ⟨hw, chosenFibPath A.e, chosenFibPath f, M, ?_⟩
  intro T Q d q₁ q₂ sq a a' h h' H hs ht
  let σ : Fp d g ⟶ Q := sq.lift (Fp.fst d g) (Fp.snd d g) (Fp.w _ _)
  let τ : Q ⟶ Fp d g := Fp.lift q₁ q₂ sq.w
  have τσ : τ ≫ σ = 𝟙 _ := sq.hom_ext (by simp [τ, σ]) (by simp [τ, σ])
  change Q ⟶ Pa f at H
  change H ≫ Pa.s f = _ at hs
  change H ≫ Pa.t f = _ at ht
  obtain ⟨k, hk⟩ := hA.full d a a' h h' (Cell.mk (σ ≫ H)
    (by rw [Category.assoc, hs]; exact A.lift_value sq a h)
    (by rw [Category.assoc, ht]; exact A.lift_value sq a' h'))
  obtain ⟨K, hK, hK', rfl⟩ := k.mk_surjective
  refine ⟨K, hK, hK', Ho.homotopicRelEnds ?_⟩
  have hw : (q₁ ≫ K) ≫ Pa.s A.e ≫ A.e = q₂ ≫ g := by
    rw [Category.assoc, reassoc_of% hK, h, sq.w]
  change Ho (Pa.m f) ((Fp.isPullback (Pa.s A.e ≫ A.e) g).lift (q₁ ≫ K) q₂ _ ≫ m) H
  let j : Q ⟶ Fp (Pa.s A.e ≫ A.e) g := Fp.lift (q₁ ≫ K) q₂ hw
  have w : (q₁ ≫ a) ≫ A.e = q₂ ≫ g := by rw [Category.assoc, h, sq.w]
  have w' : (q₁ ≫ a') ≫ A.e = q₂ ≫ g := by rw [Category.assoc, h', sq.w]
  have n : ∀ (b : T ⟶ A.E) (hb : b ≫ A.e = d) (q : (q₁ ≫ b) ≫ A.e = q₂ ≫ g),
      Fp.lift (q₁ ≫ b) q₂ q ≫ A.eval = A.value sq b hb := by
    intro b hb q
    rw [← A.lift_valueAt, valueAt, ← Category.assoc]
    congr 1
    exact Fp.ext (by simp) (by simp)
  have l : ∀ (p : Pa A.e ⟶ A.E) (hp : p ≫ A.e = Pa.s A.e ≫ A.e) (b : T ⟶ A.E) (hb : b ≫ A.e = d),
      K ≫ p = b → j ≫ valueAt A.eval _ p hp = A.value sq b hb := by
    rintro p hp _ hb rfl
    rw [← n _ hb (by rw [Category.assoc, hb, sq.w]), valueAt, ← Category.assoc]
    congr 1
    exact Fp.ext (by simp [j]) (by simp [j])
  -- the value of `K`, computed from the generic path
  have key := res_valueCell_at A.eval_over (d := Pa.s A.e ≫ A.e) rfl (Pa.s_p A.e).symm
    (Cell.gen A.e) j (b := q₁ ≫ a) (b' := q₁ ≫ a') (by simp [j, hK]) (by simp [j, hK'])
    (i := q₂) (by simp [j]) w w' (l _ rfl a h hK) (l _ (Pa.s_p A.e).symm a' h' hK')
    (n a h w) (n a' h' w')
  -- the value of `K`, computed from `H`
  have key' := res_valueCell_at A.eval_over h h' (Cell.mk K hK hK') τ (b := q₁ ≫ a) (b' := q₁ ≫ a')
    (by simp [τ]) (by simp [τ]) (i := q₂) (by simp [τ]) w w' (A.lift_valueAt sq a h)
    (A.lift_valueAt sq a' h') (n a h w) (n a' h' w')
  rw [hk, Cell.res_mk, Cell.mk_eq_res K, Cell.res_res,
    Cell.res_congr (show (τ ≫ Fp.fst d g) ≫ K = j ≫ Fp.fst _ _ by simp [τ, j]), ← key, hm,
    Cell.res_mk] at key'
  have := Cell.mk_eq.1 key'
  rw [reassoc_of% τσ] at this
  exact this.symm

omit [IsFib f] [IsFib g] in
/-- A path category with all ordinary homotopy Pi-types has them for the chosen pullbacks. -/
theorem _root_.PathCategories.HasOrdinaryPi.hasPi (hC : HasOrdinaryPi C) : HasPi C := by
  intro X I J f g _ _
  obtain ⟨A, hA⟩ := hC f g IsFib.out IsFib.out
  exact ⟨A.E, A.e, inferInstance, A.eval, hA.isPi⟩

/-- An ordinary homotopy Pi-type for the chosen pullbacks gives an ordinary candidate. -/
theorem _root_.PathCategories.IsPi.exists_isOrdinary {E : C} {e : E ⟶ J} [IsFib e] {ε : Fp e g ⟶ X}
    (hε : IsPi e g f ε) : ∃ A : PiCandidate f g, A.IsOrdinary := by
  let A : PiCandidate f g :=
    { E := E, e := e, fib := IsFib.out, dom := Fp e g, fn := Fp.fst e g, arg := Fp.snd e g
      isPullback := Fp.isPullback e g, ε := ε, over := hε.over }
  have eval_eq : A.eval = ε := by
    refine (congrArg (· ≫ ε) (?_ : _ = 𝟙 (Fp e g))).trans (Category.id_comp ε)
    exact Fp.ext (A.isPullback.lift_fst _ _ _ |>.trans (Category.id_comp _).symm)
      (A.isPullback.lift_snd _ _ _ |>.trans (Category.id_comp _).symm)
  have hA : IsPi A.e g f A.eval := by rw [eval_eq]; exact hε
  refine ⟨A, fun {T Q d q₁ q₂} sq x hx => ?_, fun {T Q d q₁ q₂} sq a a' h h' k => ?_⟩
  · let σ : Fp d g ⟶ Q := sq.lift (Fp.fst d g) (Fp.snd d g) (Fp.w _ _)
    let τ : Q ⟶ Fp d g := Fp.lift q₁ q₂ sq.w
    have τσ : τ ≫ σ = 𝟙 _ := sq.hom_ext (by simp [τ, σ]) (by simp [τ, σ])
    obtain ⟨a, h, k⟩ := hA.exists_lam d (σ ≫ x) (by rw [Category.assoc, hx]; simp [σ])
    refine ⟨a, h, fibHomotopic_iff_ho.2 ?_⟩
    have := k.pre τ
    rwa [A.lift_valueAt sq a h, reassoc_of% τσ] at this
  · refine fibHomotopic_iff_ho.2 (hA.ext d a a' h h' ?_)
    have := (fibHomotopic_iff_ho.1 k).pre (sq.lift (Fp.fst d g) (Fp.snd d g) (Fp.w _ _))
    rwa [A.lift_value sq a h, A.lift_value sq a' h'] at this

omit [IsFib f] [IsFib g] in
/-- And conversely. -/
theorem _root_.PathCategories.HasPi.hasOrdinaryPi (hC : HasPi C) : HasOrdinaryPi C := by
  intro X I J f g hf hg
  have : IsFib f := ⟨hf⟩
  have : IsFib g := ⟨hg⟩
  obtain ⟨E, e, _, ε, hε⟩ := hC f g
  exact hε.exists_isOrdinary

omit [IsFib f] [IsFib g] in
/-- **The two forms of having all ordinary homotopy exponentials in the slices agree**: as homotopy
Pi-types of constant families, and with the maps and homotopies over the base object written out
(`IsSliceExponential`). -/
theorem _root_.PathCategories.hasOrdinarySliceExponentials_iff :
    HasOrdinarySliceExponentials C ↔ HasSliceExponentials C := by
  refine ⟨fun hC X Y I x y _ _ => ?_, fun hC X Y I P x y p q sq hx hy => ?_⟩
  · obtain ⟨A, hA⟩ := hC (Fp.isPullback x y) IsFib.out IsFib.out
    exact ⟨A.E, A.e, inferInstance, _, hA.isPi.isSliceExponential⟩
  · have : IsFib x := ⟨hx⟩
    have : IsFib y := ⟨hy⟩
    have : IsFib p := ⟨PathCategory.fib_pullback sq hy⟩
    obtain ⟨E, e, _, ε, hε⟩ := hC.exists_isPi sq.flip
    exact hε.exists_isOrdinary

omit [IsFib f] [IsFib g] in
/-- If all ordinary homotopy Pi-types exist, so do all ordinary homotopy exponentials in the
slices. -/
theorem _root_.PathCategories.HasOrdinaryPi.hasOrdinarySliceExponentials (hC : HasOrdinaryPi C) :
    HasOrdinarySliceExponentials C := fun sq hx hy =>
  hC _ _ (PathCategory.fib_pullback sq hy) hx

/-- **If a path category has all ordinary homotopy Pi-types, they are all strong.** -/
theorem IsOrdinary.isStrong (hC : HasOrdinaryPi C) (hA : A.IsOrdinary) : A.IsStrong :=
  isStrong_of_isStrongPi hA.1 (hA.isPi.isStrongPi hC.hasPi)

/-- **If a path category has all ordinary homotopy exponentials in its slices, they are all
strong.** -/
theorem IsOrdinary.isStrong_of_slices (hC : HasOrdinarySliceExponentials C) (hA : A.IsOrdinary)
    {Y : C} {q : X ⟶ Y} {y : Y ⟶ J} (sq : IsPullback f q g y) (hy : PathCategory.Fib y) :
    A.IsStrong :=
  have : IsFib y := ⟨hy⟩
  isStrong_of_isStrongPi hA.1
    (hA.isPi.isStrongPi_of_constant (hasOrdinarySliceExponentials_iff.1 hC) sq.flip)

end PiCandidate

end PathCategories
