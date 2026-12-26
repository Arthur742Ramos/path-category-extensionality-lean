/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Ruy J. G. B. de Queiroz, Anjolina Grisi de Oliveira
-/
module

public import PathCategoryExtensionality.ExponentialCorollaries

/-!
# Ordinary Pi-types from ordinary exponentials in the slices

Let `p : B ⟶ A` and `g : A ⟶ J` be fibrations.  If `B` and `A` have ordinary homotopy exponentials
`B^A` and `A^A` over `J`, then `p` has an ordinary homotopy Pi-type along `g`.

* `Sections.ofTwo`: the statement above.
* `slices_iff_pi`, `ordinarySlices_iff_ordinaryPi`: so all ordinary homotopy exponentials in the
  slices exist exactly if all ordinary homotopy Pi-types do, in the two forms of the definitions.
* `exists_isOrdinary_of_two`: the first statement for any pullbacks.

The Pi-type is the fibre of `B^A ⟶ A^A`, composition with `p`, over the identity of `A`.  Its points
are functions whose composite with `p` is homotopic to the identity, and their values can be moved
along that homotopy to sections of `p`.  Two sections that are homotopic as maps to `B` are
homotopic over `A` (`Sections.overSections`).  Two points of the fibre with homotopic values are
homotopic in `B^A`.  To get a homotopy in the fibre one has to correct its image in `A^A`, which is
a loop.  A section `x` gives a map `A^A ⟶ B^A`, composition with `x`, that splits the projection
up to homotopy near `x`.  The loop is lifted along this map (`Sections.correct`, `Sections.fibrePath`).

The construction is familiar where the universal property is strict: it gives dependent products in
locally cartesian closed categories, and Cherradi uses it for tribes (arXiv:2509.03371, Lemma 3.2).
Here the property only holds up to homotopy, so the paths have to be corrected.  For spaces, the
fact that homotopic sections are homotopic as sections is Proposition 5.7 in Crabb and James,
*Fibrewise Homotopy Theory*.  The proof does not use that ordinary function spaces are strong.
-/

@[expose] public section

namespace PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

namespace Sections
section
variable {W X Y J P : C} {q : X ⟶ Y} [IsFib q] {p : Y ⟶ J} [IsFib p]

/-- A local section up to homotopy lets us correct the image of a path.
The correction is made at b ≫ s, which need only be homotopic to x. -/
theorem correct {x x' : W ⟶ X} {y : W ⟶ Y} (hx : x ≫ q = y) (hx' : x' ≫ q = y)
    (c : Ho (q ≫ p) x x') {D : C} {a : P ⟶ D} [IsFib a] {d : D ⟶ J}
    {v : P ⟶ Y} (sq : IsPullback v a p d) (b : W ⟶ P) (hb : b ≫ v = y)
    (s : P ⟶ X) (hs : Ho p (s ≫ q) v) (h : Ho (q ≫ p) x (b ≫ s)) :
    Ho q x x' := by
  obtain ⟨k⟩ := c.cell
  obtain ⟨m⟩ := h.cell
  obtain ⟨η⟩ := hs.cell
  have hv := Cell.isOver_of_isPullback sq
  have hsq : IsOver a p (s ≫ q) := ⟨d, hs.over.trans sq.w⟩
  have hsu : IsOver a (q ≫ p) s := ⟨d, by rw [← Category.assoc, hs.over, sq.w]⟩
  let hq := Cell.isOver_base q p
  let z := (b ≫ s) ≫ q
  let n := m.push hq hx (rfl : (b ≫ s) ≫ q = z)
  let e := η.res b (Category.assoc b s q).symm hb
  let u := k.push hq hx hx'
  let r := e.symm ◇ n.symm ◇ u ◇ n ◇ e
  obtain ⟨l, hl⟩ := Cell.exists_pull sq (rfl : b ≫ a = b ≫ a) hb hb r
  let l' := l.push hsu rfl rfl
  have key : l'.push hq rfl rfl ◇ e = e ◇ r := by
    have hh := Cell.naturality hsq hv η l (Category.assoc b s q).symm
      (Category.assoc b s q).symm hb hb
    rw [hl] at hh
    unfold l'
    rw [Cell.push_push _ _ _ _ _ _ _ hsq]
    exact hh
  have key' : l'.push hq rfl rfl = n.symm ◇ u ◇ n := by
    have hh := congrArg (fun t => t ◇ e.symm) key
    simpa only [Cell.trans_assoc, Cell.trans_symm, Cell.trans_refl, r,
      Cell.trans_symm_cancel] using hh
  refine Cell.ho_of_push_eq_refl ((m ◇ l' ◇ m.symm).symm ◇ k) hx hx' ?_
  rw [Cell.push_trans _ _ _ hx hx hx', Cell.push_symm _ _ hx hx,
    Cell.push_trans _ _ _ hx rfl hx, Cell.push_trans _ _ _ rfl rfl hx,
    Cell.push_symm _ _ hx rfl, key']
  change (n ◇ (n.symm ◇ u ◇ n) ◇ n.symm).symm ◇ u = _
  simp only [Cell.trans_assoc, Cell.trans_symm, Cell.trans_refl, Cell.trans_symm_cancel,
    Cell.symm_trans]
end

variable {A B J T E S : C} {g : A ⟶ J} [IsFib g] {p : B ⟶ A} [IsFib p]
  {d : T ⟶ J} {e : E ⟶ J} [IsFib e] {a : S ⟶ J} [IsFib a]

/-- Between sections an underlying path suffices. -/
theorem overSections {x x' : Fp d g ⟶ B} (hx : x ≫ p = Fp.snd d g)
    (hx' : x' ≫ p = Fp.snd d g) (h : Ho (p ≫ g) x x') : Ho p x x' := by
  refine correct hx hx' h (Fp.isPullback d g).flip (𝟙 _) (Category.id_comp _) x ?_ ?_
  · rw [hx]; exact Ho.rfl _
  · rw [Category.id_comp]; exact Ho.rfl _

omit [IsFib e] [IsFib a] in
theorem valrestrict {Y : C} (ε : Fp e g ⟶ Y) (b : T ⟶ S) (hb : b ≫ a = d)
    (u : S ⟶ E) (hu : u ≫ e = a) :
    valueAt (valueAt ε a u hu) d b hb =
      valueAt ε d (b ≫ u) (by rw [Category.assoc, hu, hb]) :=
  comp_valueAt ε b hb u hu

theorem valho {Y : C} {y : Y ⟶ J} [IsFib y] {ε : Fp e g ⟶ Y}
    (over : ε ≫ y = Fp.fst e g ≫ e) {b b' : T ⟶ E}
    (hb : b ≫ e = d) (hb' : b' ≫ e = d) (h : Ho e b b') :
    Ho y (valueAt ε d b hb) (valueAt ε d b' hb') := by
  obtain ⟨c⟩ := h.cell
  exact ((Cell.pull (Fp.isPullback e g) (by simp) (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _)
    (c.res (Fp.fst d g) rfl rfl)).push (isOver_slice e over) rfl rfl).ho

/-- Replace the transpose by a fibration, retaining an ordinary exponential. -/
theorem replace {ε : Fp e g ⟶ B} (hε : IsSliceExponential e g (p ≫ g) ε)
    {φ : Fp a g ⟶ A} (hφ : IsSliceExponential a g g φ) :
    ∃ (Q : C) (q : Q ⟶ S) (_ : IsFib q) (η : Fp (q ≫ a) g ⟶ B),
      IsSliceExponential (q ≫ a) g (p ≫ g) η ∧
      Ho g (valueAt φ (q ≫ a) q rfl) (η ≫ p) := by
  obtain ⟨r, hr, kr⟩ := hφ.exists_lam e (ε ≫ p) (by rw [Category.assoc, hε.over])
  obtain ⟨Q, w, q, hw, hq, hwr⟩ := exists_factorization r
  have hw' : w ≫ q ≫ a = e := by rw [← Category.assoc, hwr, hr]
  obtain ⟨u, hu, kwu⟩ := exists_extension (p := e) w (q ≫ a) (𝟙 E) (by simp [hw'])
  have kuw : Ho (q ≫ a) (u ≫ w) (𝟙 Q) := by
    refine exists_path_of_weq w (by simp only [Category.assoc, hw', hu, Category.id_comp]) ?_
    have k := kwu.post (p' := q ≫ a) w (𝟙 J) (by simp [hw'])
    simpa using k
  let η := valueAt ε (q ≫ a) u hu
  have hη : η ≫ p ≫ g = Fp.fst (q ≫ a) g ≫ q ≫ a := by
    simp only [η, valueAt, Category.assoc, hε.over, Fp.lift_fst_assoc, hu]
  refine ⟨Q, q, hq, η, ⟨hη, ?_, ?_⟩, ?_⟩
  · intro T d hd x hx
    obtain ⟨b, hb, k⟩ := hε.exists_lam d x hx
    refine ⟨b ≫ w, by rw [Category.assoc, hw', hb], ?_⟩
    unfold η
    rw [valrestrict]
    refine (valho hε.over _ hb ?_).trans k
    simpa using kwu.pre b
  · intro T d hd b b' hb hb' k
    unfold η at k
    rw [valrestrict, valrestrict] at k
    have h := (hε.ext d _ _ _ _ k).post (p' := q ≫ a) w (𝟙 J) (by simp [hw'])
    have k₁ := kuw.pre b
    have k₂ := kuw.pre b'
    simp only [Category.assoc, Category.comp_id] at h k₁ k₂
    exact k₁.symm.trans (h.trans k₂)
  · have k := kr.pre (Fp.lift (Fp.fst (q ≫ a) g ≫ u) (Fp.snd (q ≫ a) g)
      (by rw [Category.assoc, hu, Fp.w] : _ = _ ≫ g) (a := e))
    rw [comp_valueAt φ u hu r hr, ← Category.assoc] at k
    refine (valho hφ.over rfl _ ?_).trans k
    have m := kuw.symm.post (p' := a) q (𝟙 J) (by simp)
    simpa only [Category.id_comp, Category.assoc, hwr] using m

section
variable {Q : C} {q : Q ⟶ S} [IsFib q] {η : Fp (q ≫ a) g ⟶ B} {φ : Fp a g ⟶ A}
    {i : J ⟶ S} (hi : i ≫ a = 𝟙 J) (ki : Ho g (valueAt φ (𝟙 J) i hi) (Fp.snd (𝟙 J) g))
    (hη : IsSliceExponential (q ≫ a) g (p ≫ g) η) (hφ : IsSliceExponential a g g φ)
    (kq : Ho g (valueAt φ (q ≫ a) q rfl) (η ≫ p))

omit [IsFib a] in
include ki in
theorem identityAt (d : T ⟶ J) :
    Ho g (valueAt φ d (d ≫ i) (by simp [hi])) (Fp.snd d g) := by
  have m := ki.pre (Fp.lift (a := 𝟙 J) (Fp.fst d g ≫ d) (Fp.snd d g)
    (by rw [Category.comp_id, Fp.w]))
  rw [comp_valueAt φ d (Category.comp_id _) i hi, Fp.lift_snd] at m
  exact m

omit [IsFib p] [IsFib a] [IsFib q] in
include kq in
theorem compare (b : T ⟶ Q) (hb : b ≫ q ≫ a = d) :
    Ho g (valueAt φ d (b ≫ q) (by rw [Category.assoc, hb])) (valueAt η d b hb ≫ p) := by
  have m := kq.pre (Fp.lift (a := q ≫ a) (Fp.fst d g ≫ b) (Fp.snd d g)
    (by rw [Category.assoc, hb, Fp.w]))
  rw [comp_valueAt φ b hb q rfl, ← Category.assoc] at m
  exact m

include ki hη hφ kq in
/-- Precomposing a section with an endomorphism gives a local splitting. -/
theorem fibrePath [IsFib d] {x : Fp d g ⟶ B} (hx : x ≫ p = Fp.snd d g)
    {b b' : T ⟶ Q} (hb : b ≫ q = d ≫ i) (hb' : b' ≫ q = d ≫ i)
    (k : Ho (p ≫ g) (valueAt η d b
      (by rw [← Category.assoc, hb, Category.assoc, hi, Category.comp_id])) x)
    (c : Ho (q ≫ a) b b') : Ho q b b' := by
  let t := Fp.fst d a
  let u := Fp.snd d a
  let D := t ≫ d
  have hu : u ≫ a = D := (Fp.w d a).symm
  let z := valueAt φ D u hu
  have hz : z ≫ g = Fp.fst D g ≫ D := by
    simp only [z, valueAt, Category.assoc, hφ.over, Fp.lift_fst_assoc, hu]
  let m := Fp.lift (a := d) (p := g) (Fp.fst D g ≫ t) z (by rw [Category.assoc, hz])
  obtain ⟨s, hs, ks⟩ := hη.exists_lam D (m ≫ x)
    (by rw [Category.assoc, ← Category.assoc x, hx, ← Category.assoc]; unfold m
        rw [Fp.lift_snd, hz])
  have split : Ho a (s ≫ q) u := by
    refine hφ.ext D _ _ (by rw [Category.assoc, hs]) hu ((compare kq s hs).trans ?_)
    have h := ks.post (p' := g) p (𝟙 J) (by simp)
    rw [Category.assoc m, hx] at h
    simpa only [m, Fp.lift_snd] using h
  let l := Fp.lift (a := d) (p := a) (𝟙 T) (d ≫ i) (by simp [hi])
  have hl : l ≫ D = d := by simp [D, t, l]
  refine correct hb hb' c (Fp.isPullback d a).flip l (by simp [l]) s split ?_
  refine hη.ext d _ _ _ (by rw [Category.assoc, hs, hl]) (k.trans (Ho.symm ?_))
  let L := Fp.lift (a := D) (Fp.fst d g ≫ l) (Fp.snd d g)
    (by rw [Category.assoc, hl, Fp.w])
  have kv := ks.pre L
  unfold L at kv
  rw [comp_valueAt η l hl s hs, ← Category.assoc] at kv
  refine kv.trans ?_
  have hL : Ho g (L ≫ m ≫ Fp.snd d g) ((𝟙 (Fp d g)) ≫ Fp.snd d g) := by
    unfold m
    rw [Fp.lift_snd, Category.id_comp]
    unfold L z
    rw [comp_valueAt φ l hl u hu]
    have lu : l ≫ u = d ≫ i := by simp [l, u]
    simpa only [lu] using identityAt hi ki d
  rw [← Category.assoc] at hL
  obtain ⟨cl⟩ := hL.cell
  have cc := Cell.pull (Fp.isPullback d g).flip
    (show (L ≫ m) ≫ Fp.fst d g = (𝟙 _) ≫ Fp.fst d g by simp [m, L, t, l])
    rfl rfl cl
  have ov : IsOver (Fp.fst d g) (p ≫ g) x := ⟨d, by rw [← Category.assoc, hx, Fp.w]⟩
  exact (cc.push ov rfl (Category.id_comp x)).ho

include ki hη hφ kq in
/-- Taking the fibre over the identity gives a dependent product. -/
theorem fibrePi :
    ∃ ε : Fp (Fp.fst i q) g ⟶ B, IsPi (Fp.fst i q) g p ε := by
  let h := Fp.fst i q
  let j := Fp.snd i q
  have hj : j ≫ q = h ≫ i := (Fp.w i q).symm
  have hj' : j ≫ q ≫ a = h := by rw [← Category.assoc, hj, Category.assoc, hi, Category.comp_id]
  have hh : Ho g (valueAt η h j hj' ≫ p) (Fp.snd h g) := by
    refine (compare kq j hj').symm.trans ?_
    simpa only [hj] using identityAt hi ki h
  obtain ⟨c⟩ := hh.cell
  obtain ⟨ε, hε, kε, -⟩ := Cell.exists_lift_path p (valueAt η h j hj') rfl c
  have value {V : C} (d : V ⟶ J) (u : V ⟶ Fp i q) (hu : u ≫ h = d) :
      Ho (p ≫ g) (valueAt η d (u ≫ j) (by rw [Category.assoc, hj', hu])) (valueAt ε d u hu) := by
    rw [← valrestrict η u hu j hj']
    exact kε.ho.pre _
  refine ⟨ε, isPi_of_fibrations hε ?_ ?_⟩
  · intro T d hd x hx
    obtain ⟨b, hb, k⟩ := hη.exists_lam d x (by rw [← Category.assoc, hx, Fp.w])
    have hb' : (b ≫ q) ≫ a = d := by rw [Category.assoc, hb]
    have m := k.post (p' := g) p (𝟙 J) (by simp)
    rw [hx] at m
    have hh' := hφ.ext d (b ≫ q) (d ≫ i) hb' (by simp [hi])
      ((compare kq b hb).trans (m.trans (identityAt hi ki d).symm))
    obtain ⟨z⟩ := hh'.cell
    obtain ⟨b', hb'', l, -⟩ := Cell.exists_lift_path q b rfl z
    let u := Fp.lift (a := i) (p := q) d b' hb''.symm
    have hu : u ≫ h = d := by simp [u, h]
    refine ⟨u, hu, overSections (by simp [valueAt, hε, h]) hx ((value d u hu).symm.trans ?_)⟩
    refine (valho hη.over _ hb ?_).trans k
    simpa only [u, j, Fp.lift_snd] using l.ho.symm
  · intro T d hd u v hu hv l
    have hu' : (u ≫ j) ≫ q = d ≫ i := by rw [Category.assoc, hj, ← Category.assoc, hu]
    have hv' : (v ≫ j) ≫ q = d ≫ i := by rw [Category.assoc, hj, ← Category.assoc, hv]
    obtain ⟨k⟩ := l.cell
    have m := (value d u hu).trans (((k.weaken g).ho).trans (value d v hv).symm)
    have c := hη.ext d _ _ _ _ m
    have f := fibrePath hi ki hη hφ kq (x := valueAt ε d u hu)
      (by simp [valueAt, hε]) hu' hv' (value d u hu) c
    obtain ⟨z⟩ := f.cell
    exact (Cell.pull (Fp.isPullback i q).flip (hu.trans hv.symm) rfl rfl z).ho
end

/-- Only the two exponentials B^A and A^A over J are used. -/
theorem ofTwo {ε : Fp e g ⟶ B} (hε : IsSliceExponential e g (p ≫ g) ε)
    {φ : Fp a g ⟶ A} (hφ : IsSliceExponential a g g φ) :
    ∃ (H : C) (h : H ⟶ J) (_ : IsFib h) (ev : Fp h g ⟶ B), IsPi h g p ev := by
  obtain ⟨i, hi, ki⟩ := hφ.exists_lam (𝟙 J) (Fp.snd (𝟙 J) g) (Fp.w _ _).symm
  obtain ⟨Q, q, hq, η, hη, kq⟩ := replace hε hφ
  obtain ⟨ev, h⟩ := fibrePi hi ki hη hφ kq
  exact ⟨_, _, inferInstance, ev, h⟩
end Sections

theorem HasSliceExponentials.hasPi (h : HasSliceExponentials C) : HasPi C := by
  intro B A J p g hp hg
  obtain ⟨E, e, he, ε, hε⟩ := h g (p ≫ g)
  obtain ⟨S, a, ha, φ, hφ⟩ := h g g
  exact Sections.ofTwo hε hφ

theorem slices_iff_pi : HasSliceExponentials C ↔ HasPi C :=
  ⟨HasSliceExponentials.hasPi, HasPi.hasSliceExponentials⟩

section
variable {E X I J : C} {e : E ⟶ J} [IsFib e] {g : I ⟶ J} [IsFib g]
  {f : X ⟶ I} [IsFib f] {ε : Fp e g ⟶ X}

/-- Every ordinary Pi-type is strong under the hypothesis on the slices. -/
theorem IsPi.strong_of_slices (hC : HasSliceExponentials C) (hε : IsPi e g f ε) :
    IsStrongPi e g f ε :=
  hε.isStrongPi hC.hasPi

/-- The action on 2-cells is bijective for every test map, with no fibration
assumption on the test map. -/
theorem IsPi.bijective_of_slices (hC : HasSliceExponentials C) (hε : IsPi e g f ε)
    {T : C} {d : T ⟶ J} {b b' : T ⟶ E} (h : b ≫ e = d) (h' : b' ≫ e = d) :
    Function.Bijective (valueCell ε hε.over h h') :=
  hε.valueCell_bijective hC.hasPi h h'
end

/-- The equivalence for the choice-independent predicates in Challenge.lean. -/
theorem ordinarySlices_iff_ordinaryPi : HasOrdinarySliceExponentials C ↔ HasOrdinaryPi C :=
  ⟨fun h => HasPi.hasOrdinaryPi (HasSliceExponentials.hasPi (hasOrdinarySliceExponentials_iff.1 h)),
   HasOrdinaryPi.hasOrdinarySliceExponentials⟩

/-- Corollary D, using only the assumption on the slices. -/
theorem IsExponential.fibration_of_slices (hC : HasOrdinarySliceExponentials C) {E X Y Z P : C}
    {ε : E ⊗ X ⟶ Y} (hε : IsExponential ε) {p : Z ⟶ Y} (hp : PathCategory.Fib p) {a : P ⟶ E ⊗ X}
    {b : P ⟶ Z} (sq : IsPullback a b ε p) (A : PiCandidate a (fst E X)) (hA : A.IsOrdinary) :
    IsStrongExponential
      (A.isPullback.lift (fst A.E X) (A.e ▷ X) (whiskerRight_fst _ _).symm ≫ A.ε ≫ b) :=
  hε.isStrongExponential_of_fibration (ordinarySlices_iff_ordinaryPi.1 hC) hp sq A hA

/-- **Two exponentials are enough**, for any pullbacks.  Here `P` is `A ×_J B` and `P'` is
`A ×_J A`, so that `S` and `S'` are the exponentials `B^A` and `A^A` over `J`. -/
theorem exists_isOrdinary_of_two {A B J P P' : C} {p : B ⟶ A} {g : A ⟶ J}
    (hp : PathCategory.Fib p) (hg : PathCategory.Fib g) {a : P ⟶ A} {b : P ⟶ B}
    (sq : IsPullback a b g (p ≫ g)) {a' b' : P' ⟶ A} (sq' : IsPullback a' b' g g)
    (S : PiCandidate a g) (hS : S.IsOrdinary) (S' : PiCandidate a' g) (hS' : S'.IsOrdinary) :
    ∃ D : PiCandidate p g, D.IsOrdinary := by
  have : IsFib p := ⟨hp⟩
  have : IsFib g := ⟨hg⟩
  have : IsFib a := ⟨PathCategory.fib_pullback sq IsFib.out⟩
  have : IsFib a' := ⟨PathCategory.fib_pullback sq' hg⟩
  obtain ⟨_, h⟩ := hS.isPi.isSliceExponential_of_constant sq.flip
  obtain ⟨_, h'⟩ := hS'.isPi.isSliceExponential_of_constant sq'.flip
  obtain ⟨_, _, _, _, hD⟩ := Sections.ofTwo h h'
  exact hD.exists_isOrdinary

end PathCategories
