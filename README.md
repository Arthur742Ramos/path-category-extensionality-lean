# Extensionality for homotopy function spaces in path categories

Suppose that functions with homotopic values are always homotopic. Does every homotopy between the
values then come from a homotopy between the functions?

This repository answers the question for path categories, in Lean 4 with Mathlib. The answer depends
on where the function spaces are given.

| What the path category C has | Does every homotopy between values come from one between functions? | Theorem |
| --- | --- | --- |
| An ordinary function space for any two objects of C | Not always: there is a counterexample | A |
| An ordinary function space for any two objects of each slice of C | Always | B, part 1 |

So the function spaces of C are not enough, and those of all its slices are. The second result has a
version for dependent functions (Theorem B, part 2). The two assumptions are equivalent: the function
spaces of all slices already give all dependent ones (Theorem B, part 3). Two more things follow: evaluation is an equivalence of groupoids (Corollary E), and a construction of
function spaces by van den Berg and Moerdijk works (Corollary D).

## The setting

Path categories are due to [van den Berg and Moerdijk](https://arxiv.org/abs/1603.02456). They are
categories with fibrations and weak equivalences in which every object has a path object, and they
model type theory whose computation rules hold only up to a path.

[Den Besten](https://arxiv.org/abs/2010.14313) compares three kinds of function space in a path
category (Definition 4.4), and in the same way three kinds of Pi-type (Definition 4.5).

| Kind | What it asks, for every test object |
| --- | --- |
| weak | every family of values comes from a function, up to homotopy |
| ordinary | and functions with homotopic values are homotopic |
| strong | every family of values comes from a function, and every homotopy between values comes from a homotopy between the functions, up to homotopy over the end points |

## The results

[`Challenge.lean`](Challenge.lean) states nine theorems with all their definitions, and imports
nothing but Mathlib. [`Solution.lean`](Solution.lean) proves them from the library.

**Theorem A and Corollary C** (`PathCategories.ordinary_exponentials_not_strong`). Take the small
groupoids in which loops at the same object commute and every loop has finite order. They form a path
category, with isofibrations as fibrations and equivalences as weak equivalences. In it:

* any two objects have an ordinary homotopy exponential;
* the set of natural numbers and the one-object groupoid of the roots of unity have no strong one;
* over some object, some two fibrations have no ordinary homotopy exponential;
* so some two composable fibrations have no ordinary homotopy Pi-type.

`MissingPi.lean` and `SliceExponentialsStrong.lean` name what is missing. Let G be the one-object
groupoid of the roots of unity. In the slice over G, the paths that start at the object of G and the
constant family G have no ordinary homotopy exponential
(`PathCategories.not_isSliceExponential_pathsFrom`, from `PathCategories.not_isPi_pathsFrom`).

**Theorem B, part 1** (`PathCategories.isStrong_of_sliceExponentials` and
`PathCategories.isStrongExponential_of_sliceExponentials`). Let C be a path category in which, for
every object I, any two fibrations into I have an ordinary homotopy exponential in the slice over I.
Then all these exponentials are strong, and so is every ordinary homotopy exponential of two objects
of C.

**Theorem B, part 2** (`PathCategories.isStrong_of_hasOrdinaryPi`). Let C be a path category in which
every two composable fibrations have an ordinary homotopy Pi-type. Then every ordinary homotopy
Pi-type in C is strong.

**Theorem B, part 3** (`PathCategories.hasOrdinaryPi_iff_sliceExponentials` and
`PathCategories.exists_isOrdinary_of_two_exponentials`). The hypotheses of parts 1 and 2 are
equivalent. More precisely, let B → A → J be fibrations. If the ordinary homotopy exponentials B^A and
A^A exist in the slice over J, then B has an ordinary homotopy Pi-type along A → J. That Pi-types give
exponentials in the slices is Proposition 5.4 of van den Berg and Moerdijk. The construction in the
other direction is familiar in settings with a strict or fully coherent universal property (see the
sources below). Here the universal property is about homotopy classes of maps, so a chosen path may
have the wrong value and has to be corrected.

**Corollary D** (`PathCategories.isStrongExponential_of_fibration`). Let C be as in Theorem B, part 2.
Let Y^X be an ordinary homotopy exponential and p: Z → Y a fibration. Pull p back along the
evaluation Y^X × X → Y. Then every ordinary homotopy Pi-type of this pullback along the projection
Y^X × X → Y^X is a strong homotopy exponential of X and Z. This is the construction in van den Berg
and Moerdijk, Proposition 5.5, who leave the verification to the reader. Den Besten verifies it for
weak and for strong exponentials (Proposition 5.1).

**Corollary E** (`PathCategories.evaluation_isEquivalence`). Let C be as in Theorem B, part 2, and let
Y^X be an ordinary homotopy exponential. Then evaluation is an equivalence from the groupoid of maps
T → Y^X to that of maps T × X → Y, for every object T. The Lean statement writes this out: evaluation
is essentially surjective, full and faithful, for any choice of path objects. Den Besten proves this
for strong exponentials when all strong homotopy Pi-types exist (Corollary 5.5).

**An example for Theorem B** (`PathCategories.smallGroupoids_hasOrdinaryPi`). The path category of all
small groupoids, which is the groupoid model of Hofmann and Streicher, has an ordinary homotopy
Pi-type for every two composable fibrations.

### What is not claimed

* Parts 1 and 2 of Theorem B assume *all* function spaces over all objects, or *all* Pi-types. They
  say nothing about a path category that has only some of them. Part 3 needs two exponentials for each
  Pi-type, but says only that the Pi-type is ordinary. Theorem A shows that the function spaces over the terminal
  object are not enough.
* Corollaries D and E assume all ordinary homotopy Pi-types. By part 3 of Theorem B, the function
  spaces of all slices are enough.
* Theorem B carries a theorem of Voevodsky about type theory over to path categories, where functions
  compute only up to a homotopy.
* Theorem A gives an example of the kind that den Besten was unable to provide. That the two notions
  can differ is not a claim of this repository: J. Lurie's Kerodon notes, without an example, that an
  exponential in the homotopy category of an ∞-category need not be one in the ∞-category
  ([Remark 7.7.3.8](https://kerodon.net/tag/05UN)).
* The Lean name `TorsionGroupoid` is short for the groupoids of Theorem A. Its definition asks that
  loops have finite order *and* commute.
* A search of the literature for these statements proves nothing about priority, and none is claimed.

## How the statements match the sources

* `PathCategory` states the seven axioms of den Besten's Definition 2.1 as nine properties, because
  axioms 2 and 5 are split in two. It also assumes chosen finite products (Mathlib's
  `CartesianMonoidalCategory`). Definition 2.1 only implies that they exist, by axioms 2 and 6.
* Den Besten asks that evaluation, a functor between groupoids of maps, is essentially surjective
  (weak), also essentially injective (ordinary), or essentially surjective and full (strong). The
  arrows of these groupoids are homotopies up to homotopy over the end points. The Lean definitions
  write the conditions out for maps and homotopies.
* The groupoids need a choice of path objects, and the action of evaluation on homotopies needs a
  filler. The strong forms ask for *some* choice that works, so "not strong" excludes every choice.
  `StrongChoices.lean` proves that if one choice works then every choice does
  (`PathCategories.isStrongExponential_iff`, and `PathCategories.isStrongPi_iff` for Pi-types over
  chosen pullbacks).
* Pullbacks are not chosen. A condition about `T ×_J I` is stated for every pullback.
* An exponential of X and Y in the slice over I is stated as a homotopy Pi-type along X → I of the
  constant family X ×_I Y → X (`HasOrdinarySliceExponentials`). The library also has the direct form,
  with the maps and homotopies over I written out and tested on fibrations into I only, and proves
  that the two hypotheses are equivalent (`PathCategories.hasOrdinarySliceExponentials_iff`).
* The groupoids of maps in Corollary E are not defined. The statement is about maps, homotopies, and
  homotopies over the end points. It does not mention the composition of homotopies.

## How the proofs go

**Theorem A.** The function space of X and Y has the functors from X to Y as objects. Its arrows are
the isomorphisms that differ from a chosen one by a loop of finite order. Two functors into it with
isomorphic values are isomorphic, because loops commute. For the natural numbers and the roots of
unity, a homotopy between two values is any sequence of roots of unity. If it comes from a homotopy
between functions, that is a loop of finite order N, so every member of the sequence has an order
that divides N. The orders of the members of a sequence need not have a common bound.

**Theorem B.** It is enough to find a loop of one function f whose value at each point z is a given
loop h(z).

1. For each point z there is a loop of f whose value at z is h(z). Part 2 gets it from dependent
   functions into pairs. Part 1 uses functions into pairs that don't depend on the argument. The first
   component of such a pair can then move along a loop, which adds a factor to the value. The factor
   is itself the value of a loop, and is divided out.
2. The constant function at f, as a function of z, has a loop whose value at z is the loop of step 1.
   This uses functions from a space of paths, in a slice.
3. Apply the function to z twice. The loop of step 2 becomes one loop of f, and its value at z is
   h(z), because homotopies are natural.

**Theorem B, part 3.** Composition with p: B → A gives a map B^A → A^A. The Pi-type is its fibre over the
identity of A. To see that this fibre is an ordinary Pi-type, a homotopy in B^A between two of its
points has to be moved into the fibre. Its image in A^A is a loop. Composition with a section of p
gives a map A^A → B^A, and the loop is lifted along it. The proof does not use parts 1 and 2.

**Corollary D.** A function into Z is a function into Y with a section of Z over its values. A homotopy
between functions into Z has an image in Y. The function space Y^X is strong, so this image comes from
a homotopy in Y^X. After moving along it, what is left is a homotopy over Y, and the Pi-type handles
that.

**Corollary E.** Take the Pi-type H of the homotopies between the values of two functions. A path in Y^X
gives a point of H. Two functions with a point of H between them have homotopic values, so there is
also a map from H back to the paths. Going there and back changes a path only by a loop that depends on
its start. So paths with equal values are equal.

**Corollary C** follows from the two parts of the answer. The direct proof takes two sections of the supposed Pi-type
whose values are isomorphic. The isomorphism between them gives a loop of finite order m, and then
every root of unity has an order that divides m.

## Files

| File in `PathCategoryExtensionality/` | Content |
| --- | --- |
| `Definitions.lean` | the definitions that `Challenge.lean` repeats |
| `Lifting.lean`, `Cells.lean` | lifting in path categories; homotopies up to homotopy (`Cell`) |
| `HomotopyPi.lean` | Pi-types for chosen pullbacks and path objects |
| `PiLoopAt.lean`, `PiLoops.lean`, `PiConstantLoop.lean`, `OrdinaryPiStrong.lean` | the steps of Theorem B, part 2 |
| `SliceExponentials.lean` | function spaces in the slices; fibrations are enough to test a Pi-type |
| `ExponentialLoopAt.lean`, `SliceExponentialsStrong.lean` | step 1 for the slices, and Theorem B, part 1 |
| `PiComposites.lean` | Pi-types of composite families, and Corollary D |
| `PiFaithful.lean` | homotopies with equal values are equal, and Corollary E |
| `ExponentialCorollaries.lean` | Corollaries D and E for any pullbacks and path objects |
| `OrdinarySections.lean` | Pi-types from two exponentials, and Theorem B, part 3 |
| `PiCandidates.lean` | the definitions without choices agree with those of `HomotopyPi.lean` |
| `PiExponentials.lean` | exponentials as Pi-types, and Corollary C |
| `StrongChoices.lean` | being strong does not depend on the path objects |
| `SmallGroupoids.lean` | the path category of small groupoids and its Pi-types |
| `TorsionGroupoids.lean`, `TorsionHomotopies.lean` | the path category of Theorem A |
| `WeakExponential.lean`, `AllExponentials.lean` | the function spaces of Theorem A |
| `MissingPi.lean` | a named Pi-type that the path category of Theorem A lacks |

## Building and checking

```bash
lake exe cache get              # prebuilt Mathlib
lake build                      # the library, Challenge and Solution
scripts/check-axioms.sh         # only propext, Classical.choice and Quot.sound
python3 scripts/check_submission.py     # statements, definitions and metadata agree
scripts/verify-comparator.sh    # Solution proves Challenge; needs Linux and bubblewrap
```

Lean and Mathlib are pinned to v4.37.1. The nine `sorry`s in `Challenge.lean` stand for the proofs
in `Solution.lean`. There are no others.

## Sources and credit

* M. den Besten, *On homotopy exponentials in path categories*, arXiv:2010.14313 (2020). The
  definitions, and the remark after Example 4.9 that no example of an ordinary homotopy exponential
  that is not strong was available, with the suspicion that the two notions differ.
  That paper credits the definition of strong homotopy exponentials to a suggestion of B. van den
  Berg.
* B. van den Berg and I. Moerdijk, *Exact completion of path categories and algebraic set theory,
  Part I*, arXiv:1603.02456 (2018). Path categories and their function spaces.
  Corollary D is about the construction in Proposition 5.5.
* V. Voevodsky's theorem that extensionality implies its strong form in type theory, with a proof
  cleaned up by M. Shulman and written up by P. LeFanu Lumsdaine in
  [*Strong functional extensionality from weak*](https://homotopytypetheory.org/2011/12/19/strong-funext-from-weak/)
  (2011). It is the model for Theorem B. Functions compute strictly there.
* For the construction in part 3 of Theorem B: the formula for dependent products in a locally cartesian
  closed category; E. M. Cherradi, arXiv:2509.03371, Lemma 3.2, for tribes; J. Lurie, *Kerodon*,
  [Proposition 7.7.3.19](https://kerodon.net/tag/05V1), for ∞-categories. That homotopic sections of a
  fibration are homotopic as sections is Proposition 5.7 in M. Crabb and I. James, *Fibrewise Homotopy
  Theory* (1998), for spaces.
* R. Garner, *On the strength of dependent products in the type theory of Martin-Löf*,
  arXiv:0803.4466. The strong form of extensionality, for a type theory without pairs.
* M. Hofmann and T. Streicher, *The groupoid interpretation of type theory* (1996). The groupoid
  model that Theorem A restricts, and two axioms for extensionality (section 5.3).

Except for `OrdinarySections.lean`, the Lean files were first written in
[ComputationalPathsLean](https://github.com/Arthur742Ramos/ComputationalPathsLean) (pull requests
315, 317, 319, 322, 323 and 324) and are copied from there under its MIT licence, with its
copyright notice. That repository has its own list of authors. This repository adds the statements in
terms of arbitrary pullbacks and path objects, and the port to Lean's module system.

## Authors, use of AI, and licence

Arthur Freitas Ramos, Ruy J. G. B. de Queiroz and Anjolina Grisi de Oliveira.

The definitions, proofs and documentation were written by Claude (Anthropic) working in Claude Code
under the direction of Arthur Freitas Ramos. The exception is part 3 of Theorem B: its proof and
`OrdinarySections.lean` were developed with OpenAI's Codex, used through ChatGPT, on 26 December 2026.
Claude adapted that file to this repository, and a separate Claude session followed the written proof
by hand. Separate Claude sessions compared the original forms
of Theorem A and of part 2 of Theorem B with den Besten's definitions and followed the proofs by hand. The statements in
terms of arbitrary pullbacks, `SmallGroupoids.lean`, `MissingPi.lean`, `StrongChoices.lean` and the
Lean proof of parts 1 and 3 of Theorem B and of Corollaries D and E have only been checked by Lean.
No independent human expert has reviewed the mathematics yet.

MIT licence, see [LICENSE](LICENSE). To cite this work, see [CITATION.cff](CITATION.cff).
