# Extensionality for homotopy function spaces in path categories

Suppose that functions with homotopic values are always homotopic. Does every homotopy between the
values then come from a homotopy between the functions?

This repository answers the question for path categories, in Lean 4 with Mathlib. The answer depends
on which function spaces the category has.

| What the path category has | Does every homotopy between values come from one between functions? | Theorem |
| --- | --- | --- |
| An ordinary function space for every two objects | Not always: there is a counterexample | A |
| An ordinary dependent function type for every two composable fibrations | Always | B |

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

[`Challenge.lean`](Challenge.lean) states four theorems with all their definitions, and imports
nothing but Mathlib. [`Solution.lean`](Solution.lean) proves them from the library.

**Theorem A and Corollary C** (`PathCategories.ordinary_exponentials_not_strong`). Take the small
groupoids in which loops at the same object commute and every loop has finite order. They form a path
category, with isofibrations as fibrations and equivalences as weak equivalences. In it:

* any two objects have an ordinary homotopy exponential;
* the set of natural numbers and the one-object groupoid of the roots of unity have no strong one;
* some two composable fibrations have no ordinary homotopy Pi-type.

`MissingPi.lean` names a missing Pi-type, with a direct proof (`PathCategories.not_isPi_pathsFrom`):
the product of the constant family with value the groupoid of the roots of unity, over the paths in
that groupoid that start at its object.

**Theorem B** (`PathCategories.isStrong_of_hasOrdinaryPi` and
`PathCategories.isStrongExponential_of_hasOrdinaryPi`). Let C be a path category in which every two
composable fibrations have an ordinary homotopy Pi-type. Then every ordinary homotopy Pi-type in C is
strong, and so is every ordinary homotopy exponential.

**An example for Theorem B** (`PathCategories.smallGroupoids_hasOrdinaryPi`). The path category of all
small groupoids, which is the groupoid model of Hofmann and Streicher, has an ordinary homotopy
Pi-type for every two composable fibrations.

### What is not claimed

* Theorem B assumes *all* ordinary homotopy Pi-types. It says nothing about a path category that has
  only one of them, and Theorem A shows that all ordinary exponentials are not enough.
* Theorem B carries a known theorem of type theory over to a setting where functions compute only up
  to a homotopy. It fills a gap in known work.
* The Lean name `TorsionGroupoid` is short for the groupoids of Theorem A. Its definition asks that
  loops have finite order *and* commute.
* The literature was searched for an earlier example or proof, and none was found. That is all the
  search shows.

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

## How the proofs go

**Theorem A.** The function space of X and Y has the functors from X to Y as objects. Its arrows are
the isomorphisms that differ from a chosen one by a loop of finite order. Two functors into it with
isomorphic values are isomorphic, because loops commute. For the natural numbers and the roots of
unity, a homotopy between two values is any sequence of roots of unity. If it comes from a homotopy
between functions, that is a loop of finite order N, so every member of the sequence has an order
that divides N. The orders of the members of a sequence need not have a common bound.

**Theorem B.** It is enough to find a loop of one function f whose value at each point z is a given
loop h(z).

1. For each point z there is a loop of f whose value at z is h(z). It comes from functions into pairs.
2. The constant function at f, as a function of z, has a loop whose value at z is the loop of step 1.
   This uses Pi-types over a space of paths.
3. Apply the function to z twice. The loop of step 2 becomes one loop of f, and its value at z is
   h(z), because homotopies are natural.

**Corollary C** follows from the two. The direct proof takes two sections of the supposed Pi-type
whose values are isomorphic. The isomorphism between them gives a loop of finite order m, and then
every root of unity has an order that divides m.

## Files

| File in `PathCategoryExtensionality/` | Content |
| --- | --- |
| `Definitions.lean` | the definitions that `Challenge.lean` repeats |
| `Lifting.lean`, `Cells.lean` | lifting in path categories; homotopies up to homotopy (`Cell`) |
| `HomotopyPi.lean` | Pi-types for chosen pullbacks and path objects |
| `PiLoopAt.lean`, `PiLoops.lean`, `PiConstantLoop.lean`, `OrdinaryPiStrong.lean` | the steps of Theorem B |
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

Lean and Mathlib are pinned to v4.37.1. The four `sorry`s in `Challenge.lean` stand for the proofs
in `Solution.lean`. There are no others.

## Sources and credit

* M. den Besten, *On homotopy exponentials in path categories*, arXiv:2010.14313 (2020). The
  definitions, and the remark after Example 4.9 that no example of an ordinary homotopy exponential
  that is not strong was available, with the suspicion that the two notions differ.
  That paper credits the definition of strong homotopy exponentials to a suggestion of B. van den
  Berg.
* B. van den Berg and I. Moerdijk, *Exact completion of path categories and algebraic set theory,
  Part I*, arXiv:1603.02456 (2018). Path categories and their function spaces.
* V. Voevodsky's theorem that extensionality implies its strong form in type theory, with a proof
  cleaned up by M. Shulman and written up by P. LeFanu Lumsdaine in
  [*Strong functional extensionality from weak*](https://homotopytypetheory.org/2011/12/19/strong-funext-from-weak/)
  (2011). It is the model for Theorem B. Functions compute strictly there.
* R. Garner, *On the strength of dependent products in the type theory of Martin-Löf*,
  arXiv:0803.4466. The strong form of extensionality, for a type theory without pairs.
* M. Hofmann and T. Streicher, *The groupoid interpretation of type theory* (1996). The groupoid
  model that Theorem A restricts, and two axioms for extensionality (section 5.3).

The Lean files were first written in
[ComputationalPathsLean](https://github.com/Arthur742Ramos/ComputationalPathsLean) (pull requests
315, 317, 319 and 322) and are copied from there under its MIT licence, with its
copyright notice. That repository has its own list of authors. This repository adds the statements in terms of
arbitrary pullbacks and path objects, and the port to Lean's module system.

## Authors, use of AI, and licence

Arthur Freitas Ramos, Ruy J. G. B. de Queiroz and Anjolina Grisi de Oliveira.

The definitions, proofs and documentation were written by Claude (Anthropic) working in Claude Code
under the direction of Arthur Freitas Ramos. Separate Claude sessions compared the original forms
of Theorems A and B with den Besten's definitions and followed the proofs by hand. The statements in
terms of arbitrary pullbacks, `SmallGroupoids.lean`, `MissingPi.lean` and `StrongChoices.lean` have
only been checked by Lean. No independent human expert has reviewed the
mathematics yet.

MIT licence, see [LICENSE](LICENSE). To cite this work, see [CITATION.cff](CITATION.cff).
