# The RRRLL ant from every finite start

**Project direction and maintenance: Josh Miller · Wander** | [Mathematical argument](PROOF.md) | [Lean statements](Challenge.lean) | [Verification](#verification)

Take a Langton ant on the square grid whose sites tell it to turn right three times, then left twice, and so on forever. Each site keeps its own place in that cycle. Change as many sites as you like, as long as it is finitely many, and put the ant anywhere, facing any way. This project proves in Lean 4 that **the ant still spreads only logarithmically**: the greatest distance it has reached by time T is of order log T.

So from a finite start this ant never builds a highway, and never spreads like √T or any other power of T. That no finite start is an exception cannot be settled by running examples.

The lower half holds much more widely. **Every ant of this kind whose rule has both a left and a right turn gets at least logarithmically far, from every start**, finite or not. That is proved here for all such rules at once, with explicit constants.

Finiteness matters for the upper half. From one explicit start with infinitely many changed sites, the same ant runs away along a diagonal at constant speed. That is proved here too.

This extends [rrrll-logarithmic-growth](https://github.com/josh150/rrrll-logarithmic-growth) ([PALOMAR-2026-12-20-000166](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000166)), which proves logarithmic growth from the blank grid only. Its proof files are reused here unchanged.

## The model

A site is (x, y), with east and south positive. Every site holds a phase 0, 1, 2, 3 or 4. In one move the ant reads the phase of its site, turns right at 0, 1 or 2 and left at 3 or 4, adds one to that phase (4 goes back to 0), and steps one site forward. A **finite start** has finitely many sites that are not at phase 0. The definitions are in [Model.lean](Model.lean).

Distance is the larger of the two coordinate differences, measured from the ant's starting site. Write

- **M(T)** for the greatest distance at the times 0, …, T (`farthest`);
- **N(R, T)** for the number of times t < T at which the ant is within distance R (`timeWithin`).

**A small example.** On the blank grid, facing north, the first four moves go around a unit square: (1,0), (1,1), (0,1), (0,0). So M(4) = 1 and N(0, 4) = 1. [Examples.lean](Examples.lean) checks this in Lean.

## What is proved

Logarithms are natural. The constants C and R depend on the start, and the proofs do not give a formula for them.

| Lean | Statement |
|---|---|
| `RRRLL.upper` | From every finite start there is a C with M(T) ≤ log T / log(50/49) + C for all T ≥ 1. |
| `RRRLL.lower` | From **every** start, finite or not, and for every c < 1/log(28/3): M(T) ≥ c log T for all large T. |
| `RRRLL.order` | From every finite start, M(T) = Θ(log T). |
| `RRRLL.below_powers` | From every finite start, M(T)/T^ε → 0 for every ε > 0. |
| `RRRLL.no_highway` | From a finite start, if from some time on the ant is always displaced by v after P more moves, then v = 0. |
| `RRRLL.mostly_near` | From a finite start, for every ε > 0 there are R and C with N(R, T) ≥ (1 − ε)T − C for all T. |
| `RRRLL.some_site_forever` | From every finite start, there is a site that the ant visits at arbitrarily late times. |
| `RRRLL.infinite_escape` | There is a start with infinitely many sites off phase 0 from which the ant is at (x₀ − j, y₀ − j) after 2j moves, for every j. Here (x₀, y₀) is its starting site. |

The start in `infinite_escape` has phase 3 on the diagonal sites (−k, −k), k ≥ 0, and phase 0 elsewhere, with the ant at the origin facing north. It is `diagonal` in [Growth.lean](Growth.lean).

### The lower bound for every rule

A rule is a cyclic word W of n letters L and R, such as RRRLL. The model is the same, with phases 0, …, n − 1. Let p be the fraction of the letters that are L, q = 1 − p and λ = √(1 + 2/(pq)). Here distance is **Manhattan distance**, the sum of the two coordinate differences, and M₁(T) is the greatest one at the times 0, …, T. The definitions are in [Model.lean](Model.lean), in the namespace `WordAnt`.

| Lean | Statement, for every word with both letters and **every** start |
|---|---|
| `WordAnt.time_bound` | T ≤ K (M₁(T) + 1) λ^M₁(T) for every T. K = A (2npq + 2) λ(λ + 1) / ((λ − 1)² min(p, q)), with A = max(1, (2 − p)/(qλ), (2 − q)/(pλ)). |
| `WordAnt.eventually_M1` | For every c < 1/log λ: M₁(T) ≥ c log T for all large T. |

For the two-color ant RL, λ = 3 and K = 18. So if that ant has stayed within Manhattan distance R of its start for T moves, then T ≤ 18 (R + 1) 3^R, whatever the colors were at the start. For RRRLL, λ² = 28/3 and K is about 36.97. Both letters are needed: with only one letter the ant goes around a unit square forever (`one_letter` in [word/WordLower.lean](word/WordLower.lean), which is not one of the ten targets).

### How loose are the constants?

The upper coefficient 1/log(50/49) is about 49.5 and the lower one, 1/log(28/3), about 0.45. Neither is claimed to be sharp. [scripts/simulate.py](scripts/simulate.py) measures M(T) for four starts. This is an illustration, not part of the proof.

| Start | T = 10³ | 10⁴ | 10⁵ | 10⁶ |
|---|---|---|---|---|
| blank grid | 5 | 8 | 11 | 14 |
| one changed site, near the ant | 5 | 8 | 11 | 14 |
| random phases on a 21 × 21 square | 12 | 15 | 17 | 20 |
| the infinite diagonal | 500 | 5000 | 50000 | 500000 |

### What is not proved

- Any formula for C or R in terms of the start.
- That M(T)/log T has a limit, or what it would be.
- Which sites the ant returns to forever, or how often. `some_site_forever` says only that there is one. The registered blank-grid proof has a stronger statement of this kind: the ant spends at least 2% of its time, less three moves, beside its first unit square.
- An upper bound for any other rule. For many rules there is none of this kind: the two-color ant, for one, is known to build a highway from the blank grid.

## Why it is true

The ant moves around unit squares, which we call faces: a right turn stays at the same face and a left turn crosses to another. The blank-grid proof shows that crossing back and forth needs preparation, which takes time closer to home. As a result, any set of faces away from home gets at most 49/50 of the time spent in that set and its neighbors, plus a constant.

1. **From any board.** That estimate uses one parity rule at each face. If finitely many sites are changed, the rule can fail at the start only near them. Outside a large enough ball the estimate still holds, with a constant that also counts the changed sites.
2. **Layer by layer.** So the time at distance c + r or more, out of T moves, is at most (49/50)^r T + K.
3. **Far out takes time far out.** The ant moves one site at a time. To reach distance D it must spend about D − (c + r) moves beyond c + r. Take r near log T / log(50/49), so that (49/50)^r T ≤ 1. Then D ≤ r + a constant.
4. **Any position and heading.** The face argument needs the ant to arrive at a site vertically when x + y is even and horizontally when it is odd. If a start breaks this, moving the whole picture one site east repairs it.

The lower bound counts how often the ant can cross between neighboring diagonals. [PROOF.md](PROOF.md) has the argument with a guide to the files.

## Prior work

**RRRLL from the blank grid.** Tim McNamara's [slow-grower study](https://github.com/timclicks/turmite-autoresearch/blob/7ee107391a15b6ab7bdd7b28ebbfd3288c4457c0/experiments/active/2026-11-survivor-slow-growers/README.md#L92-L125) (November 2026) measured the slow growth. [slow-ants](https://github.com/rayhandestian/slow-ants/tree/362ea7e0e731ffb04584599e8aca2f2d5facdd85) by rayhandestian (November 2026) gives a heuristic for it, with the corner picture and a parity argument; its passage to the infinite grid is assumed. The first proof of an upper bound that we know of is the registered one that this project extends.

**The parity rule.** The face charge used here is in [Hao Ke's Theorem 6.1](https://doi.org/10.5281/zenodo.23844710), in the case, treated after equation (17), where the number of left turns is even. The picture of a path around cell corners goes back to [Gale, Propp, Sutherland and Troubetzkoy](https://arxiv.org/abs/math/9501233), who credit the key idea to Bernd Rümmler.

**The lower bound is not new in kind.** That an ant with both turns leaves every finite region is the theorem Gale and coauthors credit to Bunimovich and Troubetzkoy; see also [Gajardo, Lutfalla and Rao](https://doi.org/10.1007/s11047-025-10018-9), Section 2. For the two-color ant, exponential bounds on the time in a square are in [Hao Ke's escape clock](https://doi.org/10.5281/zenodo.23844652) and [imfinn's Lean proof](https://github.com/imfinn/langton-two-black/tree/09b7576aaf16819cc0595cb70ded8d3bd8789a4c). For every cyclic word with both letters, a logarithmic lower bound already follows from Josh Miller's earlier [separated clocks](https://github.com/josh150/langton-separated-clocks), which has the same base √(28/3) for RRRLL. The proof here is a direct count. What it adds to those clocks is the bound in Manhattan distance, with coefficient 1/log λ in place of the 1/(2 log λ) that they give in the larger coordinate, and an explicit K. For the two-color ant, imfinn's bound is better than ours in the larger coordinate: its coefficient is about 0.87, and ours is about 0.46.

**Other ants from finite starts.** For the two-color ant, Benjamin Gundersen's [Langton's ant need not build a highway](https://github.com/404RubberDuck/langton-ant/tree/01ecfa1) (December 2026) gives by its README a finite start from which the ant spirals outward forever. By `below_powers`, no finite start does the like for RRRLL with a spiral that spreads like a power of T.

**Welsh's open question for LLLRR.** LLLRR is the mirror image of RRRLL, so everything proved here holds for it too, by swapping left and right. That reflection is not in the Lean. The two general lower bounds cover LLLRR directly. Liam Welsh's [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/blob/dcfc3e6f136b/OPEN_PROBLEMS.md) (question OP-01, as of 21 December 2026) asks which short rules build a highway from the blank grid, and lists LLLRR as undecided. The registered blank-grid proof already implies that it does not, and `no_highway` extends this to every finite start. Welsh's [return-excursion study](https://github.com/lcww1/turmite-lean/tree/ab58e739d766bbda5ca7f40041e936fc698af038/studies/return-excursions) says that, from any finite seed, having no such repeat is equivalent to three other properties. One is that trips back to their own starting site get arbitrarily wide at arbitrarily late times, which is question OP-08. Taken together the two results would settle OP-08 for LLLRR. We read only that study's README and have not checked its Lean. The same lists contain LLRRL, LRRLL, LRRRL and LLRRR from the blank grid. These start every site at another phase of the cycle, or its mirror image, so they are not finite starts in our sense and are not covered by the upper bound.

A search of the web and of the repositories above through 24 December 2026 found no earlier proof of an upper bound from every finite start, for this or any other rule whose growth is logarithmic. The search was not exhaustive, and no claim of priority is made.

## Verification

With [Lean 4.37.0](lean-toolchain) and Lake, run from the repository root:

```sh
lake exe cache get
sh replay.sh
```

The [replay](replay.sh) builds everything, prints the axioms of the ten theorems, checks every proof file with `leanchecker`, and compares 300 moves from each of four starts with an independent Python simulation. The theorems use only `propext`, `Classical.choice` and `Quot.sound`. Only [Challenge.lean](Challenge.lean) contains `sorry`: it states the ten theorems without proof, for comparison with [Solution.lean](Solution.lean). [verification](verification/README.md) says what was run on which files, with logs, and what has not been done.

## Credit

Josh Miller created Wander, directed this work and is responsible for it. AI systems wrote the mathematics, the Lean and the text. Codex wrote the blank-grid proof in [blank](blank), first gave the lower bound for every word, and found that a prepared diagonal makes the ant run away. Claude (Anthropic) wrote the window estimate in [window](window), the Lean proof of the lower bound in [word](word), and, on 24 December 2026, the finite-start theorems and this package. No person has independently reviewed the mathematics.

The project's own materials are under the [MIT License](LICENSE). See [NOTICE](NOTICE) for its scope.
