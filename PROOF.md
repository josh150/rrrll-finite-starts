# The argument

This account proves the step from time to distance and its consequences in full. The estimate from any board is new here too, and is given in outline, as is the lower bound. Their full proofs are in the Lean. The Lean names are given at each step. Logarithms are natural, and ‖·‖ is the larger coordinate in absolute value.

## Faces

A *face* is a unit square, named by its northwest corner. The ant's face is the one on its right. A right turn leads to the next corner of the same face. A left turn crosses at the present site to the diagonally opposite face. So each site joins two faces, and these two are *neighbors*. The faces the ant can use form a square grid under diagonal steps, and ‖f‖ is the number of such steps from face (0,0).

This needs the ant to arrive at sites with x + y even along a north–south edge, and at the others along an east–west edge. Call this the *arrival rule* (`Window.PoseOK`). A move keeps it.

A site is *marked* when its phase is 4, one move before its cycle starts again. A move changes the marks at a site exactly when it is a left turn, which is also when the ant's face changes. So for each face f the number

    (marked corners of f) + (1 if the ant is at f)

keeps its parity. From the blank grid it is odd only at the starting face.

## What the blank-grid proof gives

Let S be a set of faces without the starting face, and S⁺ the set S with all its neighbors. In the first T moves,

    time in S ≤ (49/50) · (time in S⁺) + 3.

The files in [blank](blank) prove the estimate per crossing behind this, and `faceSet_bound` in [window/WindowBlank.lean](window/WindowBlank.lean) puts it in this form.

The idea is that an ant that crosses at a site, goes around the next face and comes back has used up the site's cycle, and must read it three times at right turns before it can cross there again. Shortening the path at such returns, a finite search bounds how long the ant can stay in S per crossing. That search has depth at most 29 and is checked by Lean's kernel. The number of crossings is at most 2/5 of the reads, since each site turns left twice in five. The [registered project](https://github.com/josh150/rrrll-logarithmic-growth/blob/main/PROOF.md) explains this in detail.

## The estimate from any board

[window/WindowLocal.lean](window/WindowLocal.lean) and [window/Window.lean](window/Window.lean) run the same argument from any state that meets the arrival rule (`faceSet_window`). Two things change.

- The parity count above must be even at the start at every face of S. Call a face where it is odd an *off face*. S has to avoid the off faces.
- A site that starts in the middle of its cycle may give its left turns early. This costs a bounded amount for each such site that touches S. The stay in progress at the start costs a constant.

In n moves, with κ the number of sites read that did not start at phase 0,

    time in S ≤ (49/50) · (time in S⁺) + (49/100) · 6κ + 7.

**Layers** (`layer_window`). Suppose every off face has ‖f‖ ≤ c. Let S be the faces with ‖f‖ ≥ c + r + 1. Then S⁺ lies in the faces with ‖f‖ ≥ c + r. By induction on r, using 50 · 7 = 350 and 50 · (49/100) · 6 = 147,

    time at ‖f‖ ≥ c + r, in n moves  ≤  (49/50)^r n + 147κ + 350.

**Finite starts** (`layer_finite`). If finitely many sites are off phase 0, then κ is at most their number. A face with no marked corner that is not the ant's face is not off, so all off faces lie in some ball. The estimate holds with a c that depends on the start only.

## The model used in the statements

[Model.lean](Model.lean) has two models: the RRRLL ant, with any site, heading and phases, and the same ant for a general word (`WordAnt`), in which the two general lower bounds are stated directly. [Bridge.lean](Bridge.lean) connects the first to the model of [window](window) and to the general one with the word RRRLL.

If a start breaks the arrival rule, move the whole picture one site east. This changes the parity of x + y and not the heading, so the moved start meets the rule (`exists_pose`). The moved walk is the walk moved (`Rel.run`), and distances from the starting site do not change.

## From time to distance

Measure from the starting site x₀ and write d(t) for the ant's distance at time t. A face and its corners differ by at most one in each coordinate, and x₀ is a fixed distance from the origin. So with a new c and a constant K, still set by the start (`beyond_le`),

    #{t < n : d(t) ≥ c + r} ≤ (49/50)^r n + K    for all r, n ≥ 0.        (1)

**Lemma** (`le_beyond`). For every a and T, the greatest distance satisfies M(T) ≤ a + #{t < T : d(t) ≥ a}.

*Proof.* Let d(t) = D > a with t ≤ T. One move changes d by at most 1 and d(0) = 0, so t ≥ D. For i = 1, …, D − a we have d(t − i) ≥ D − i ≥ a. These are D − a different times before T. ∎

**Upper bound** (`upper`). Let T ≥ 1 and r = ⌈log T / log(50/49)⌉. Then (49/50)^r T ≤ 1. The lemma with a = c + r, and (1) with n = T, give

    M(T) ≤ c + r + 1 + K ≤ log T / log(50/49) + c + K + 2.

**Time near the start** (`mostly_near`). Given ε > 0, choose r with (49/50)^r < ε. By (1), all but εT + K of the first T times have d(t) ≤ c + r.

**No highway** (`no_highway`). If the ant is displaced by v ≠ 0 after every P moves from time N on, then at time N + kP its distance is at least k less a constant. So M grows at least linearly, against the upper bound. If P = 0 the assumption itself says v = 0.

**A site visited forever** (`some_site_forever`). By `mostly_near` with ε = 1/2, the ant is within some distance R of its start at infinitely many times. There are finitely many sites that near, so one of them is visited infinitely often.

## The lower bound

This part, in [word](word), holds for every start and every cyclic word with both letters. Let n be the length of the word, p the fraction of left turns, q = 1 − p and λ² = 1 + 2/(pq).

Sort the sites into *levels* by x + y, counted from the starting site. Each move changes the level by one. A visit *goes through* its level when it arrives from one side and leaves to the other. Whether this takes a left or a right turn depends on whether the ant arrives vertically or horizontally, and that depends only on the parity of the level and the start. So on alternate levels the visits that go through make up at least a share p and a share q, less a bounded error at each site.

Each move across the gap between two levels has one end at each. Counting the ends on both sides gives, for neighboring levels i and j,

    through(i) + through(j) ≤ 2 · visits(j) + 2.

So the visits on one level are at most a fixed multiple of those on the next one toward the outside, plus an error. The multiples for two consecutive levels have product λ². If the ant has stayed within Manhattan distance R, there are no visits beyond level R, and each level has at most R + 1 sites within reach. Adding up from the outside in,

    T ≤ K (R + 1) λ^R,

with K set by the word (`WordAnt.time_bound`). So R is at least c log T for every c < 1/log λ and all large T (`WordAnt.eventually_M1`). The larger coordinate difference is at least half the Manhattan distance. For RRRLL, p = 2/5 and λ² = 28/3, which gives every constant below 1/(2 log λ) = 1/log(28/3) (`lower`).

## An infinite start from which the ant runs away

Put phase 3 on the sites (−k, −k) for k ≥ 0 and phase 0 elsewhere, with the ant at the origin facing north (`diagonal`). It reads 3, turns left and goes west to (−1, 0). There it reads 0, turns right and goes north to (−1, −1), again facing north. The sites ahead, with both coordinates at most −1, have not been touched, so this repeats (`diagonal_run`). After 2j moves the ant is at (−j, −j).
