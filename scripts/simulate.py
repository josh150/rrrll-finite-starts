#!/usr/bin/env python3
"""An independent simulation of the RRRLL ant.

  simulate.py            greatest distance from the start for a few starts (about ten seconds)
  simulate.py --trace    the walks that scripts/Trace.lean prints, for comparison with Lean

The simulation is evidence about the definitions and an illustration. No theorem uses it.
"""
import random, sys

MOVES = [(0, -1), (1, 0), (0, 1), (-1, 0)]          # N, E, S, W; east and south positive

def walk(site, heading, phases, moves, default=lambda x, y: 0):
    """Yield site, heading and the phase about to be read, at times 0, 1, ..., moves."""
    x, y = site
    phases = dict(phases)
    for t in range(moves + 1):
        k = phases.get((x, y))
        if k is None:
            k = default(x, y)
        yield x, y, heading, k
        phases[x, y] = (k + 1) % 5
        heading = (heading + (1 if k < 3 else -1)) % 4
        x += MOVES[heading][0]
        y += MOVES[heading][1]

def patch(x, y):
    return (3 * x + 5 * y + x * y + 2 * x * x) % 5 if abs(x) <= 3 and abs(y) <= 3 else 0

def diagonal(x, y):
    return 3 if x == y and x <= 0 else 0

def trace():
    starts = [("blank", (0, 0), 0, {}, lambda x, y: 0), ("one", (5, -2), 3, {(2, 1): 3}, lambda x, y: 0),
              ("patch", (1, 0), 1, {}, patch), ("diagonal", (0, 0), 0, {}, diagonal)]
    for name, site, heading, phases, default in starts:
        print("start", name)
        for t, (x, y, h, k) in enumerate(walk(site, heading, phases, 300, default)):
            print(t, x, y, "NESW"[h], k)

def table():
    rng = random.Random(1)
    square = {(x, y): rng.randrange(5) for x in range(-10, 11) for y in range(-10, 11)}
    starts = [("blank", (0, 0), 0, {}, lambda x, y: 0), ("one changed site", (5, -2), 3, {(2, 1): 3}, lambda x, y: 0),
              ("random 21 x 21 square", (0, 0), 0, square, lambda x, y: 0),
              ("infinite diagonal", (0, 0), 0, {}, diagonal)]
    times = [10**3, 10**4, 10**5, 10**6]
    print("start".ljust(24), *(f"T=10^{len(str(t)) - 1}".rjust(8) for t in times))
    for name, site, heading, phases, default in starts:
        far, row = 0, []
        for t, (x, y, _, _) in enumerate(walk(site, heading, phases, times[-1], default)):
            far = max(far, abs(x - site[0]), abs(y - site[1]))
            if t in times:
                row.append(far)
        print(name.ljust(24), *(str(v).rjust(8) for v in row))

if __name__ == "__main__":
    trace() if "--trace" in sys.argv[1:] else table()
