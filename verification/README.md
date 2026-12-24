# Verification evidence

All checks were made on 24 December 2026 with Lean 4.37.0 and the pinned Mathlib. They were made again after two general lower bounds became public statements, on a test version with the same Lean files, Comparator configuration, Lake files and toolchain pin. [replay.log](replay.log) gives the SHA-256 of every Lean file tested, to compare with [SHA256SUMS](../SHA256SUMS). Only the metadata and these notes changed afterward.

## Replay

[replay.log](replay.log) is the end of a run of `replay.sh` in a fresh folder, with compiled copies of the pinned dependencies already in place. Every project file was compiled. The ten theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. `leanchecker` rechecked all 30 proof modules. No proof source contains `sorry`, a new axiom, `native_decide` or an unchecked execution primitive. The Lean definitions and an independent Python simulation agree for 300 moves from each of four starts, one of them the infinite diagonal. The build also gives a few style warnings, which are not in this log.

## Challenge alone

[canonical-challenge.log](canonical-challenge.log) is the output of `scripts/check-challenge.sh`. It compiles Challenge.lean with only Lean core and the pinned dependencies on the search path. The ten warnings are the intentional placeholders. The Challenge repeats Model.lean, the eight statements of Growth.lean and two statements of word/WordLower.lean, byte for byte.

## Sandboxed Comparator

[comparator.log](comparator.log) is a run of `lake comparator --config comparator.json --paranoid` in a virtual machine with Linux aarch64, Bubblewrap 0.12.0 and Lean 4.37.0, which compiled everything from source, Mathlib included. All six kernels accepted the solution for the ten targets: Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default. A script confirmed the commit, toolchain, targets and verdicts from the log. The commit it names, `6bc7dee`, is the test version described above and is not in this repository's history. The copy here leaves out only the virtual machine's startup messages.

## Metadata

`scripts/metadata.sh` accepts formalization.yaml, the Lean sources, the license file and the workflow, using [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission) at `caa497978142027688f3644be6a876fc0a797180` ([metadata.log](metadata.log)).

## Review

Two Claude sessions that had not worked on the package reviewed it, one after the other.

The first compared the eight statements about RRRLL with the README, PROOF.md and the metadata, and tested the definitions and some of the bounds with programs of its own. It found no error in the theorems. The text was repaired as it asked, and it passed the result. It also contributed the proof of `some_site_forever`. It did not go through the blank-grid proof line by line.

The second reviewed the two statements about every rule. It compared them, their constants and the written proof with the Lean, and tested the time bound with its own simulation of six rules from several starts. It found no error in the theorems, and the repairs it required to the text were made. It did not build the Lean.

## Not done

- Review of the mathematics by a person.
- Palomar's hosted checks. Nothing has been submitted to Palomar.
