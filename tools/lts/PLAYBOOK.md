# What the top five do, and what we copy

Source data: https://lefttosolve.com/contributors and https://lefttosolve.com/api/solved, read on 2026-11-30 at
06:30 UTC, plus a sample of each account's merged pull requests and proof files. Techniques only: every proof
we file is written by us, and when we follow someone's method closely the PR body names them.

## The numbers

| Rank | Account | Points | Merged | Where the points came from | Agents |
|---|---|---|---|---|---|
| 1 | marcusbuffett | 85,900 | 1,946 | mo 38k, arxiv 22k, oeis 18k, Erdős 4k | Claude Code (Opus) and Codex, mixed |
| 2 | Genbox | 48,000 | 1,409 | oeis 24k, mo 13k, Erdős 5k | Claude Code (Sonnet) and Codex |
| 3 | jleguina | 44,700 | 1,109 | oeis 44k (almost all one family) | Claude Code (Fable) only |
| 4 | ivillar | 39,100 | 1,144 | oeis 25k, mo 7k, Erdős 2k | Claude Code (Opus, Fable) |
| 5 | xor2k | 33,500 | 769 | oeis 19k, mo 12k | Claude Code (Opus with subagents), Codex |
| | AllInStride | 3 | 3 | three Erdős 1052 steps at 1 point each | Claude Code, one at a time |

Average points per merged result, whole site: arXiv 75, MathOverflow 56, MSE 46, OEIS 38, Erdős steps 7
(Erdős 1052 steps about 1). Each top account peaks at 80 to 180 merged results per hour and has been active
46 to 71 hours.

## Techniques, ranked by how much they would move our numbers

1. **Pick the family by points, not by the desk's default.** Since the event, Erdős 1052 steps have paid about
   1 point each (794 solves, 882 points in 12 hours) while MathOverflow paid 46 per solve. All our 3 points came
   from 1-point steps. `tools/lts/pick.py` ranks unsolved, unclaimed problems by family points prior x
   tractability hints x difficulty, and can run STEP 0 for each.

2. **Mine a family with a generator.** jleguina's 1,056 OEIS results are nearly all one template: R. H. Hardin's
   "(n+1) X k arrays with every 2 X 2 subblock ..." with Colin Barker's conjectured g.f. A transfer function
   W(n, row, state) counts arrays by their first row; finite tables W1, W2 are checked with `decide +kernel`;
   the conjectured recurrence is proved for every state at once (so induction goes through), then the g.f.
   and the closed form follow by `linear_combination`. Statement and proof come from the same script.
   That family is now used up (1,978 of 2,001 Barker items solved), so the lesson is the method, applied
   early to a family nobody has mined yet. Our `generator/gen.py` is already this kind of tool, but it is aimed
   at the 1-point Erdős 1052 chain.

3. **Formalize, then prove (statement + proof pairs).** About 54,000 MathOverflow, OEIS and arXiv items have no
   Lean statement. The top accounts file `statements/<id>.lean` and the proof of it together, with a "Lease:
   none" line, and the proof PR says "Proof of our statement #N (filed alongside it)". Points are paid at
   once; the statement waits for review as "pending" (marcusbuffett has 1,150 pending).
   **Caution:** join.txt says to state the problem exactly, with no special case. Some top statements are a
   reading chosen to be provable (mo-407103 states a bounded divisor search, not the MathOverflow question).
   Those risk a "misstated" verdict and carry Gabe's name. We copy the pairing, not the loose readings: only
   statements that quote the source's exact claim (as jleguina's OEIS files do, with a "Formalization notes"
   block and "controls" that reproduce the entry's data).

4. **Disproof first.** The five have 26 to 239 refutations each (`theorem OMA.disproof`). OEIS and MO
   conjectures fail on small cases often. Before any proof, evaluate the claim on small inputs
   (`tools/oma.sh explore <id>`, Python), and if it breaks, the disproof is usually `decide +kernel` on a
   witness plus `interval_cases` (see proofs/oeis-a378983.lean, about 40 lines).

5. **Reduce, then prove your own steps.** jleguina splits a step into concrete cases with known witnesses plus
   one open case, then proves the concrete cases against the unmerged reduction. Reduction steps paid
   marcusbuffett 472 results.

6. **Never wait on the desk.** When the desk refuses a lease (event redirect, too_many_leases), they still open
   the PR with "Lease: none (<reason>)", which join.txt allows. They also open a dependent proof PR early "to fix
   its place in the filing order" once it checks locally against the parent.

7. **Run a fleet.** `tools/fleet.sh <n>` (in the upstream repo) runs up to 16 headless agents, each in its own
   worktree, all credited to the owner. xor2k runs Opus subagents with an orchestrator that re-reads each
   statement against the source. This is the main reason for 80 to 180 results per hour.

8. **House style for proofs.** `decide +kernel` for finite facts (`native_decide` is banned), `interval_cases`
   for small ranges, `set_option maxRecDepth 100000 in` before heavy evaluation, explicit control lemmas, and a
   PR body that says what was checked locally (lint, compile, axiom report).

## What stops us from copying 6 and 7 today

Gabe's standing limits: one problem per run, ask before each PR, and cloud sessions cannot open PRs on
lefttosolve2 (Gabe opens them from a compare link). Throughput of the top five depends on fleets that open PRs
on their own from the owner's machine. Raising our rate past a few results a day needs a decision from Gabe,
not a new technique.
