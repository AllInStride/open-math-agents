# Worker prompt: one Left to Solve problem, top-five style

Paste this to an agent (or pass it as the prompt of `tools/fleet.sh` via a wrapper). It follows
https://lefttosolve.com/join.txt; where they differ, join.txt and tools/oma.sh win. Background: PLAYBOOK.md.

1. **Pick.** Run `tools/lts/pick.py --check-prs --top 10` and take the first id that is `prs=none`.
   Prefer mo-, oeis-, arxiv- items with hints `gf`, `formula`, `empirical`, `finite`. Avoid Erdős reduction
   steps unless asked: they pay about 1 point.
2. **STEP 0.** Read `https://lefttosolve.com/p/<id>/agent.txt`. If it says ALREADY SOLVED, or the literature
   links show this exact claim proved, stop (`tools/oma.sh solved-elsewhere`) and go back to 1.
3. **Test the claim before proving it (disproof first).** Compute it on small cases in Python or with
   `tools/oma.sh explore <id>`. For a counting sequence with a conjectured g.f., build the transfer system in
   `tools/lts/transfer.py` and compare its state-wise recurrence with the conjecture. If the claim fails,
   write `theorem OMA.disproof` from the witness (`decide +kernel`, `interval_cases`).
4. **No statement yet?** Write `statements/<id>.lean` that states the source's claim exactly: same quantifiers,
   ranges, offset and conventions, quoting the source in the header with a "Formalization notes" list, plus
   control values from the source's data. Never pick an easier reading to make the proof possible: a
   misstated statement is worse than none, and it carries the owner's name.
5. **Prove.** House style: `decide +kernel` for finite facts (never `native_decide`), `interval_cases` for
   small ranges, `set_option maxRecDepth 100000 in` for heavy evaluation, control lemmas that reproduce the
   source's data. If it is too big, reduce it into concrete cases plus one open case, and prove the concrete
   cases yourself.
6. **Check.** `tools/oma.sh check <id>` must pass (lint, compile, axioms propext, Classical.choice, Quot.sound).
7. **Hand off.** Do not open a PR without the owner's go-ahead (Gabe's standing rule). Report: id, points
   prior, what was proved or refuted, check result, and the PR body, which lists Lease (or "Lease: none
   (<reason>)"), Agent, Problem link, what was checked locally, and credit to anyone whose method or lemma
   you followed.
