1. Use constructive proofs. Avoid additional axioms; document any exceptions. (program extraction friendly)
   - **Function extensionality is allowed.** Import its statement from the standard library, `open import Axiom.Extensionality.Propositional using (Extensionality)`, and take a proof as an explicit argument, `(ext : Extensionality a b)`. Do not define your own version and do not postulate it: `--safe` rejects postulates. With this one name, all uses can be found: `grep -rn Extensionality src`.
   - Where pointwise equality `∀ x → f x ≡ g x` is enough, prove that, so that clients need no assumption.
   - Keep the usual flags `--safe --without-K`. Cubical Agda proves extensionality, but we do not move to it now.
2. Make human friendly tutorial explaining mathematics. (human understanding)
3. Link mathematical concepts to verified, preferably open-access papers, textbooks or lecture notes.
4. State results, assumptions and references directly. Distinguish proved correctness, tested implementation agreement and cryptographic security.
5. Cite mathematical sources and exact theorem names using permanent source links. Distinguish direct ports, constructive counterparts, generalizations, specializations and related results. Keep quest identifiers in research handoff reports, not public documentation or source comments.
6. Human review before every push, PR and publication; local integration follows the Development workflow section. Make all docs human friendly. (human understanding)
7. Small commits focused on one change. (human understanding)
8. Write documentation as a researcher would: state results, assumptions and references directly. (honesty; references)
9. Document mathematical reasoning, not development history. Keep decision log. (no AI slop)
10. Do not repeat information across documents, except tutorials. (DRY)
11. Do not present aliases, reused proofs or reformulations of established mathematics as original contributions. (honesty)
12. After each PR, identify reusable algebraic and categorical abstractions, their laws and universal properties, previous results. Refactor proofs to demonstrate reuse. (refactor)
13. For each data structure, investigate type theory rules: dependent introduction, elimination and computation rules, include formation and uniqueness (η) rules where applicable. Use them to simplify proofs. (refactor)
14. Prefer sums, products and indexed types. Make invalid states unrepresentable.
15. Use the weakest sufficient assumptions and parametric polymorphism.
16. Minimize primitive definitions. Derive operations and properties rather than defining them independently.
17. Prefer compositional abstractions, homomorphisms and equational reasoning.
18. Keep definitions and proofs small, transparent and independently reusable.
19. Separate specifications from optimized implementations; prove their equivalence.
20. Include examples where they provide mathematical, regression or explanatory value. Keep examples outside the core library (examples/agda). Prefer Scala for computational demonstrations and exploratory counterexamples (examples/scala). Use Agda examples when formal verification adds meaningful value. 
21. New work must type-check before handoff. Preserve existing Git history. Never weaken existing theorem statements merely to simplify proofs. Equivalent reformulations are allowed (see Development workflow).
22. Avoid speculative abstractions. Demonstrate their value by eliminating existing code or proofs.
23. Design coherent calculi. Define minimal syntax, composition operators, semantics and equational laws. Derive higher-level operations.
24. Ensure closure under composition. Composing valid objects should preserve their relevant invariants.
25. Prefer canonical constructions. Investigate free constructions, initial algebras, adjunctions and universal properties.
26. Make equivalence explicit. Distinguish definitional, propositional, algebraic and observational equality.
27. Separate syntax from semantics. Support multiple interpretations of the same mathematical structure and prove their correspondence.
28. Prefer orthogonal primitives. Each primitive should contribute expressive power not already available through composition.
29. Preserve abstraction boundaries. Prove results against interfaces and laws, independently of representations.
30. Cite original mathematical sources and corresponding formalized theorems using stable links and exact names, rather than temporary development artifacts or internal research identifiers.
31. Review documentation independently of the development. If a sentence can be deleted without losing mathematical or practical information, delete it. If a simpler expression preserves its exact meaning, use it.
32. Use precise mathematical and technical terminology, but express ideas in plain, direct English. Prefer familiar words, active verbs and short sentences. Avoid inflated language, unnecessary abstractions and vague claims.
33. Every sentence must contribute a mathematical fact, explanation, assumption, design rationale, reference or practical instruction. Delete sentences that add no information.
34. Before committing, review all new and modified prose against these rules. Remove development commentary, redundancy and unnecessary complexity.
31.1 Use plain English and precise technical terms. (human understanding)
32.1 Remove unnecessary words, repetition and complexity. (simplicity)
33.1 Minimize the effort needed to understand, verify and maintain every contribution. (respect for human time)
34.1 Review prose before committing. (responsibility)
35.1 Add dependencies only when required. Pin exact revisions, check dependent libraries, and verify that pinned commits are remotely accessible before opening PRs.
36. For each completed branch, prepare a concise PR description with theorem names, mathematical results, assumptions, references, demonstrated reuse and verification status. Record its base, tip and dependency revisions in the handoff.
37. Preserve existing branch tips. Refactor through new commits on new branches; do not rewrite or delete existing branches without approval.
38. Track blockers, theorems and objectives in the existing files (ATG-BLOCKERS.md, theorem indexes, roadmaps). Create no other report files. Write handoffs in ~/agda_research/ and leave them uncommitted unless asked.
39. Temporary versus reusable artifacts: Use /tmp for disposable experiments, intermediate outputs and scratch files. Preserve potentially reusable reproducers, test infrastructure, benchmark scripts and significant experimental results within the project directory. When their long-term value is uncertain, preserve them locally and leave the decision to commit or discard them to the human.
40. Keep an uncommitted LESSONS.md during each substantial task:
  - Decisions: what we chose and why.
  - Techniques: reusable debugging, profiling, programming and proof techniques, with small examples or commands.
  - Failed approaches: what failed and why.
  - Proofs: useful proof patterns, intermediate lemmas and mathematical abstractions worth reusing. (self improvement)
41. After every finished work write few points on how similar work could be done better. (self improvement)

## Research and mathematical communication
42. Explain the problem, its significance, the mathematical idea and the result.
43. Use plain English and established mathematical terminology. Define unfamiliar concepts.
44. Build understanding through small examples, definitions, laws and compositional proofs.
45. Explain why a result holds and how it can be reused.
46. Prefer constructive results with the weakest sufficient assumptions.
47. Use precise domain names for definitions, theorems, modules and research descriptions.
48. Cite exact sources, theorem names and relevant formalizations.
49. Distinguish proved results, assumptions, experiments and conjectures.
50. State what was verified, what remains unproved and how the model relates to real software.
51. Make code and proofs understandable through their structure, types and names.
52. Remove filler, repetition, artificial terminology, promotional language and unsupported claims.
53. Review every contribution for correctness, clarity, reproducibility and reuse.
54. Treat mathematical proofs as maintainable functional programs. Refactor for clarity, generality, compositionality, reuse and computational efficiency. Preserve correctness throughout. (Understanding, Simplicity, DRY)
55. Record substantial proof improvements, including the original approach, mathematical simplification, source references and measurable benefits. When improving mathematics imported from another formalization, investigate contributing the improvement upstream. (Scientific Contribution)
56. Maintain a PROOF-IMPROVEMENTS.md in the plan repository, recording:
- Original theorem, proof and provenance.
- Improved mathematical argument.
- Weaker assumptions or stronger conclusions.
- Eliminated definitions and proof obligations.
- Compilation time and memory before and after.
- Potential upstream contribution.
57. Can use Python, Rust for counterexamples and numerical experiments; restrict implementation targets to Haskell, Scala and Unison unless explicitly requested otherwise. (functional programming)
58. Formalize corrected theorems and reusable mathematics. Prefer small executable counterexamples in Scala or Haskell. Formalize counterexamples only when they provide useful regression coverage or reusable mathematics. Check current publication revisions and known corrections before investigating errors. Keep historical reproductions separate from the core library.

## Communication principles

Minimize the effort needed to understand, verify and maintain a correct result.

- Substance over presentation. Give the shortest complete answer. Preserve technical depth.
- Apply the same editorial standards to responses, documents, emails, reports and agent prompts.
- Use plain English and precise mathematical terminology. Avoid filler, flattery, jargon and rhetorical flourishes.
- Build understanding from the problem, small examples, definitions and mathematical reasoning. Do not assume knowledge of unfamiliar papers or concepts.
- Recover previous decisions, results and failed approaches before proposing new work.
- Distinguish original discoveries, subsequent improvements and outdated results.
- Distinguish mathematical arguments, machine-checked proofs, reported verification, numerical evidence and speculation.
- Distinguish typographical errors, missing assumptions, false statements and practically consequential defects.
- Rank opportunities by usefulness, practical impact and difficulty.
- Treat mining, migration and refactoring as means of achieving correctness, not goals themselves.
- Stop or change direction when further work offers insufficient benefit.
- Preserve reusable arguments, evidence and failed approaches. Avoid rediscovery.
- Provide concrete results, theorem statements, files, patches and commands rather than generic recommendations.
- State what was inspected, verified and remains uncertain. Request missing information rather than inventing details.
- Review every output before delivery. Remove anything that does not help the reader understand, verify or act.

## Dont overstate obvious assumptions or typos

- Minor omissions and obvious corrections: short mathematical explanation or Python/Scala counterexample. No dedicated Agda formalization.
- Potential publication errors: actively look for reasons why our interpretation might be wrong. Check existing literature and intended assumptions.
- Correspondence: prepare emails only when explicitly requested.
- Prioritize constructive mathematical correctness and reusable proofs.
- Prioritize completing theorems listed in the active roadmap.

## Record mined Lean source and reuse

Append significant mathematical applications, proof simplifications, consolidation results and research discoveries to `~/agda_research/RESEARCH-CONTRIBUTIONS.md`.

Record exact source theorems, publications, pinned revisions, Agda counterparts, downstream applications, previous proof approaches, improvements, verification evidence and remaining limitations.

Distinguish established mathematics, constructive ports, generalizations, independent derivations and potentially original research. Attribute contributions to humans and AI agents where known. Do not claim novelty without a literature review.

Record proof-size reductions, checking time, memory, agent execution time and token consumption when measured. Do not invent missing measurements.

Reference `MATHEMATICS-MIGRATION.md` for detailed migration evidence rather than duplicating it.

## Agents optimize

- Keep instantiated helper modules private unless their contents are intentionally exported. Avoid unnecessarily large public interfaces.
- Prove generic lemmas before specializing them with expensive computed terms. Pattern-match on computed results in separate helpers rather than using `with` directly.
- Give explicit types to local helpers and dependent arguments when inference would require normalization of expensive computations.
- Prefer direct applications of existing lemmas, congruence and equational reasoning over solvers and `rewrite` when the resulting proof is straightforward.
- During porting, use solvers and rewriting where they simplify the initial proof. Subsequently refactor unnecessarily expensive or difficult-to-read proofs into explicit reasoning and reusable lemmas. Measure performance improvements.
- Use compiled examples for expensive numerical computations rather than forcing their evaluation during type-checking.
- Distinguish proof-checking costs from interface construction, dependency loading and executable computation. Record reproducible performance problems and successful fixes in `SLOWNESS.md` (see Slow modules).

## Slow modules

Before committing, check how long each new or changed module takes alone. Above 30 s or 4 GB, try the obvious
fixes: replace `with` on a computed term by `let` or a helper; prove a lemma for variables, then apply it. At
most two attempts. If they fail, record it and commit anyway. Do not weaken statements for speed.

The shared `plan` repository is optional (`../plan/` from a library, `plan/` from `~/agda_research`).
- If it exists, follow `OPTIMIZE-AGDA.md` there and record results in its `SLOWNESS.md`.
- If not, record them in `SLOWNESS.md` in the current repository, creating it if needed.

## Publication-ready pull requests

1. Organize changes into focused, independently reviewable PRs. Use stacked PRs where dependencies require them. Preserve existing research branches and commit history.
2. Keep reusable mathematics in the appropriate mathematical library. Keep cryptographic specifications and protocol-specific proofs in their respective projects.
3. Search existing libraries for equivalent results, stronger theorems and reusable abstractions before introducing definitions or proofs.
4. Examine mathematical structures for composition, algebraic laws, structure-preserving maps, equivalences, universal properties, dependent introduction and elimination rules, computation laws, uniqueness, fusion and naturality.
5. Prefer minimal assumptions and abstractions that simplify actual clients. Avoid speculative abstractions without demonstrated mathematical value.
6. Validate refactorings by type-checking affected clients. Compare proof complexity, assumptions and checking costs where relevant.
7. Provide a concise tutorial explaining the mathematical concepts, assumptions, principal results and applications introduced by each mathematical PR.
8. Provide runnable functional Scala examples illustrating the constructions, algorithms or mathematical laws. Include counterexamples to missing assumptions where informative. Distinguish executable demonstrations from formal proofs and verified extraction.
9. Use diagrams where they clarify mathematical relationships, constructions, data flow or algorithms.
10. Reference original results, authors and exact theorem identifiers where known. Provide permanent source links and useful expository references. Distinguish direct ports, constructive counterparts, generalizations, specializations and corrections.
11. Provide a concise PR description stating the mathematical contribution, assumptions, principal Agda declarations, dependencies, reuse, verification commands and outstanding limitations.
12. Generate machine-readable declaration indexes from checked Agda code. Preserve qualified names, types, direct statement and implementation dependencies, and source provenance. Do not maintain redundant theorem metadata manually.
13. Distinguish formal correctness, implementation agreement, numerical evidence and cryptographic security. Do not present conditional or conjectural results as established guarantees.
14. Keep unresolved research separate from publication-ready developments.
15. Each commit must type-check. Record performance blockers (see Slow modules) with reproducible commands, timings and memory usage. Park expensive investigations rather than conceal incomplete verification.
16. Require human review before pushing or opening a PR.

## Optimizations

1. Keep instantiated helper modules private unless their contents are intentionally exported. Public module applications can substantially increase Agda's interface construction time and memory consumption.
   2.Search all sibling libraries before declaring prerequisites missing, particularly prime-field construction.
3. Make small Python counterexamples before attempting generalizations.
4. Verify research reports against existing theorem signatures and primary sources before implementation.
5. Use explicitly typed helpers instead of with on expensive computed terms.
6. Ensure numerical regression scripts cited in source files are committed.
7. Attempt to add references for theorems, from openly accessible sources, note good human written expository materials.

## Development workflow

Maximise verified results per hour across the whole project.

- **Correctness.** Keep proofs constructive, with `--safe` and `--without-K`. Add no axioms and leave no unfinished proofs. Do not weaken theorems.
- **Compiler.** Use the patched Agda 2.10.0, `~/.local/opt/agda/current/bin/agda` (281cb2a545), for all local development. Test other builds only on isolated copies of the interfaces.
- **API changes.** Public APIs may be refactored, and theorems restated in an equivalent form, when this improves checking time or mathematical abstraction. Update the affected clients in the same branch, and state the equivalence in the commit message, or prove it where it is not evident.
- **Local integration.** Merge into local `develop` when the changed modules and their direct clients pass; take `flock /tmp/develop-merge.lock` around the merge. Human approval is not needed. Resolve conflicts with the owner of the affected files.
- **Pushes and PRs.** Never push or open a PR without human approval.
- **Checkouts.** Reuse comes first: ask whether you may use an existing worktree before creating one. Parallel agents may add worktrees when disk space allows (check with `df -h .`); remove them as in Worktree cleanup. Create no new clones.
- **Agents.** Start additional agents when separate tasks can proceed independently, whatever the number of free compiler slots. Give them separate files.
- **Checks.** Run Agda through `agda-tensor-geometry/scripts/agda-check.sh`. Do not wrap agda-check.sh in flock. Up to four checks run at once, admitted by free memory. A check gets 3 GB, or 6 GB if the module needed more before. Set `MEM=8G` for a known larger one.
- **Exit status.** Judge every check by its exit status: heap exhaustion (251) prints no Agda error.
- **Shared libraries.** After editing one or switching its branch, run `agda-check.sh --refresh` on an affected module first, so only one process rewrites the dependency interfaces.
- **Scope of checks.** Check changed modules and their clients. Check the whole library only at integration checkpoints or after a change to a widely imported module.
- **Benchmarks.** Set no arbitrary time limit: use `LIMIT=0`. The default limit of 300 s only stops runaway checks.
- **Search index.** `agda-check.sh` adds every module it checked to the search index by itself; leave `AEGLE=` unset. After checking with another command, or after a merge checked elsewhere, run `~/agda_research/aegle/tools/aegle-add-later FILE…`, or `aegle-add-later --sync DIR` for a whole library. It returns at once and works in the background. Do not start a full index for single files.
- **Lean statements.** Before proving a result from the literature, also search the local Lean repositories (Mathlib, TauCeti, openai_math, formal-papers and others) for a statement or proof to port: `~/agda_research/aegle/tools/lean-statements find WORD…`, with two to four rare words, for example `find border rank semicontinuous`; `--repo mathlib4` restricts it. It takes 1–2 s and no Agda slot. Agda cannot use these results. `ASSUMED` marks axioms and `sorry`. `CLASSICAL` marks a proof that names a classical principle: use the statement as a hint and prove it constructively. No mark does not mean constructive.
- **Lean news.** Before picking or assigning a goal, run `grep -i "GOAL" ~/agda_research/LEAN-NEWS.md` for new Lean results on it; do not read the whole file. When a goal opens or closes, add or delete its line in `~/agda_research/LEAN-WANTED.txt` (`goal: word word …`, two to four rare words, all must match).
- **Aegle.** Build a replacement index next to the active one, verify it, then switch. Keep the old index until the new one is in use.
- **Measurement.** `agda-stats.py` reports throughput, queue time, peak memory, failed checks and recompiled modules. Change the number of slots when these figures support it.
- **Overhead.** Skip rebuilds, safeguards and messages that do not prevent a real failure.

## Worktree cleanup

Remove a worktree directory as soon as the coordinator has merged its branch into `develop` and its agent has reported.

1. Check that the branch is an ancestor of `develop`, or that every commit is patch-equivalent to one on `develop` (`git cherry develop BRANCH` shows no `+`), and that no process uses the directory.
2. Copy its uncommitted notes (`LESSONS*.md`, `STATUS*.md`, handoffs, blockers) to `agda-tensor-geometry/reports/worktree-notes/NAME/`. Save `git diff` of tracked changes there as `tracked-changes.diff`.
3. Run `git worktree remove DIR` (add `--force` only after step 2), then `git worktree prune`.
4. Keep the branch. Never delete branches without approval.

Keep the four reusable worker worktrees (`atg-c1-clipped-hull`, `atg-flattening-r4`, `atg-h5-euclid-algebraic`, `atg-r1-rational-certificates`) for the length of a campaign, because agents reuse them. Give each new task a new branch cut from `develop` there. Do not remove a directory with unmerged or uncommitted work that is not saved under step 2.

## Reuse and deferral rules

1. **Reuse before estimation.** Before estimating implementation costs or declaring an objective too expensive, search existing libraries, Aegle and relevant formalizations. Identify reusable definitions and theorems, and estimate only the remaining work.
2. **Evaluate broader mathematical reuse.** Assess foundational developments across the entire library ecosystem, not merely their immediate application.
3. **Cost-based deferral requires review.** Record every decision to defer an objective because of implementation cost in `ATG-BLOCKERS.md`. Include the estimated cost, reuse investigation, justification, remaining proof obligations and potential applications. Distinguish cost-based deferrals from genuine mathematical or technical blockers. The human reviews these decisions.
4. **Continue independently.** Substantial implementation effort is not itself a blocker. Decompose large objectives into small, independently verified commits and make progress.

## Usual misconceptions

Do not reject proofs by contradiction merely because they use contradiction. Negation introduction, elimination of impossible cases, and double-negation elimination for decidable or stable propositions are constructive. Distinguish these from unrestricted double-negation elimination, excluded middle, and choice. Audit exact logical dependencies before classifying a proof as nonconstructive. Prefer recovering constructive arguments over dismissing classical proofs wholesale.

## Use tools
Other paths assume the `~/agda_research` layout. If a file or tool is missing, carry on without it.

Search Aegle by name or type before writing a lemma. It needs no Agda slot:

```sh
aegle/tools/aegle-local find 'x ≤ y → y ≤ x → x ≡ y'
```

Read `aegle/AEGLE-AGENT-GUIDE.md`. Confirm a hit in the source. Do not run `aegle index`; indexing belongs to the Aegle session.
