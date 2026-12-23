Instructions common to all implementers (with GUIDE_impl.md, which you must read first).
1. `cd` to your worktree at the start of every command (the shell may reset the directory). Use absolute paths in file tools. Never write outside your worktree.
2. Read `blueprint/GUIDE_impl.md`, your part of the module document, your Lean files, `Monotonicity/Defs.lean`, and the part of `reviews/rv*.md` about your files (it lists lemma names that were checked).
3. Your files import other files with `sorry`: use those statements as given; they are proved by other people. Do not edit files that are not yours.
4. The build lock is shared by seven people. Never leave a build running without need. Put experiments in small files `scratch/x.lean` that import only what they need, and check with `scripts/lbuild --file scratch/x.lean`. Prove lemma by lemma, not the whole file at once.
   Run each build in the foreground with a timeout of 600000 ms (you may wait for the lock); do not run two builds at a time.
5. Commit after every lemma that is proved (`git add <file>`, message + the attribution line). If a lemma resists after serious effort, leave its `sorry`, commit, go on with the others and report it at the end with the exact goal and what is missing.
6. At the end: no `sorry` in your files, no warnings (`scripts/lbuild Monotonicity.<Module>`), `python3 scripts/check_statements.py scaffold-reviewed .` clean, `git status` clean. Final message: at most 25 lines.
