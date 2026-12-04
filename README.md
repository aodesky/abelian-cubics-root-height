# Counting monic abelian cubics by root height

Lean formalization of the paper by Shubhrajit Bhattacharya and Andrew O’Desky.

[Project website](https://aodesky.github.io/abelian-cubics-root-height/) ·
[Blueprint](https://aodesky.github.io/abelian-cubics-root-height/blueprint/) ·
[Paper on arXiv](https://arxiv.org/abs/2310.17831)

The formalization follows the authors’ December 2026 revision, including the
count of monic cyclic cubics of arbitrary trace. The earlier arXiv version has the
title *On monic abelian trace-one cubic polynomials*.

The blueprint contains the current labelled statements, short proof notes,
links to Lean declarations, and a dependency graph extracted from the proofs.
Selected shared supporting lemmas are included to show how the proofs connect.
See [CORRESPONDENCE.md](CORRESPONDENCE.md) for the proofs that differ from the
paper, the rational-point scope of the moduli theorem, and the explicit
literature inputs. The main counting proofs assume Poisson summation and the
Chandrasekharan–Narasimhan critical-line mean-square bound. Two side results
assume more: the comparison with Santens’s theorem in Appendix B assumes
Santens, Theorem 8.7, and the shorter count in the introduction’s remark assumes
Kühleitner–Nowak, Corollary 2. None of the main theorems uses these two.

## Build and check

Install [Lean via elan](https://github.com/leanprover/elan). The toolchain and
Mathlib dependency are pinned.

```sh
cd formalization
lake exe cache get
python3 scripts/check.py
```

The check builds the project, audits all project declarations for nonstandard
axioms, and checks the registry’s target types and proof files. The paper
check in this public repository compares against the reviewed statement
extracts in `blueprint/paper-statements.tex`; the full working manuscript is
maintained separately.

## Rebuild the blueprint

Install Graphviz, Node.js, the Python packages in `blueprint/requirements.txt`,
and the pinned MathJax (`npm ci`), then run from the repository root:

```sh
python3 scripts/blueprint_dependencies.py
python3 scripts/build_blueprint.py
python3 scripts/check_site.py
```

The site check includes `scripts/check_math.py`, which typesets every formula
with the MathJax version and configuration the pages load and fails on TeX
errors or TeX left in the text. Keep `package.json` at the version the pages load.

Commit changed Lean sources before rebuilding: links to Lean declarations are
pinned to the source commit. The generated website is committed, and GitHub
Pages checks its manifest, local links, and math before deploying it. Lean changes
also trigger the build and axiom checks in CI.

## Source

`formalization/Cubic/` contains definitions and proofs.
`formalization/CubicTargets/` contains the paper statements.
`formalization/results.json` maps TeX labels to declarations and records
the precise literature inputs.
`blueprint/src/` contains the explanations and generated statements.

The website shares the navigation, colors, and light/dark theme of the
other formalization pages linked from andrewodesky.com. Code adapted from
PrimeNumberTheoremAnd retains its attribution and Apache 2.0 license in
`formalization/third_party/`.
