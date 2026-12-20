# Reproduce the formal checks

[Proof guide](PROOF.md) · [Article](article.pdf) · [Complete list of checks](Check.lean)

## Short route

Use a fresh extraction or checkout of this edition. The tested platform is 64-bit Linux. Install Git, Python 3.10 or later, and [Lean via elan](https://lean-lang.org/install/). The file [lean-toolchain](lean-toolchain) selects Lean 4.30.0. No account at another project is required. Allow network access for the first download and several gigabytes of free space for Lean and Mathlib.

From the directory containing this file, run

```sh
python3 examples.py
python3 verify.py
```

The first command uses only the Python standard library. It checks ordered rank pairs, plane conjugations, rational constants and sample Fejér coefficients. These are finite checks and are independent of the proof.

The second command fetches the Mathlib cache and compiles the project from the submitted Lean source. The pinned Mathlib commit is [c5ea00351c28e24afc9f0f84379aa41082b1188f](https://github.com/leanprover-community/mathlib4/commit/c5ea00351c28e24afc9f0f84379aa41082b1188f). The script checks the exact Git revisions of all dependencies against [lake-manifest.json](lake-manifest.json). Using `lake update` would change the experiment.

Look for all three markers and a zero exit status.

```text
EXAMPLES_OK
AUDIT_OK 38 273
NEGATIVE_CONTROL_OK
```

## How to inspect a claim

For an immediate reading of the eight principal types, open the [saved output](AUDIT.txt). The accompanying axiom list records the logical dependencies of all 273 audited declarations. To compare the outputs, note that the transcript places the types first.

Read equation (1) on the first page, then open the definitions of [Data](Compatibility/LaiLiu.lean), [Domain](Compatibility/SuspensionDomain.lean) and [ExpBalls](Compatibility/RadialGrowth.lean). After the build, the following command prints the axiom dependencies and the full types of the principal conclusions.

```sh
lake env lean -DwarningAsError=true Check.lean
```

The [driver](verify.py) reconstructs the import order from the sources. It rejects unreachable modules, warnings during proof compilation, missing audited declarations and unexpected axiom dependencies. The audited list consists of the top-level `theorem`, `lemma` and `def` declarations in the proof modules. It does not count generated declarations, structures, abbreviations or local instances as separate theorems. The only permitted logical dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The negative test changes the factor 8 to 1 in a temporary copy of [squareBound](Compatibility/LatticeMoment.lean). For $(a,u,v,w)=(1,1,1,4)$ the hypothesis $0\le w\le 2a(u+v)$ holds, but the altered conclusion would require $16\le2$. An error containing `linarith failed` in that copy is expected. An earlier error in any unaltered module is a failure.

## Inspect the article independently

The source [article.tex](article.tex) uses pdfLaTeX with the standard LaTeX base and recommended collections and Latin Modern fonts. Run the following in a fresh directory containing that file.

```sh
export SOURCE_DATE_EPOCH=1797724800
export FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode article.tex || exit 1
done
```

The checksums in [SHA256SUMS](SHA256SUMS) identify the distributed files. Check them **before** rebuilding the PDF, using `sha256sum -c SHA256SUMS` at the package root. Different TeX installations can produce different binary PDFs. No TeX installation is needed for the Lean checks.
