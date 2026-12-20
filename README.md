# Anchored positive kernels and ball growth on $\mathrm{SL}_4(\mathbb Z)$

[Read the paper](article.pdf) · [Proof guide](PROOF.md) · [Read the Lean output](AUDIT.txt) · [Reproduce the checks](VERIFY.md) · [En español](LEEME.md)

**[Carmen Esteban](https://orcid.org/0009-0009-8062-5492)** · [Preprint on Zenodo](https://doi.org/10.5281/zenodo.25434177) · [Citation](CITATION.bib)

## The question

Lai and Liu use two ingredients together in their [work on lattices in dimension three](https://hexagonmath.org/pdf/2612.04201v1). Their kernels encode positivity. A bound on the number of group elements of small cost lets them pass to finitely supported approximations. Can the same ingredients coexist on the group of integer matrices of size four and determinant one?

**Theorem 1 gives a negative answer.** For every nonnegative symmetric cost $\psi$ vanishing at the identity and admitting the positive kernels of equation (1), and for every $c\geq 0$ and real $b$, there exists $R\geq 0$ with

$$
\#\{\gamma\in\mathrm{SL}_4(\mathbb Z):\psi(\gamma)\leq R\}>\exp(cR+b).
$$

The cost can be defined solely on the integer group. The theorem requires neither a triangle inequality nor a continuous extension. In particular, $\sum_\gamma \exp(-a\psi(\gamma))$ diverges for every $a>0$. Restriction gives the same obstruction in every discrete group containing a copy of $\mathrm{SL}_4(\mathbb Z)$.

## How to check it

| To check | Start here | Central point |
|---|---|---|
| The statement | [Page 1](article.pdf#page=1) and [the precise kernel data](Compatibility/LaiLiu.lean) | Keep all three kernel identities and the order of the quantifiers. |
| The key estimate | [Pages 2–5](article.pdf#page=2) and [the recurrence](Compatibility/RadialFinal.lean) | Two lists of shears force a coefficient strictly below 2 for the scale change $t\mapsto t^2$. |
| The passage to integer matrices | [Pages 5–8](article.pdf#page=5) and [the return argument](Compatibility/ReturnExclude.lean) | Averaging constructs a new cost. A count transfers through returns to a small set. |
| The consequence for Fejér means | [Page 9](article.pdf#page=9) and [the comparison](Compatibility/LatticeFejer.lean) | Even the constant term prevents summability after a finite deletion. |
| The hypotheses of the formal proof | [Pages 10–12](article.pdf#page=10) and [the theorem types](AUDIT.txt) | Identify the supplied geometric inputs before drawing the conclusion. |

With Git, Python 3.10+ and Lean 4.30.0 available, run the following at the root of a fresh copy. See [VERIFY.md](VERIFY.md) for dependencies, checksums and the expected rejection of one deliberately altered statement.

```sh
python3 examples.py
python3 verify.py
```

## Scope

This is a preprint. The argument rules out one combination of hypotheses for an approximation method. It leaves open whether the operator approximation property or the completely bounded or completely contractive approximation properties hold at exponent four for the size-four group. It is consistent with the dimension-three theorem.

The [formal proof](Compatibility/LatticeSpectral.lean) takes geometric results about the lattice as inputs. The [proof guide](PROOF.md) describes both routes, the external references and the scalar hypotheses for the Fejér argument. The finite arithmetic examples only illustrate steps of the proof. Page 13 records attribution and the use of AI tools.

[LaTeX source](article.tex) · [File hashes](SHA256SUMS) · [Rights](RIGHTS.md)
