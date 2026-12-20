# A guide to the proofs

[Article](article.pdf) · [Reader's overview](README.md) · [Theorem types and axiom report](AUDIT.txt) · [Audited declarations](Check.lean) · [Rebuild](VERIFY.md)

## 1. What to try to disprove

Write $G=\mathrm{SL}_4(\mathbb R)$ and $\Gamma=\mathrm{SL}_4(\mathbb Z)$. Fix any candidate $\psi$ on the discrete group. It has to be nonnegative, symmetric under inversion and zero at the identity. Write $\ell(x,y)=\psi(x^{-1}y)$. At every anchor $x$, a real symmetric kernel $k_x$ must be positive semidefinite on every finite list, with repetitions allowed. The three further conditions are

$$
 k_{ax}(ay,az)=k_x(y,z),\qquad k_x(y,y)=\ell(x,y),\qquad
 k_x(y,z)-k_y(x,z)=\ell(x,z)-\ell(y,z).
$$

Theorem 1 excludes a pair of constants $c\ge0$ and $b\in\mathbb R$ bounding the cardinality of **every** radius-$R$ ball about the identity by $\exp(cR+b)$ for $R\ge0$. Equivalently, given any such pair there are some radius and a **finite** set of more than $\exp(cR+b)$ elements of cost at most $R$. No lower bound at every large radius is asserted. An infinite ball is allowed.

To compare the statement with Lean, read [Data](Compatibility/LaiLiu.lean) and [ExpBalls](Compatibility/RadialGrowth.lean). Lean stores the two-variable function. Left invariance gives $\ell(x,y)=\ell(1,x^{-1}y)$. Positivity is written with complex coefficient vectors. For a real symmetric matrix the real part of this quadratic form is the sum of the forms on the real and imaginary parts. This agrees with the real formulation. No continuity of the candidate, radiality or triangle inequality enters the discrete theorem.

## 2. First read the proof backwards

1. **Start on page 8.** Assume the count for the discrete candidate. A positive-measure set of returns transfers a count to a different function $F$ on the real group. The transfer only requires distinct return values for indices with positive score. It does not assert that the cocycle is injective everywhere.
2. **Turn to pages 3–5.** Orthogonal conjugation and transposition allow two families of shears to be compared. They force $A(t^2)\le(199/100)A(t)+C$. Counting integral shears gives a lower bound for $A$ up to an affine change. Iterating the recurrence contradicts the doubling of $\log t$.
3. **Return to pages 5–7.** This is where $F$ comes from. A single random sample for all three arguments preserves the kernel identities and positive semidefiniteness. Integrability follows from the quadratic word bound and the second moment (10).
4. **Read pages 10–11** for a derivation of (10) with different inputs. Either this route or the direct lattice-integrability theorem on page 5 suffices.
5. **Finally read page 9.** The constant term of each mean is already too large for summability. The obstruction concerns the discarded part of the mean. It makes no claim about the norm of every possible finite truncation.

## 3. Where each assertion is checked

All names below have prefix `LEMA.LL.`. The [audit file](Check.lean) imports the final module and prints the types of the principal conclusions. The module links are relative to this edition.

| Paper | Formal declarations | What to verify |
|---|---|---|
| Theorem 1, p. 1 | [`Suspension.fromDomain` and `fromDomainSum`](Compatibility/SuspensionQuotient.lean) | Obstruction and nonsummability from the lattice input. Inspect [`Suspension.Domain`](Compatibility/SuspensionDomain.lean) before interpreting the conclusion. |
| Corollary 2, p. 1 | [`Lattice.subgroup`, `subgroupSum`, `embedInj`, `higher`, `higherSum`](Compatibility/LatticeRestriction.lean) | Restrict all three kernel variables. The block inclusion is injective, including the zero-size complementary block. |
| Lemma 3, p. 2 | [`Families.row`, `half`, `twoLists`, `test`](Compatibility/TwoLists.lean) | Internal pairs are ordered. The two sums of kernel corrections cancel after interchanging the lists. |
| Proposition 4, pp. 3–5 | [`Radial.quad`, `sandwich`](Compatibility/RadialLaw.lean), [`conjugate`](Compatibility/RadialConjugation.lean), [`spread`](Compatibility/RadialShear.lean) | A change of basis is fixed independently of the scale. Reflections handle negative determinant. |
| The two list constructions, p. 4 | [`Radial.rankIn`, `rankOut`](Compatibility/RadialRank.lean), [`planeIn`, `planeOut`](Compatibility/RadialPlane.lean) | The first pair compares rank two with rank one. The second converts an internal difference into a shear at the squared scale. |
| Strict inequality, p. 5 | [`Radial.shrink`, `recurrence`, `onReal`](Compatibility/RadialFinal.lean), [`amplify`, `noLog`, `counting`](Compatibility/RadialGrowth.lean) | The one-step coefficient is $103121/74250<7/5$. Then $49/25<199/100<2$. |
| Lemma 5, p. 6 | [`Suspension.uniformMoment`](Compatibility/SuspensionSquare.lean), [`boundedOnCompact`](Compatibility/SuspensionBound.lean) | The bound is uniform on each compact set. It need not be uniform on the whole group. |
| Angular action, p. 6 | [`Suspension.changeBasis`, `changeSign`](Compatibility/SuspensionAngles.lean), [`assemble`](Compatibility/SuspensionProduct.lean) | Normalized Haar measure on the orthogonal variables is separate from the lattice-cell measure. |
| Lemma 6 and the average, p. 7 | [`Induction.wordBound`, `kernelBound`, `tripleMoment`](Compatibility/ReturnMoment.lean), [`averagePSD`, `induced`, `symmetric`](Compatibility/ReturnAverage.lean) | The same cocycle occurs in all entries of each Gram matrix. |
| Lemma 7, p. 8 | [`Induction.integerGap`](Compatibility/ReturnGap.lean), [`makeChart`](Compatibility/ReturnChart.lean), [`noCollision`](Compatibility/ReturnExclude.lean) | Two returns in the chart with equal cocycle values have equal integral indices. |
| End of Theorem 1, p. 8 | [`Induction.scoreSum`, `countMean`](Compatibility/ReturnCount.lean), [`transfer`](Compatibility/ReturnExclude.lean), [`Radial.notSummable`](Compatibility/RadialProfile.lean) | Discard nonpositive scores. Injectivity is used on the remaining terms. Summability would imply a ball bound. |
| Corollary 8, p. 9 | [`Lattice.fejerLower`, `divergentTail`, `fejerSubgroup`, `fejerNoTruncation`](Compatibility/LatticeFejer.lean) | For $q>0$ the lower bound is $\exp(-aq\psi)$. Finite changes preserve nonsummability. The calculation of the Taylor coefficients is in the article. |
| Alternative input, pp. 10–11 | [`Lattice.heightSquare`](Compatibility/LatticeGap.lean), [`nearCell`](Compatibility/LatticeCell.lean), [`pointwiseMoment`](Compatibility/LatticeMoment.lean), [`improveCell`](Compatibility/LatticeRoute.lean), [`wordMomentFromGap`, `allDimensions`](Compatibility/LatticeSpectral.lean) | Truncate the height before using the gap. A single near-minimal cell works for every fixed displacement. |

## 4. The boundary of the formal proof

**First route.** Supply a bi-invariant measure, a normalized Borel cell with equivariant selector, shortest words over a finite generating set and the pointwise second moment (10). The external existence theorem and the quotient convention are discussed on page 5. The proof does not assume any extension of the candidate to real matrices.

**Second route.** Supply a normalized Borel transversal with its measure, a compact-set spectral gap for bounded mean-zero functions and one direction of word-to-ambient metric comparison. The formal proof builds a selector, a near-minimal cell and the required second moment. It does not prove these initial geometric inputs for the particular lattice. See [the precise statements](Compatibility/LatticeSpectral.lean).

**Two steps worth expanding.** Page 5 uses the induction step $2(1+m/200)\ge (199/100)(1+(m+1)/200)$. The excess is $(m+1)/20000$. On page 8 choose a point in the support of the law of the representative. Such a point exists because the group is second countable and the law is a probability. A sufficiently small open neighbourhood has positive measure by the definition of support.

**Analytic and operator-theoretic inputs.** For Corollary 8, check the constant term and coefficient signs in [Lai and Liu, Lemma 4.2](https://hexagonmath.org/pdf/2612.04201v1#page=20). The necessity of a summable discarded part for that particular lemma is visible in [Lemma 4.3](https://hexagonmath.org/pdf/2612.04201v1#page=21). The paper's operator-theoretic context and the separate argument for dimensions at least five are outside the Lean development. The result does not settle OAP, CBAP or CCAP at exponent four for the size-four group.

An axiom audit detects logical dependencies in the compiled proofs. It cannot certify mathematical hypotheses supplied as parameters, a bibliographic priority claim or agreement between an informal theorem and its formal statement. Read the types as well as the audit.
