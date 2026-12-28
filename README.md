We prove unconditionally an exact-value maximum product of distances for planar sets of diameter 2 (the Erdős–Herzog–Piranian problem, or Erdős Problem #1045) and give methods for the construction of the optimal shape for every number of points.

Our argument compiles and solves the Lean statement of Erdős Problem 1045 given by Google DeepMind's Formal Conjectures project, which gives formal statements of mathematical conjectures. 



**Brian Yu** · [Erdős problem 1045](https://www.erdosproblems.com/1045) · [Mathematical argument](https://github.com/spiderduckpig/erdos-1045/tree/651f846561407ae222c2a322118adcc54b97982e) · [Finite formula](METHOD.md)

Place $n$ points $z_0,\ldots,z_{n-1}$ in the plane with all mutual distances at most two. Write

$$M_n=\max_z\prod_i\prod_{j\ne i}|z_i-z_j|=\max_z\prod_{i \lt j}|z_i-z_j|^2.$$

**For each $n$ there is a single maximizing shape.** Any two maximizers agree after translation, rotation and relabeling. Reflections are unnecessary. Repeated points are allowed in the domain. The empty product gives $M_0=M_1=1$, and $M_2=4$.

For odd $n\ge3$, the maximizers are precisely the regular polygons of diameter two. In particular,

$$M_n=n^n\sec^{n(n-1)}\left(\frac{\pi}{2n}\right),\qquad
\lim_{k\to\infty}\frac{M_{2k+1}}{(2k+1)^{2k+1}}=e^{\pi^2/8}.$$

For even $n\ge6$ a maximizer has three sites with a single diameter partner. In counterclockwise boundary order their indices, up to cyclic shift, are $0,\lfloor(n+1)/3\rfloor,\lfloor(2n+1)/3\rfloor$. The number of permutations preserving all distances is six if $6\mid n$ and two otherwise.

## What the comparison files say

| Configuration | Separate statement | Proof imports | Selected conclusions |
| --- | --- | --- | --- |
| [comparator.json](comparator.json) | [ValueChallenge](ValueChallenge.lean) | [ValueProof](ValueProof.lean) | Exact value, attainment and upper bound, odd formula, equality cases and limit, common number field |
| [geometry.json](geometry.json) | [GeometryChallenge](GeometryChallenge.lean) | [GeometryProof](GeometryProof.lean) | All-order classification, congruence, even symmetry count and spacing of the leaves |

The specifications deliberately leave the declarations to be compared open. The solutions do not import either specification. [Challenge.lean](Challenge.lean) separately tests the definitions by reflexivity. Each proof uses only the standard Lean axioms of propositional extensionality, choice and quotient soundness. No unproved mathematical hypothesis enters either claim.

[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d7b1172a938df013fcb897155647530647a337ec/FormalConjectures/ErdosProblems/1045.lean#L42-L84) specifies the general answer as an unknown function. The value comparison asks for its definition as well as the proofs. [Decode](Diameter/Decode.lean) filters a finite set of candidates obtained from real roots of rational polynomials and selects the greatest surviving value. The calculation never asks for the original supremum. The polynomials may be prohibitively large. [Solution](Solution.lean) also states the result with the product and supremum expanded. The geometry comparison is independent of any choice of answer function.

For every $n$ one real number field contains $M_n$, both coordinates of every site in one maximizer, and all its squared distances. The degree is at most $\max(3,2n(n-1)-1)^{2n+1}$. The field statement is existential. It does not place arbitrary translates of the configuration in a fixed field.

## Proof and verification

The [all-order proof](Diameter/Classification.lean) uses the [odd theorem](Diameter/OddSolution.lean), the small cases and the [even classification](Diameter/Unified.lean). The odd argument compares products along chord layers. For even sizes the proof first limits which pairs can be diameters. It then compares the remaining configurations and proves rigidity. Small sizes use exact certificates. From 128 points onward one analytic argument works for every even size. The algebraic value proof in [Exact](Diameter/Exact.lean) is separate and uniform in $n$.

The Lean and Mathlib versions are fixed by the toolchain and manifest. From this directory run

```sh
lake exe cache get
lake --offline --no-cache build +ValueChallenge +ValueProof
lake --offline --no-cache build +GeometryChallenge +GeometryProof
lake --offline --no-cache build +Diameter.AllOrders
lake --offline --no-cache --no-build --rehash build +Diameter.AllOrders
```

The default build covers the value comparison only. For the full build, choose a thread count appropriate for the machine. Before adding the comparison files we rebuilt all 2,742 modules under `Diameter.AllOrders` with an empty project cache and pinned external dependencies. A direct audit traversed 110,856 declarations. Separate checks printed the assumptions and types of 36 principal results. A separate optional serial `leanchecker --fresh` replay reached a 28-minute timeout without a verdict. The source build and term audit completed. These checks are distinct from Palomar verification and peer review.

## Relation to earlier work

Erdős, Herzog and Piranian posed the discriminant problem [in 1958, p. 143](https://users.renyi.hu/~p_erdos/1958-05.pdf#page=19). [Cambie, Decadt, Dong, Hu and Tang](https://arxiv.org/abs/2603.07088) proposed much of the geometry. [Hu](https://github.com/Rogerhu12/Erdos1045/tree/278303faeaad3d74b9e6eac8a82e2fe51e390a28) proved an eventual characterization, [Zhou](https://aixiv.online/abs/2612.04400) gives the odd case, and [Davis](https://itsdavis.com/solved-conjectures/results/erdos-1045-even/) gives structural results for large even orders. The [earlier version](https://github.com/spiderduckpig/erdos-1045/tree/c763fcf7746e9f1f19aed719b436b048a185b091/lean) of this development left finite geometric cases open. The present version includes those cases. It makes no claim of priority for the odd result. The formal proofs use different reductions in places from those in the manuscript. The numerical evaluator and supplementary asymptotic estimates are outside these comparisons.

Licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) and [formalization metadata](formalization.yaml).
