# A finite formula for the maximum

Given $n$, set $s=2n+2$, $D=2n(n-1)+1$, and $d=D^s$. There are $2n+1$ output coordinates. The first records the ordered distance product and the remaining $2n$ record real and imaginary coordinates. The construction uses a further real variable only in the polynomial calculation. It requires at most two univariate polynomial computations per output coordinate. The intermediate lists have at most $d$ entries after each test.

## The polynomial

Write $z_i=(a_i,b_i)$, $r_{ij}=|z_i-z_j|^2$, $P=\prod_{i<j}r_{ij}$, and $L=\prod_{i<j}(r_{ij}-4)$. The objective is $P$ because each unordered pair occurs twice. The variables are $X=(w,v,a_0,b_0,\ldots)$, where $v$ is the value coordinate. Set

$$
G=(v-P)^2+|z_0|^2+(wL-1)^2.
$$

The middle term is zero for the empty configuration. The partial derivatives have degree at most $D$. For a linear observable $p$ in the output coordinates, form the following $s+1$ polynomials with formal parameters $T,Z$.

$$
Q_i = T^2 X_i^D+(1-T)(\partial_i G - T\mathbf 1_{i=v}),\qquad
U_p=T-Z+(1-T)p.
$$

Use monomials of degree at most $s(D-1)+\deg p$ as both row and column indices. For row $X^\alpha$, let $I=\{i:\alpha_i\ge D\}$. If $I$ is nonempty, put the coefficients of $\sum_{i\in I} X^{\alpha-D e_i}Q_i$ in the row. Otherwise use $X^\alpha U_p$. Take the determinant and take **the coefficient of the lowest power of $T$ with a nonzero polynomial in $Z$**. Call the resulting univariate polynomial $A_p$.

At $T=1,Z=0$ the matrix is diagonal with positive entries. Thus the determinant is nonzero. The variable $Z$ occurs only on rows with all exponents less than $D$. There are at most $D^s$ such rows. Consequently $A_p$ is nonzero and has degree at most $d$. The matrix order is at most $\binom{sD+1}{s}$.

## Why a common optimizer is detected

The proof perturbs the objective by minimizing

$$
t^2\sum_i X_i^{D+1}/(D+1)+(1-t)(G-tv)
$$

as $t$ decreases to zero. The proof confines the output variables to a compact set including feasibility and uses a growing bound for $w$. These restrictions are used only to prove the formula. For every strict feasible configuration anchored at zero there is a competitor with $v=P$ and $w=1/L$. Scaling a maximizer slightly inward provides strict competitors with values arbitrarily close to the maximum.

Comparison with each fixed competitor forces $G$ to zero, and every convergent subsequence of the output coordinates has limiting value equal to the maximum. The optimizing points are eventually interior. Indeed, at a diameter contact $L=0$, making the last penalty at least one. The coordinate bounds have slack, and the even power of $w$ excludes the growing cutoff. At these interior points all $Q_i$ vanish for $T=t$. With $Z=t+(1-t)p(X)$ the remaining row equations vanish as well. Evaluation of the monomials gives a nonzero null vector. Divide out the lowest power of $T$ and take the limit along the same output subsequence. This proves that one output tuple $x$ satisfies $A_p(p(x))=0$ for **every** observable $p$ used below. No convergence of $w$ and no isolated maximum are needed.

## Recovering the tuple

For a nonzero rational polynomial $p$ of degree $m$ put $h(p)=1+\sum_{j<m}|p_j|/|p_m|$. All its real roots have absolute value less than $h(p)$. For each coordinate use the root list of the corresponding $A_{X_i}$. To obtain a lower bound on distinct root gaps of a polynomial $p$, let $R=\mathbb Q[X]/(p)$ after making $p$ monic. Compute the characteristic polynomial of multiplication by $X\otimes 1-1\otimes X$ on $R\otimes_{\mathbb Q} R$. Its reverse $p^\ast$ annihilates $1/(a-b)$ for any two distinct roots $a,b$ of $p$, including when $p$ has repeated roots. Evaluation at the pair of roots proves the assertion before reversal by Cayley–Hamilton.

Take $H=1+\sum_i h(A_{X_i})$, $J=1+\sum_i h(A_{X_i}^\ast)$, $\delta=1/J$, $B=1+2HJ$. Process the coordinate list from last to first. Start with the empty tuple and packed value zero. At each step extend every surviving tuple with each root $x_i$ from the next coordinate list. Replace the packed value $a$ by $Ba+x_i$. Retain the extension precisely when this new number is a root of $A_p$, where $p$ is the corresponding linear form on the longer tuple.

Two different tuples on the same list of coordinates have packed values separated by more than $\delta$. This follows by induction. When the previous tuples are identical, use coordinate separation. Otherwise the new gap is greater than $B\delta-2H=\delta$. Thus at most $d$ tuples survive any test, and at most $d^2$ pairs are tested in any one extension. The common optimizer proved above survives every step.

Finally retain the tuples satisfying $v=P$, the anchor condition, and all $r_{ij}\le4$. Take the largest remaining $v$. This returns the exact answer. Every tuple tied at that value is optimal. The empty output fallback in the definition is unreachable.

The degree, matrix and list counts do not provide a bit-complexity bound. This procedure can involve very large rational coefficients and algebraic comparisons.
