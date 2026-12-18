# Growth of the integer sequences in MathOverflow 449289

For $f(n)=(n^2+n+4)/2$, the [question](https://mathoverflow.net/questions/449289) asks for increasing integer sequences commuting with $f$, subject to $f(n)+1<g(n)<f(f(n))-1$. The lower bound forces superlinear growth and excludes fixed points.

**The proposed eight terms allow both possibilities for the cubic bound.** There are continuum many extensions with $g(n)=o(n^3)$ and continuum many with $\limsup g(n)/n^3=\infty$. In fact, **no solution, even with the prefix removed, is $\Theta(n^\alpha)$ for any real $\alpha$**.

## Construction

Start with $5,9,17,29,47,73,109,155$. Append either $156,157,158$ or $400,401,402$. Choose arbitrary independent bits $e_k$ for $k\ge4$. Since $f(4)=12$ and $f(k+1)-f(k)=k+1$, every subsequent index has a unique representation $f(k)+d$ with $k\ge4$ and $0\le d\le k$. Set

$$
g(f(k)+d)=f(g(k))+d+e_k\,\mathbf 1_{d>0}.
$$

Commutation holds at the start of each block and is immediate for $k=1,2,3$. Both seeds satisfy the required bounds, and $g(k)>f(k+1)$ for $4\le k\le11$. To propagate this stronger lower bound, put $n=f(k)+d$. Since $n+1\le f(k+1)<g(k)$, we have $g(n)\ge f(g(k))>f(n+1)$. For the upper bound, $g(k)+1<f(f(k))$ implies

$$
f(f(n))\ge f(f(f(k)))\ge f(g(k)+1)=f(g(k))+g(k)+1>g(n)+1.
$$

Each block increases strictly. Across adjacent blocks the starting values differ by at least $g(k)+1>k+1$, by strict increase at the earlier indices $k,k+1$. This suffices by strong induction, starting with $g(11)\le402<437=g(12)$.

Each bit is recovered as $g(f(k)+1)-g(f(k))-1$. Thus each family has the cardinality of all binary sequences, the upper bound being immediate from the cardinality of all integer sequences.

## Growth

For the first seed let $R(n)=4g(n)/n^3$. The recursion gives

$$
R(n)\le\frac{4(f(g(k))+k+1)}{f(k)^3}
\le R(k)^2+\frac{4R(k)}{k^3}+\frac{32k+96}{k^6}.
$$

For $5\le k\le11$ the maximum of the middle expression is $4544/4913$. For $12\le k\le16$ it is at most $4(f(442)+17)/80^3$. Both bounds are below $0.99$. For $k\ge17$, the right side with $R(k)\le0.99$ is at most $0.99^2+3.96/17^3+32/17^5+96/17^6<0.99$. Induction now gives $R(n)\le0.99$ for all $n\ge17$. Taking a limsup gives $0\le L\le L^2$ with $L<1$, so $L=0$.

For the second seed, use $2(f(x)+1)\le(x+1)^2$ for $x\ge5$ and $2f(y)\ge y^2$. Thus $S(x)=4g(x)/(x+1)^3$ satisfies $S(f(x))\ge S(x)^2$. Since $S(9)=8/5$, iterating from 9 proves the claim.

## A power law is impossible

For any solution, the bounds at 1 imply $g(1)\in\{5,6\}$. Put $T=f^{\circ 6}$. Choose the applicable row of the table and set $B=2^{p-q}$.

| Condition | $p/q$ | $(a,v)$ | $(d,w)$ | $\lfloor B T(v)^q/(T(a)+1)^p\rfloor$ | $\lfloor T(d)^p/(B(T(w)+1)^q)\rfloor$ |
|---|---:|---:|---:|---:|---:|
| $g(1)=5,\ g(2)\le9$ | $41/14$ | $(1,5)$ | $(2,9)$ | 101 | 4588 |
| $g(1)=5,\ g(2)\ge10$ | $3/1$ | $(2,10)$ | $(1,5)$ | 20 | 3 |
| $g(1)=6,\ g(2)\le11$ | $33/10$ | $(1,6)$ | $(2,11)$ | 5444 | 98729115 |
| $g(1)=6,\ g(2)\ge12$ | $27/8$ | $(2,12)$ | $(1,6)$ | 288 | 1512 |

All entries are obtained by integer arithmetic. The point of choosing $a,v,d,w$ is that $g(a)\ge v$ and $g(d)\le w$. Define

$$
U(x)=\frac{B g(x)^q}{(x+1)^p},\qquad D(x)=\frac{x^p}{B(g(x)+1)^q}.
$$

The two elementary estimates above, together with commutation, imply $U(f(x))\ge U(x)^2$ and $D(f(x))\ge D(x)^2$ when $x,g(x)\ge5$. The last two columns bound $U(T(a))$ and $D(T(d))$ from below, respectively. Both exceed 1. Iterating shows that $g(n)/n^{p/q}$ tends to infinity along one subsequence and to zero along another. The former rules out an upper bound by any constant times $n^\alpha$ for $\alpha\le p/q$, and the latter rules out a positive lower bound of that form for $\alpha\ge p/q$.

## Fractional iteration

Suppose $h$ maps positive reals to positive reals, commutes with $f$, and $h\circ h=f^{\circ3}$. No extension of the proposed prefix can even be comparable to $h$ up to fixed positive multiplicative constants on the integers. Indeed, at each fixed $n$, comparability along $f^{\circ j}(n)$ would force $g(n)=h(n)$. Two distinct positive starting values eventually yield iterates $y>x\ge4$, and $tf'(t)/f(t)\ge3/2$ for $t\ge4$ implies $f(y)/f(x)\ge(y/x)^{3/2}$ by integration. Their ratio therefore escapes every bound. But agreement would give $h(h(1))=g(5)=47$, whereas $f^{\circ3}(1)=38$. This also excludes obtaining such a sequence by rounding down $h$.

## Scope and verification

The [Math.SE discussion](https://math.stackexchange.com/a/4678901) describes the forward orbits. Prior local cardinality proofs are reported in the [discussion on PR 108425](https://github.com/lefttosolve2/open-math-agents/pull/108425). The [catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-449289.lean) concerns a finite prefix. The growth results here concern infinite sequences.

[Growth.lean](Growth.lean) uses Lean and Mathlib 4.33.1. It verifies both injections, the full sequence conditions, $4g(n)\le n^3$ for $n\ge17$ for the first family, unbounded cubic ratios for the second, and the two unbounded integer ratios in the power-law argument. The little-oh strengthening, interpretation in terms of real powers and fractional-iteration argument are mathematical deductions in this text.
