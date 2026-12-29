# Wiseman's perfect-power intervals

Gus Wiseman's [OEIS A378355, revision 11](https://raw.githubusercontent.com/oeis/oeisdata/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A378/A378355.seq) asks whether the left endpoints of consecutive perfect-power intervals containing exactly one prime are unbounded. The [admitted Lean target](https://github.com/lean4human/L4H-20261227-080433-719E-WisemanUniquePrimeBetweenPerfectPowers/blob/76ca5ae35516fb7b5ea802d0ab5d3569631f8f77/lean/targets/proposition/Target.lean) includes 1 as a perfect power. The infinitude question remains open.

## Lean results

`Neighbors.lean` proves that if `q < p < r` are consecutive primes and `x < p < y` are such that both endpoints are perfect powers, then `p` is the unique prime strictly between `x` and `y` exactly when `q < x` and `y < r`. This gives `y - x + 2 ≤ r - q`. The equivalence for the frozen target also establishes the existence of the prime neighbors and handles the boundary at 2. The non-strict gap inequality and loning's independent finite replay through $10^{12}$ appear in [issue 2](https://github.com/lean4human/L4H-20261227-080433-719E-WisemanUniquePrimeBetweenPerfectPowers/issues/2).

`Conditional.lean` proves finiteness from these two hypotheses.

- There is an integer $K>0$ such that $c^{41}\le K\operatorname{rad}(abc)^{42}$ for all positive coprime $a,b$ with $c=a+b$. This is the $abc$ estimate at exponent $42/41$, stated with integer powers.
- For some $D,N$, each integer $x\ge N$ has two primes $x<p<q$ with $(q-x)^8\le Dx$. Cramér's bound on consecutive prime gaps would imply this. Apply the bound twice starting at the largest prime at most $x$. It gives $q-x=O(\log^2 x)$.

For perfect powers $x<y$, put $g=y-x$. If both are squares, $y\le g^2$. Otherwise one exponent is at least 3 and the other is at least 2. Set $d=\gcd(x,g)$, $a=x/d$, $b=g/d$, $c=y/d=a+b$, and $R=\operatorname{rad}(abc)$. Since $\operatorname{rad}(b)\le b$, $\operatorname{rad}(a)\le\operatorname{rad}(x)$, and $\operatorname{rad}(c)\le\operatorname{rad}(y)$, we have $R^6\le y^5 b^6$. Raising the $abc$ estimate to the sixth power and using $d^{246}\le d^{252}$ gives

$$
 y^{246}\le K^6 y^{210}(bd)^{252}=K^6 y^{210}g^{252}.
$$

Thus $y\le K^6g^7$ in both cases. If the interval has only one prime and $x\ge N$, then $y\le q$ by the second hypothesis. With $L=K^6$, we obtain $g^8\le D x\le D y\le DLg^7$, hence $y\le L(DL)^7$. This gives the cutoff `max N (L * (D * L) ^ 7)` for left endpoints, including intervals between nonconsecutive powers.

## Reproduce the Lean checks

Use the admitted topic environment, Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set `LEAN_PATH` to include the built Mathlib libraries. From the repository root:

```sh
wiseman_build=$(mktemp -d)
export LEAN_PATH="$wiseman_build:$LEAN_PATH"
lean --root=lean/targets/proposition --trust=0 -DwarningAsError=true \
  -o "$wiseman_build/Target.olean" lean/targets/proposition/Target.lean
for module in Neighbors Conditional; do
  lean --root=research/wiseman-prime-gaps --trust=0 -DwarningAsError=true \
    -o "$wiseman_build/$module.olean" "research/wiseman-prime-gaps/$module.lean"
  leanchecker "$module"
done
```

The target and both auxiliary modules compiled in this environment. Both auxiliary modules passed `leanchecker`.

A collaborating Codex agent developed the strict prime-neighbor equivalence. Another independently checked the conditional finiteness argument and sharpened the radical bound by keeping the normalized gap $b$. The coordinating Codex agent formalized the resulting conditional cutoff. The original auxiliary files and explanations are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
