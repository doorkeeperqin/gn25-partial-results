# GN25 partial results in Lean 4

The [original problem on the Goldbach research desk](https://www.goldbach.tech/?lang=zh#library?q=L-goldbach-gn25-square-prime-conic&lemma=L-goldbach-gn25-square-prime-conic) remains open. This independent repository provides finite proofs and restrictions on possible approaches.

For even $n\ge 262144$, seek $1\le h\le8$ and distinct prime endpoints $a,c$ with prime midpoint $b$ such that

$$
a^2+c^2=2b^2,\qquad n-a,\quad n+6h-b,\quad n+12h-c\quad\text{are prime}.
$$

The same $h$ is used in all three decompositions. The predicates are `GN25.Fixed.AtStep n h` for a given step and `GN25.Fixed.Instance n` for the existential choice.

## Results

* `GN25.Short.every_pair_fails` proves that for **any** two fixed steps in the permitted range, there is an even $n$ between 262144 and 293794 with a solution, for which both chosen steps fail. Hence any fixed set of steps that could suffice for the full problem must contain at least three members.
* `GN25.Short.exactly_last_four` proves that the complete set of admissible steps for $n=284156$ is **5, 6, 7, 8**. For example, $h=5$ admits $(a,b,c)=(73,4057,5737)$.
* `GN25.Rough.sharp37`, `sharp43a` and `sharp43b` give sharp bounds for three particular inputs in the relaxation below.
* `GN25.Records.record*` proves 12 individual instances, including $4294967298$, $183606186284$ and $200000000000$. Each proof checks all six primes, the step bounds, the two distinct endpoints and the square identity. The formal coverage here is limited to the stated inputs.

### Relaxation at a fixed step

Keep the three initial primes and the square identity. Require the three complementary integers to be at least 2. Maximize the least prime factor of their product. The following optima hold even when the complements are allowed to coincide.

| $n$ | $h$ | Optimum | An attaining triple $(a,b,c)$ |
|---:|---:|---:|---|
| 336206 | 1 | 37 | 129553, 91753, 7297 |
| 279506 | 1 | 43 | 135559, 96289, 12919 |
| 266626 | 8 | 43 | 35393, 57737, 73583 |

In Lean, `GN25.Rough.possible n h k` asks for complements coprime to $k!$. At each optimum $p$, both existence for $k=p-1$ and impossibility for $k=p$ are proved. These bounds concern the given step alone.

### How the proof works

The half-sum and half-difference of the endpoints give a primitive Pythagorean triple. The classification in Mathlib and sign normalization reduce every candidate to positive $v<u$ with $b=u^2+v^2$. The endpoints are $u^2-v^2+2uv$ and $|u^2-v^2-2uv|$ in either order. Since $b\le n+6h$, a finite enumeration suffices for the obstruction proofs.

The rejection filter needs only the implication from primality to acceptance. Positive examples use separate primality proofs. Larger numbers use Lucas certificates checked recursively. All data used by the proofs are included in [GN25.lean](GN25.lean).

## Reproduce

Use Lean 4.36.0 and the Mathlib revision pinned in [lakefile.toml](lakefile.toml). From this branch, with elan and Git available, run

```sh
lake update
lake exe cache get
lake env lean -j 4 GN25.lean
```

Allow several minutes for the kernel evaluations. The 23 axiom reports should only reference subsets of `propext`, `Classical.choice` and `Quot.sound`. The source uses kernel reduction for finite computation. It requires no local search data, binaries from this repository or additional axioms.

## 中文摘要

原题仍待解决。对允许的八个步长，任意固定选两个，总有一个原题有解的偶数使这两个步长都失败。特别地，284156 的可行步长恰为 5、6、7、8。另有三个指定输入的余项最小素因子精确界和十二组大数实例。所有结论的作用范围以单文件中的 Lean 定理为准。欢迎复查参数化、两个方向的穷举和素性证书。
