# GN25 partial results in Lean 4

The [original problem on the Goldbach research desk](https://www.goldbach.tech/?lang=zh#library?q=L-goldbach-gn25-square-prime-conic&lemma=L-goldbach-gn25-square-prime-conic) remains open. This independent repository provides a uniform partial result, finite proofs and restrictions on possible approaches.

For even $n\ge 262144$, seek $1\le h\le8$ and distinct prime endpoints $a,c$ with prime midpoint $b$ such that

$$
a^2+c^2=2b^2,\qquad n-a,\quad n+6h-b,\quad n+12h-c\quad\text{are prime}.
$$

The same $h$ is used in all three decompositions. The predicates are `GN25.Fixed.AtStep n h` for a given step and `GN25.Fixed.Instance n` for the existential choice.

## Results

* **Exactly three fixed steps on the first 65,536 inputs.** [Three.lean](Three.lean) proves `GN25.Range.exact_three`. For every even $n$ in $[262144,393214]$, at least one of **1, 3, 7** gives a solution with all six numbers prime. No fixed pair covers the interval. This determines the minimum size of a fixed step set on this interval. The theorem `GN25.Range.initial` gives the original predicate with this finite upper bound. Whether these three steps, or all eight, work for every larger input remains open here.
* **For every even input in the problem**, `GN25.Sieve.fourteen` in [Universal.lean](Universal.lean) gives at least **14 distinct tuples** $(h,a,b,c)$ satisfying the step bounds, endpoint inequality, primality of the three initial terms and the square identity. The three complements are pairwise distinct, at least 45 and coprime to $2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23$. They may be composite. Steps may repeat among the 14 tuples.
* **Exact minimum midpoint.** [Sharp.lean](Sharp.lean) proves `GN25.Peak.sharp`. For $n=227572619234$, the smallest possible $b$ across all eight steps is **4534021**, strictly greater than $2^{22}$. Equality occurs with $h=3$ and $(a,b,c)=(3325831,4534021,5482111)$. The complements are $227569293403,227568085231,227567137159$. The proof covers both orders of the endpoints and all $0<v<u<2130$ relevant to a smaller midpoint. It uses only the implication from primality to passing the rejection filters.
* `GN25.Short.every_pair_fails` proves that for **any** two fixed steps in the permitted range, there is an even $n$ between 262144 and 293794 with a solution, for which both chosen steps fail. Hence any fixed set of steps that could suffice for the full problem must contain at least three members.
* `GN25.Short.exactly_last_four` proves that the complete set of admissible steps for $n=284156$ is **5, 6, 7, 8**. For example, $h=5$ admits $(a,b,c)=(73,4057,5737)$.
* `GN25.Rough.sharp37`, `sharp43a` and `sharp43b` give sharp bounds for three particular inputs in the relaxation below.
* `GN25.Records.record*` proves 12 individual instances, including $4294967298$, $183606186284$ and $200000000000$. Each proof checks all six primes, the step bounds, the two distinct endpoints and the square identity. These individual instances complement the contiguous interval above.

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

The rejection filter needs only the implication from primality to acceptance. Positive examples use separate primality proofs. Larger numbers use Lucas certificates checked recursively. [GN25.lean](GN25.lean) contains all data for these finite results.

### How the uniform proof works

Two lists of rows handle the nonzero residue classes modulo 3. Either list works at residue zero. Each row passes a primality and identity check. Strictly increasing integer keys certify that rows are distinct. For each of the 385 residue combinations modulo 5, 7 and 11, the proof subtracts an upper bound on the number of rows that could be removed by each of 13, 17, 19 and 23. This counts possible losses conservatively even when they overlap. At least 14 rows remain for every input. Each one-bit indicator is stored in a base-4096 digit. Reduction modulo 4095 counts selected rows exactly, since each list contains fewer than 4095 rows.

### Checking the interval

[RangeA.lean](RangeA.lean) contains a small certificate checker and the first 16,384 inputs. [RangeB.lean](RangeB.lean), [RangeC.lean](RangeC.lean) and [RangeD.lean](RangeD.lean) supply the next three blocks. One small integer per input encodes a witness. Three bits specify the step minus one, the next bit the orientation, and the next nine bits the smaller parameter. The remaining bits encode the larger parameter. The checker validates the actual six numbers, the step restriction, the distinct endpoints and the square identity. It also proves the number of entries in each block. The two-step lower bound comes from the independent exhaustive checks in GN25.lean.

## Reproduce

Use Lean 4.36.0 and the Mathlib revision pinned in [lakefile.toml](lakefile.toml). From this branch, with elan and Git available, run

```sh
lake update
lake exe cache get
lake build GN25
lake env lean -j 4 Universal.lean
lake env lean -j 4 Sharp.lean
lake env lean -j 1 -o .lake/build/lib/lean/RangeA.olean RangeA.lean
lake env lean -j 1 -o .lake/build/lib/lean/RangeB.olean RangeB.lean
lake env lean -j 1 -o .lake/build/lib/lean/RangeC.olean RangeC.lean
lake env lean -j 1 -o .lake/build/lib/lean/RangeD.olean RangeD.lean
lake env lean -j 1 Three.lean
```

Allow several minutes for the kernel evaluations. The axiom reports should only reference subsets of `propext`, `Classical.choice` and `Quot.sound`. The source uses kernel reduction for finite computation. It requires no local search data, binaries from this repository or additional axioms.

## 中文摘要

原题仍待解决。对 262144 至 393214 的全部 65536 个偶数，已用 Lean 证明仅选步长 1、3、7 就足够，每组解中六个数均为素数。任意两个固定步长都无法覆盖整段，因此这一段最少需要三个固定步长。这一结论没有推广到全部更大输入。

对 227572619234，Lean 证明八种步长中可行中项的最小值恰为 4534021，超过 2 的 22 次方。对每个不小于 262144 的偶数，已证明至少有 14 个不同的步长与首项组合，满足三个首项均为素数、两端不同及平方关系。对应的三个余项互异、至少为 45，且都不含 23 以内的素因子。步长可以重复，余项仍可能是合数。

对允许的八个步长，任意固定选两个，总有一个原题有解的偶数使这两个步长都失败。特别地，284156 的可行步长恰为 5、6、7、8。另有三个指定输入的余项最小素因子精确界和十二组大数实例。所有结论的作用范围以各文件中的 Lean 定理为准。欢迎复查参数化、两个方向的穷举和素性证书。
