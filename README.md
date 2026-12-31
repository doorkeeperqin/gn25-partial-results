# GN25 partial results in Lean 4

The [original problem on the Goldbach research desk](https://www.goldbach.tech/?lang=zh#library?q=L-goldbach-gn25-square-prime-conic&lemma=L-goldbach-gn25-square-prime-conic) remains open. This independent repository provides a uniform partial result, finite proofs and restrictions on possible approaches.

For even $n\ge 262144$, seek $1\le h\le8$ and distinct prime endpoints $a,c$ with prime midpoint $b$ such that

$$
a^2+c^2=2b^2,\qquad n-a,\quad n+6h-b,\quad n+12h-c\quad\text{are prime}.
$$

The same $h$ is used in all three decompositions. The predicates are `GN25.Fixed.AtStep n h` for a given step and `GN25.Fixed.Instance n` for the existential choice.

## Exact classification on the first 89,685 inputs

[Classification.lean](Classification.lean) proves the original six-prime predicate for every even $n$ in **[262144, 441512]**. A set of steps covers this interval if, for each input, at least one step in the set works. The step may depend on the input.

[AllSubsets.lean](AllSubsets.lean) proves a classification of all 256 fixed subsets. `GN25.Support.exactly_174` proves the criterion and total. `GN25.Support.sizes` gives the counts by cardinality. Bit $h-1$ selects step $h$.

| Fixed steps allowed | Subsets | Cover the whole interval |
| ---: | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 8 | 0 |
| 2 | 28 | 0 |
| 3 | 56 | 16 |
| 4 | 70 | 65 |
| 5 | 56 | 56 |
| 6 | 28 | 28 |
| 7 | 8 | 8 |
| 8 | 1 | 1 |
| **Total** | **256** | **174** |

**The sixteen covering triples** are (1,3,7), (1,4,7), (1,5,6), (1,5,7), (2,3,7), (2,4,5), (2,4,7), (3,5,7), (3,6,8), (4,5,7), (4,5,8), (4,6,7), (4,6,8), (4,7,8), (5,6,8), (5,7,8).

**The five failing four-step sets** are (1,2,3,4), (1,2,3,8), (1,2,7,8), (1,3,4,8), (1,6,7,8). Every set of five or more steps works throughout the interval. The minimum size of a covering set is three. For each individual even input, at least four distinct steps work. At 284156 exactly steps 5 through 8 work, so this last bound is sharp.

Each failing subset has an explicit obstruction at an input that is solvable with a different step. These exclusions persist on any interval containing this one. The positive coverage conclusions have the stated upper limit.

### Verification strategy

[StepSets.lean](StepSets.lean) and [Restrictions.lean](Restrictions.lean) use both orientations of the parametrization and show that each excluded step fails at the recorded input. [Hitting.lean](Hitting.lean) gives a checker for groups of actual working steps that meet each surviving triple. Hit1 through Hit11 partition the even inputs. Together they supply 269,203 witnesses. [Support.lean](Support.lean) reuses the same groups and Plus1 through Plus11 provide another 90,860 witnesses to cover every surviving mask. The two layers of the checker use the same input index. There are 11 blocks of each type, with the last block shortened to end exactly at 441512.

## Other results

* **Exactly three fixed steps on the first 65,536 inputs.** [Three.lean](Three.lean) proves `GN25.Range.exact_three`. For every even $n$ in $[262144,393214]$, at least one of **1, 3, 7** gives a solution with all six numbers prime. No fixed pair covers the interval. This determines the minimum size of a fixed step set on this interval. The theorem `GN25.Range.initial` gives the original predicate with this finite upper bound. The classification above extends this result to 441512.
* **For every even input in the problem**, `GN25.Sieve.Advanced.twenty_nine` in [Rise29.lean](Rise29.lean) gives at least **29 distinct tuples** $(h,a,b,c)$ satisfying the step bounds, endpoint inequality, primality of the three initial terms and the square identity. The three complements are pairwise distinct, at least 45 and coprime to $2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29$. They may be composite. Steps may repeat among the 29 tuples.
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

The stronger result uses [Chart29.lean](Chart29.lean) to check the packed masks against the original lists. For each list the kernel checks all 5,005 residue combinations modulo 5, 7, 11 and 13. It subtracts the maximum possible losses at 17, 19, 23 and 29, leaving at least 29 rows in every case. [Rise29.lean](Rise29.lean) applies this certificate to arbitrary even inputs and proves coprimality of the three complements with the product of all primes through 29.

### Checking the original 65,536-input certificate

[RangeA.lean](RangeA.lean) contains a small certificate checker and the first 16,384 inputs. [RangeB.lean](RangeB.lean), [RangeC.lean](RangeC.lean) and [RangeD.lean](RangeD.lean) supply the next three blocks. One small integer per input encodes a witness. Three bits specify the step minus one, the next bit the orientation, and the next nine bits the smaller parameter. The remaining bits encode the larger parameter. The checker validates the actual six numbers, the step restriction, the distinct endpoints and the square identity. It also proves the number of entries in each block. The two-step lower bound comes from the independent exhaustive checks in GN25.lean.

## Reproduce

Use Lean 4.36.0 and the Mathlib revision pinned in [lakefile.toml](lakefile.toml). From this branch, with elan and Git available, run

```sh
lake update
lake exe cache get
lake build GN25
lake env lean -j 1 -o .lake/build/lib/lean/Universal.olean Universal.lean
lake env lean -j 1 -o .lake/build/lib/lean/Chart29.olean Chart29.lean
lake env lean -j 1 Rise29.lean
lake env lean -j 4 Sharp.lean
lake env lean -j 1 -o .lake/build/lib/lean/RangeA.olean RangeA.lean
lake env lean -j 1 -o .lake/build/lib/lean/RangeB.olean RangeB.lean
lake env lean -j 1 -o .lake/build/lib/lean/RangeC.olean RangeC.lean
lake env lean -j 1 -o .lake/build/lib/lean/RangeD.olean RangeD.lean
lake env lean -j 1 Three.lean
lake env lean -j 1 -o .lake/build/lib/lean/StepSets.olean StepSets.lean
lake env lean -j 1 -o .lake/build/lib/lean/Restrictions.olean Restrictions.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hitting.olean Hitting.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit1.olean Hit1.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit2.olean Hit2.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit3.olean Hit3.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit4.olean Hit4.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit5.olean Hit5.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit6.olean Hit6.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit7.olean Hit7.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit8.olean Hit8.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit9.olean Hit9.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit10.olean Hit10.lean
lake env lean -j 1 -o .lake/build/lib/lean/Hit11.olean Hit11.lean
lake env lean -j 1 -o .lake/build/lib/lean/ClassCore.olean ClassCore.lean
lake env lean -j 1 -o .lake/build/lib/lean/Classification.olean Classification.lean
lake env lean -j 1 -o .lake/build/lib/lean/Support.olean Support.lean
lake env lean -j 1 -o .lake/build/lib/lean/MaskCore.olean MaskCore.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus1.olean Plus1.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus2.olean Plus2.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus3.olean Plus3.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus4.olean Plus4.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus5.olean Plus5.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus6.olean Plus6.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus7.olean Plus7.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus8.olean Plus8.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus9.olean Plus9.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus10.olean Plus10.lean
lake env lean -j 1 -o .lake/build/lib/lean/Plus11.olean Plus11.lean
lake env lean -j 1 -o .lake/build/lib/lean/AllSubsets.olean AllSubsets.lean
```

Run the commands in order. The full classification can take tens of minutes. Keeping one Lean process active at a time limits peak memory. All generated integer lists are checked by the proofs. The axiom reports should only reference subsets of `propext`, `Classical.choice` and `Quot.sound`. The source uses kernel reduction for finite computation. It requires no local search data, binaries from this repository or additional axioms.

## 中文摘要

原题仍待解决。现已逐个证明 262144 至 441512 的全部 89685 个偶数满足六个素数的原题。把允许的步长预先限定为八个步长的某个子集，256 个子集里有 174 个能覆盖整段。其中三步长组合恰有 16 个可行，四步长组合有 65 个可行，任选五个以上均可。每个输入至少有 4 个可用步长，284156 达到下界。区间之外仍待证明。

早期的独立证书另行保留。对 262144 至 393214 的全部 65536 个偶数，已用 Lean 证明仅选步长 1、3、7 就足够，每组解中六个数均为素数。任意两个固定步长都无法覆盖整段，因此这一段最少需要三个固定步长。这一结论没有推广到全部更大输入。

对 227572619234，Lean 证明八种步长中可行中项的最小值恰为 4534021，超过 2 的 22 次方。对每个不小于 262144 的偶数，已证明至少有 29 个不同的步长与首项组合，满足三个首项均为素数、两端不同及平方关系。对应的三个余项互异、至少为 45，且都不含 29 以内的素因子。步长可以重复，余项仍可能是合数。

对允许的八个步长，任意固定选两个，总有一个原题有解的偶数使这两个步长都失败。特别地，284156 的可行步长恰为 5、6、7、8。另有三个指定输入的余项最小素因子精确界和十二组大数实例。所有结论的作用范围以各文件中的 Lean 定理为准。欢迎复查参数化、两个方向的穷举和素性证书。
