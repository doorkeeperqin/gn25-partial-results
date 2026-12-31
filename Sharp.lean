import GN25

/-!
# An exact lower bound on the GN25 midpoint

At n = 227572619234, the minimum possible b over all eight steps is
4534021. The last theorem GN25.Peak.sharp proves both directions.

The negative direction uses the normal form from GN25.lean. Since
u^2 + v^2 < 4534021 forces u < 2130, finitely many stripes suffice.
The rejection filters use gcd tests against products of small positive
integers. They only need the proved implication from primality to
acceptance. The particular factors in the lists are checked within Lean.
For the positive direction, Lucas certificates prove all six primalities.
-/

namespace GN25.Peak
set_option maxRecDepth 8192
def smalls : List ℕ := [
  2,3,5,7,11,13,17,19,23,29,31,37,41,43,
  47,53,59,61,67,71,73,79,83,89,97,101,103,107,
  109,113,127,131,137,139,149,151,157,163,167,173,179,181,
  191,193,197,199,211,223,227,229,233,239,241,251,257,263,
  269,271,277,281,283,293,307,311,313,317,331,337,347,349,
  353,359,367,373,379,383,389,397,401,409,419,421,431,433,
  439,443,449,457,461,463,467,479,487,491,499,503,509,521,
  523,541,547,557,563,569,571,577,587,593,599,601,607,613,
  617,619,631,641,643,647,653,659,661,673,677,683,691,701,
  709,719,727,733,739,743,751,757,761,769,773,787,797,809,
  811,821,823,827,829,839,853,857,859,863,877,881,883,887,
  907,911,919,929,937,941,947,953,967,971,977,983,991,997,
  1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,
  1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,
  1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,
  1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,
  1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,
  1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,
  1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,
  1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,
  1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,
  1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,
  2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,
  2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,
  2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,
  2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,
  2467,2473,2477,2503,2521,2531,2539]
def extras : List ℕ := [
  2551,2609,2621,2633,2687,2689,2719,2767,2887,2917,2971,3001,3023,3089,
  3121,3163,3167,3217,3319,3329,3373,3407,3463,3529,3673,3833,3851,3923,
  4003,4049,4349,4519,4721,4871,4909,4951,5231,5449,5741,5879,6343,6871,
  6949,7109,7243,7487,8147,8273,8293,8317,8887,9227,9277,9533,9697,10093,
  10103,10391,10837,11131,11587,11867,11923,11981,12251,12457,13687,13967,14143,14327,
  15073,15277,15467,15787,16417,17707,17747,19919,20543,20887,21419,23293,23537,24923,
  25243,27091,28151,28393,28409,28643,29683,30931,31063,34883,38461,39551,39761,43781,
  47629,47837,53327,54709,55207,56431,67061,68539,83437,86011,86501,88339,94723,96337,
  100417,103591,105323,105359,108293,115319,130307,134443,153449,160807,162251,168491,169789,189467,
  198659,248243,251761,263941,291373,339761,388757,459703]

theorem small_ok : ∀ x ∈ smalls, 0 < x ∧ x ≤ 2540 := by decide +kernel
theorem extra_ok : ∀ x ∈ extras, 0 < x ∧ x ≤ 500000 := by decide +kernel
end GN25.Peak

namespace GN25.Peak
open GN25.Pratt GN25.Fixed
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

private theorem empty : ∀ n ∈ ([] : List ℕ), Nat.Prime n := by simp
private theorem more {x : ℕ} {xs : List ℕ} (p : Nat.Prime x) (ps : ∀ y ∈ xs, Nat.Prime y) :
    ∀ n ∈ x::xs, Nat.Prime n := by
  intro n h
  rcases List.mem_cons.mp h with e|m
  · exact e.symm ▸ p
  · exact ps n m

theorem p313 : Nat.Prime 313 := by decide +kernel
theorem p3 : Nat.Prime 3 := by decide +kernel
theorem p2 : Nat.Prime 2 := by decide +kernel
theorem p1879 : Nat.Prime 1879 := by
  exact certify 1879 6 [2, 3, 313] (by decide +kernel)
    (more p2 (more p3 (more p313 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p59 : Nat.Prime 59 := by decide +kernel
theorem p5 : Nat.Prime 5 := by decide +kernel
theorem p3325831 : Nat.Prime 3325831 := by
  exact certify 3325831 3 [2, 3, 5, 59, 1879] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p59 (more p1879 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p131 : Nat.Prime 131 := by decide +kernel
theorem p1049 : Nat.Prime 1049 := by
  exact certify 1049 3 [2, 2, 2, 131] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p131 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2099 : Nat.Prime 2099 := by
  exact certify 2099 2 [2, 1049] (by decide +kernel)
    (more p2 (more p1049 empty))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p25189 : Nat.Prime 25189 := by
  exact certify 25189 2 [2, 2, 3, 2099] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p2099 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4534021 : Nat.Prime 4534021 := by
  exact certify 4534021 2 [2, 2, 3, 3, 5, 25189] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p3 (more p5 (more p25189 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p557 : Nat.Prime 557 := by decide +kernel
theorem p4457 : Nat.Prime 4457 := by
  exact certify 4457 3 [2, 2, 2, 557] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p557 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p41 : Nat.Prime 41 := by decide +kernel
theorem p5482111 : Nat.Prime 5482111 := by
  exact certify 5482111 15 [2, 3, 5, 41, 4457] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p41 (more p4457 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p151 : Nat.Prime 151 := by decide +kernel
theorem p149 : Nat.Prime 149 := by decide +kernel
theorem p1214947 : Nat.Prime 1214947 := by
  exact certify 1214947 2 [2, 3, 3, 3, 149, 151] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p3 (more p149 (more p151 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p43 : Nat.Prime 43 := by decide +kernel
theorem p313456327 : Nat.Prime 313456327 := by
  exact certify 313456327 3 [2, 3, 43, 1214947] (by decide +kernel)
    (more p2 (more p3 (more p43 (more p1214947 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p11 : Nat.Prime 11 := by decide +kernel
theorem p227569293403 : Nat.Prime 227569293403 := by
  exact certify 227569293403 2 [2, 3, 11, 11, 313456327] (by decide +kernel)
    (more p2 (more p3 (more p11 (more p11 (more p313456327 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p13 : Nat.Prime 13 := by decide +kernel
theorem p24337 : Nat.Prime 24337 := by
  exact certify 24337 5 [2, 2, 2, 2, 3, 3, 13, 13] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p3 (more p3 (more p13 (more p13 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p146023 : Nat.Prime 146023 := by
  exact certify 146023 3 [2, 3, 24337] (by decide +kernel)
    (more p2 (more p3 (more p24337 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p205016293 : Nat.Prime 205016293 := by
  exact certify 205016293 2 [2, 2, 3, 3, 3, 13, 146023] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p3 (more p3 (more p13 (more p146023 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p37 : Nat.Prime 37 := by decide +kernel
theorem p227568085231 : Nat.Prime 227568085231 := by
  exact certify 227568085231 3 [2, 3, 5, 37, 205016293] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p37 (more p205016293 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1601 : Nat.Prime 1601 := by
  exact certify 1601 3 [2, 2, 2, 2, 2, 2, 5, 5] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p2 (more p2 (more p5 (more p5 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p389 : Nat.Prime 389 := by decide +kernel
theorem p6227891 : Nat.Prime 6227891 := by
  exact certify 6227891 2 [2, 5, 389, 1601] (by decide +kernel)
    (more p2 (more p5 (more p389 (more p1601 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p29 : Nat.Prime 29 := by decide +kernel
theorem p7 : Nat.Prime 7 := by decide +kernel
theorem p12642618731 : Nat.Prime 12642618731 := by
  exact certify 12642618731 2 [2, 5, 7, 29, 6227891] (by decide +kernel)
    (more p2 (more p5 (more p7 (more p29 (more p6227891 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p227567137159 : Nat.Prime 227567137159 := by
  exact certify 227567137159 6 [2, 3, 3, 12642618731] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p12642618731 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record227572619234 : Instance 227572619234 :=
  ⟨3,3325831,4534021,5482111,by decide,by decide,
    ⟨p3325831,by decide,p227569293403⟩,⟨p4534021,by decide,p227568085231⟩,
    ⟨p5482111,by decide,p227567137159⟩,by decide,by decide⟩
#print axioms record227572619234
end GN25.Peak

namespace GN25.Peak
open GN25.Fixed GN25.Short
set_option maxRecDepth 65536
set_option maxHeartbeats 25000000

def target : ℕ := 227572619234

def smallsN : ℕ := 0x11c52783251a187ba7f32cb5a30338611d27e318aa58769f160d80a0f33e7acff23861b419b3f33a02e3a9cea40692f480fbce6860deff60b8bedf291246f680f2a742b54c09a463bc568aff306ed132659f83a004beacf9a4ff5d3acd28cd1caa734465f0232d7c81210281d7b2240662d272261ac22f9024dc58ce3f1a1c510f4619bcaa1fe4b3248b17ca97a5e12d619fc757595ef325df3044744f330ff01a614a3dbd6f3f5db99395e1128e8162ace618badd4c2f5c2db9563cadbf9aab5d21881bb0ceb4ac80164379933bd2627be663d43a0dfb5ecc02029636c293263aea89602b44e6bae6553921d97dc37dd0957377f137e38794a2dc82125c29c4d1b60b87f14c7ecd2a13a3983d5d65dba749ddf918c2825f16e2768dfb80f2c7dbd936dce25b9f59fa85ea5000cb203a95a548fe7aeb4307bb410a5840ab66ea8b5abace89ace794c5da511505950d0f52e6710c2617b4ea0ab5317c99b0b50a1845ff265ff62134d4736c7fd7344aff534c343cecd72466e5392a59da892fb6c5c03462dbc6c915755399c71054db106eed67d8f899ccf5cde27787fa1e09ceb558a60038e7df5ee0b4370c205cb299d4105f9c3e26f28b414b57ec9e
theorem smallsEq : smallsN = smalls.prod := by decide +kernel

def extrasN : ℕ := 0x53fb3e02bd71a8b6ba4c375063e9349717244d8d61d4f7191036beeb34b77500067b46d74b235ac0c95a74c59b3f62d5a03f46c50d3c536b1d0fc3d41fb47dc87195f4fae188a4d618218e6e339c2613fd56d688029c210fbdfc20b0452902e5e64b13b1f48b115fb6beb193bc074d592b60f2ccaf4c35bcac5daecc6613a5618685edc97cfc81fa820cc60c75b464e343ef88092338bc2deca83675635e7f312cab69ebf52dfaf3f5313adc4668f6990c8e5d5a99f19c83749a04ed4392e786c6760e72f9dc082c0c648944a1313410ef34aa45b67520c53bbf0b5ce820ac884e5cdd8779acb4a60fdff995
theorem extrasEq : extrasN = extras.prod := by decide +kernel

def smallFilter (m : ℕ) : Bool :=
  if m ≤ 2540 then ok m else Nat.beq (Nat.gcd m smallsN) 1

def largeFilter (m : ℕ) : Bool :=
  smallFilter m && (decide (m ≤ 500000) || Nat.beq (Nat.gcd m extrasN) 1)

def triple (h a b c : ℕ) : Bool :=
  largeFilter (target-a) && largeFilter (target+6*h-b) &&
    largeFilter (target+12*h-c)

def possible (u v : ℕ) : Bool :=
  let m := u*u-v*v
  let w := 2*u*v
  let a := m+w
  let b := u*u+v*v
  let c := (m-w)+(w-m)
  Nat.blt b 4534021 && smallFilter b && smallFilter a && smallFilter c &&
    [1,2,3,4,5,6,7,8].any fun h => triple h a b c || triple h c b a

def stripe (i : ℕ) := clean (fun v => !possible i v) i



theorem filter_of_prime {D m : ℕ} {L : List ℕ} (p : m.Prime) (gt : D < m)
    (bound : ∀ x ∈ L, 0 < x ∧ x ≤ D) : Nat.beq (Nat.gcd m L.prod) 1 = true := by
  change (Nat.gcd m L.prod == 1) = true
  apply beq_iff_eq.mpr
  apply p.coprime_iff_not_dvd.mpr
  induction L with
  | nil => simpa using p.not_dvd_one
  | cons x xs ih =>
    rw [List.prod_cons]
    intro e
    rcases p.dvd_mul.mp e with a|b
    · obtain ⟨pos,le⟩ := bound x List.mem_cons_self
      have := Nat.le_of_dvd pos a
      omega
    · exact ih (fun y hy => bound y (List.mem_cons_of_mem _ hy)) b

theorem smallPrime {m : ℕ} (p : m.Prime) : smallFilter m = true := by
  unfold smallFilter
  split
  · exact ok_prime p
  next h => rw [smallsEq]; exact filter_of_prime p (Nat.lt_of_not_ge h) small_ok

theorem largePrime {m : ℕ} (p : m.Prime) : largeFilter m = true := by
  unfold largeFilter
  rw [smallPrime p, Bool.true_and, Bool.or_eq_true]
  by_cases h : m ≤ 500000
  · exact Or.inl (decide_eq_true h)
  · rw [extrasEq]; exact Or.inr (filter_of_prime p (Nat.lt_of_not_ge h) extra_ok)


def batch (lo hi : ℕ) := clean (fun j => stripe (lo+j)) (hi-lo)

theorem range_ok {lo hi u : ℕ} (cert : batch lo hi = true) (a : lo ≤ u) (b : u < hi) :
    stripe u = true := by
  have q := getClean (q:=fun j => stripe (lo+j)) cert (u-lo) (by omega)
  rwa [Nat.add_sub_of_le a] at q

theorem check0 : batch 0 489 = true := by decide +kernel
theorem check489 : batch 489 692 = true := by decide +kernel
theorem check692 : batch 692 848 = true := by decide +kernel
theorem check848 : batch 848 979 = true := by decide +kernel
theorem check979 : batch 979 1095 = true := by decide +kernel
theorem check1095 : batch 1095 1200 = true := by decide +kernel
theorem check1200 : batch 1200 1296 = true := by decide +kernel
theorem check1296 : batch 1296 1385 = true := by decide +kernel
theorem check1385 : batch 1385 1469 = true := by decide +kernel
theorem check1469 : batch 1469 1549 = true := by decide +kernel
theorem check1549 : batch 1549 1624 = true := by decide +kernel
theorem check1624 : batch 1624 1697 = true := by decide +kernel
theorem check1697 : batch 1697 1766 = true := by decide +kernel
theorem check1766 : batch 1766 1833 = true := by decide +kernel
theorem check1833 : batch 1833 1897 = true := by decide +kernel
theorem check1897 : batch 1897 1959 = true := by decide +kernel
theorem check1959 : batch 1959 2019 = true := by decide +kernel
theorem check2019 : batch 2019 2078 = true := by decide +kernel
theorem check2078 : batch 2078 2130 = true := by decide +kernel

theorem checked {u : ℕ} (lt : u < 2130) : stripe u = true := by
  by_cases e0 : u < 489
  · exact range_ok check0 (by omega) e0
  by_cases e489 : u < 692
  · exact range_ok check489 (by omega) e489
  by_cases e692 : u < 848
  · exact range_ok check692 (by omega) e692
  by_cases e848 : u < 979
  · exact range_ok check848 (by omega) e848
  by_cases e979 : u < 1095
  · exact range_ok check979 (by omega) e979
  by_cases e1095 : u < 1200
  · exact range_ok check1095 (by omega) e1095
  by_cases e1200 : u < 1296
  · exact range_ok check1200 (by omega) e1200
  by_cases e1296 : u < 1385
  · exact range_ok check1296 (by omega) e1296
  by_cases e1385 : u < 1469
  · exact range_ok check1385 (by omega) e1385
  by_cases e1469 : u < 1549
  · exact range_ok check1469 (by omega) e1469
  by_cases e1549 : u < 1624
  · exact range_ok check1549 (by omega) e1549
  by_cases e1624 : u < 1697
  · exact range_ok check1624 (by omega) e1624
  by_cases e1697 : u < 1766
  · exact range_ok check1697 (by omega) e1697
  by_cases e1766 : u < 1833
  · exact range_ok check1766 (by omega) e1766
  by_cases e1833 : u < 1897
  · exact range_ok check1833 (by omega) e1833
  by_cases e1897 : u < 1959
  · exact range_ok check1897 (by omega) e1897
  by_cases e1959 : u < 2019
  · exact range_ok check1959 (by omega) e1959
  by_cases e2019 : u < 2078
  · exact range_ok check2019 (by omega) e2019
  exact range_ok check2078 (by omega) lt
#print axioms checked
end GN25.Peak

namespace GN25.Peak
open GN25.Fixed GN25.Short
set_option maxHeartbeats 3500000

def feasible (b : ℕ) : Prop :=
  ∃ h a c : ℕ, 1 ≤ h ∧ h ≤ 8 ∧ Split target a ∧ Split (target+6*h) b ∧
    Split (target+12*h) c ∧ a ≠ c ∧ a^2+c^2 = 2*b^2

theorem example_witness : feasible 4534021 :=
  ⟨3,3325831,5482111,by decide,by decide,
   ⟨p3325831,by decide,p227569293403⟩,⟨p4534021,by decide,p227568085231⟩,
   ⟨p5482111,by decide,p227567137159⟩,by decide,by decide⟩

theorem lower (verified : ∀ {u : ℕ}, u < 2130 → stripe u = true) {b : ℕ}
    (sol : feasible b) : 4534021 ≤ b := by
  by_contra! lt
  obtain ⟨h,a,c,hl,hu,A,B,C,ne,q⟩ := sol
  let P := fun m x => Split m x ∧ (m = target+6*h → x < 4534021)
  have e : ∃ a b c : ℕ, P target a ∧ P (target+6*h) b ∧ P (target+12*h) c ∧
      a ≠ c ∧ a^2+c^2 = 2*b^2 :=
    ⟨a,b,c,⟨A, by omega⟩,⟨B, fun _ => lt⟩,⟨C, by omega⟩, ne, q⟩
  obtain ⟨u,v,_,uv,M,R⟩ := shape_rel (n:=target) (h:=h) P (fun hh => hh.1.1) e
  have le := M.2 rfl
  have bound : u < 2130 := by nlinarith
  let off := u*u-v*v
  let plus := 2*u*v
  let i := off+plus
  let j := u*u+v*v
  let k := (off-plus)+(plus-off)
  have f := getClean (q:=fun v => !possible u v) (verified bound) v uv
  have hh : h ∈ ([1,2,3,4,5,6,7,8] : List ℕ) := by simp; omega
  have t : possible u v = true := by
    change (Nat.blt j 4534021 && smallFilter j && smallFilter i && smallFilter k &&
      [1,2,3,4,5,6,7,8].any (fun r => triple r i j k || triple r k j i)) = true
    rw [Bool.and_eq_true]
    constructor
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq]
      rcases R with ⟨I,K⟩ | ⟨K,I⟩ <;>
        exact ⟨⟨⟨le,smallPrime M.1.1⟩,smallPrime I.1.1⟩,smallPrime K.1.1⟩
    · apply List.any_eq_true.mpr
      refine ⟨h,hh,?_⟩
      rw [Bool.or_eq_true]
      rcases R with ⟨I,K⟩ | ⟨K,I⟩
      · left
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨largePrime I.1.2.2,largePrime M.1.2.2⟩,largePrime K.1.2.2⟩
      · right
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨largePrime K.1.2.2,largePrime M.1.2.2⟩,largePrime I.1.2.2⟩
  simp [t] at f

theorem sharp : feasible 4534021 ∧ ∀ b : ℕ, feasible b → 4534021 ≤ b :=
  ⟨example_witness,fun _ => lower checked⟩
#print axioms sharp
end GN25.Peak
