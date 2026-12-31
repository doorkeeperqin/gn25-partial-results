import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
Partial results for L-goldbach-gn25-square-prime-conic.
The universal problem is open. See README.md for the precise scope.
-/

/- Parametrization and normalization for both orientations. -/

namespace GN25.Fixed

def Split (n p : ℕ) : Prop := p.Prime ∧ p ≤ n ∧ (n - p).Prime

def Instance (n : ℕ) : Prop :=
  ∃ h a b c : ℕ, 1 ≤ h ∧ h ≤ 8 ∧
    Split n a ∧ Split (n+6*h) b ∧ Split (n+12*h) c ∧
    a ≠ c ∧ a^2 + c^2 = 2*b^2

def left (u v : ℤ) : ℕ := (u^2 - v^2 + 2*u*v).natAbs
def mid (u v : ℤ) : ℕ := (u^2 + v^2).natAbs
def right (u v : ℤ) : ℕ := (u^2 - v^2 - 2*u*v).natAbs

theorem identity (u v : ℤ) :
    left u v ^ 2 + right u v ^ 2 = 2 * mid u v ^ 2 := by
  unfold left right mid
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq]
  ring

-- The half-sum and half-difference are relatively prime, since any common
-- divisor divides the two distinct prime endpoints.
theorem parametrize {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hne : a ≠ c) (he : a^2 + c^2 = 2*b^2) :
    ∃ u v : ℤ, left u v = a ∧ mid u v = b ∧ right u v = c := by
  have hp : a % 2 = c % 2 := by
    have hm : (a^2 + c^2) % 2 = 0 := by rw [he, Nat.mul_mod_right]
    rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod c] at hm
    rcases ha.eq_two_or_odd with h | h <;> rcases hc.eq_two_or_odd with h' | h' <;>
      simp [h, h'] at hm ⊢
  let x : ℤ := ((a : ℤ) + c) / 2
  let y : ℤ := ((a : ℤ) - c) / 2
  have hsum : x + y = (a : ℤ) := by unfold x y; omega
  have hsub : x - y = (c : ℤ) := by unfold x y; omega
  have hpy : PythagoreanTriple x y (b : ℤ) := by
    have H : (a : ℤ)^2 + (c : ℤ)^2 = 2 * (b : ℤ)^2 := by exact_mod_cast he
    rw [← hsum, ← hsub] at H
    unfold PythagoreanTriple
    linarith only [H]
  have hco : Int.gcd x y = 1 := by
    apply Nat.eq_one_of_dvd_coprimes ((Nat.coprime_primes ha hc).mpr hne)
    · apply Int.natCast_dvd_natCast.mp
      rw [← hsum]
      exact dvd_add (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y)
    · apply Int.natCast_dvd_natCast.mp
      rw [← hsub]
      exact dvd_sub (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y)
  obtain ⟨u, v, hl, hz, _, _⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpy, hco⟩
  refine ⟨u, v, ?_, ?_, ?_⟩
  · unfold left
    have H : u^2 - v^2 + 2*u*v = (a : ℤ) := by
      rcases hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith only [hsum, h₁, h₂]
    rw [H, Int.natAbs_natCast]
  · unfold mid
    rcases hz with h | h
    · rw [← h, Int.natAbs_natCast]
    · have hb' : (0 : ℤ) < b := by exact_mod_cast hb.pos
      nlinarith [sq_nonneg u, sq_nonneg v]
  · unfold right
    rcases hl with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have H : u^2 - v^2 - 2*u*v = (c : ℤ) := by linarith only [hsub,h₁,h₂]
      rw [H, Int.natAbs_natCast]
    · have H : u^2 - v^2 - 2*u*v = -(c : ℤ) := by linarith only [hsub,h₁,h₂]
      rw [H, Int.natAbs_neg, Int.natAbs_natCast]

private theorem normal_form (u v : ℤ) (hne : left u v ≠ right u v) :
    ∃ x y : ℤ, 0 < x ∧ y ≠ 0 ∧ -x < y ∧ y < x ∧
      left x y = left u v ∧ mid x y = mid u v ∧ right x y = right u v := by
  have nu : u ≠ 0 := by rintro rfl; simp [left,right] at hne
  have nv : v ≠ 0 := by rintro rfl; simp [left,right] at hne
  have ne : u ≠ v := by rintro rfl; simp [left,right] at hne
  have nm : u ≠ -v := by rintro rfl; simp [left,right] at hne
  by_cases c₁ : -u < v ∧ v < u
  · exact ⟨u,v,by omega,nv,c₁.1,c₁.2,rfl,rfl,rfl⟩
  by_cases c₂ : u < v ∧ v < -u
  · refine ⟨-u,-v,by omega,by omega,by omega,by omega,?_,?_,?_⟩ <;>
      simp [left,mid,right]
  by_cases c₃ : -v < u ∧ u < v
  · refine ⟨v,-u,by omega,by omega,by omega,by omega,?_,?_,?_⟩
    · unfold left
      rw [show v^2 - (-u)^2 + 2*v*(-u) = -(u^2-v^2+2*u*v) by ring,Int.natAbs_neg]
    · unfold mid; congr 1; ring
    · unfold right
      rw [show v^2 - (-u)^2 - 2*v*(-u) = -(u^2-v^2-2*u*v) by ring,Int.natAbs_neg]
  refine ⟨-v,u,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · unfold left
    rw [show (-v)^2 - u^2 + 2*(-v)*u = -(u^2-v^2+2*u*v) by ring,Int.natAbs_neg]
  · unfold mid; congr 1; ring
  · unfold right
    rw [show (-v)^2 - u^2 - 2*(-v)*u = -(u^2-v^2-2*u*v) by ring,Int.natAbs_neg]


def AtStep (n h : ℕ) : Prop :=
  ∃ a b c : ℕ, Split n a ∧ Split (n+6*h) b ∧ Split (n+12*h) c ∧
    a ≠ c ∧ a^2 + c^2 = 2*b^2

theorem shape_rel {n h : ℕ} (P : ℕ → ℕ → Prop)
    (prime : ∀ {m a}, P m a → a.Prime)
    (g : ∃ a b c : ℕ, P n a ∧ P (n+6*h) b ∧ P (n+12*h) c ∧
      a ≠ c ∧ a^2 + c^2 = 2*b^2) :
    ∃ u v : ℕ, 0 < v ∧ v < u ∧ P (n+6*h) (u*u+v*v) ∧
    let m := u*u-v*v
    let w := 2*u*v
    let a := m+w
    let c := (m-w)+(w-m)
    ((P n a ∧ P (n+12*h) c) ∨ (P n c ∧ P (n+12*h) a)) := by
  obtain ⟨a,b,c,A,B,C,ne,E⟩ := g
  obtain ⟨s,t,l,k,r⟩ := parametrize (prime A) (prime B) (prime C) ne E
  obtain ⟨x,y,hx,hy,lo,hi,L,K,R⟩ := normal_form s t (by rwa [l,r])
  let u := x.natAbs
  let v := y.natAbs
  have ux : (u : ℤ) = x := by unfold u; omega
  have pv : 0 < v := by unfold v; omega
  have lt : v < u := by unfold v u; omega
  have ml : v*v ≤ u*u := Nat.mul_le_mul lt.le lt.le
  have alt : y = (v : ℤ) ∨ y = -(v : ℤ) := by unfold v; omega
  have bm : u*u + v*v = b := by
    rw [← k,← K,← ux]
    have aux : (u*u+v*v) = mid u v := by
      unfold mid
      rw [pow_two,pow_two,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,Int.natAbs_natCast]
    rcases alt with h | h <;> rw [h]
    · exact aux
    · unfold mid at *
      rwa [neg_sq]
  refine ⟨u,v,pv,lt,bm.symm ▸ B,?_⟩
  have ma : (((u*u-v*v+2*u*v : ℕ) : ℤ)).natAbs = u*u-v*v+2*u*v := Int.natAbs_natCast _
  have mc : ((↑(u*u-v*v) : ℤ) - ↑(2*u*v)).natAbs =
      (u*u-v*v-2*u*v)+(2*u*v-(u*u-v*v)) := by omega
  have ls := L.trans l
  have rs := R.trans r
  rw [← ux] at ls rs
  unfold left at ls
  unfold right at rs
  rw [Nat.cast_add,Nat.cast_sub ml] at ma
  rw [Nat.cast_sub ml] at mc
  push_cast at ma mc
  rcases alt with e | e
  · rw [e,pow_two,pow_two,ma] at ls
    rw [e,pow_two,pow_two,mc] at rs
    exact Or.inl ⟨ls.symm ▸ A,rs.symm ▸ C⟩
  · rw [e,neg_sq,pow_two,pow_two,mul_neg,← sub_eq_add_neg,mc] at ls
    rw [e,neg_sq,pow_two,pow_two,mul_neg,sub_neg_eq_add,ma] at rs
    exact Or.inr ⟨ls.symm ▸ A,rs.symm ▸ C⟩

theorem shape {n h : ℕ} (g : AtStep n h) :
    ∃ u v : ℕ, 0 < v ∧ v < u ∧ Split (n+6*h) (u*u+v*v) ∧
    let m := u*u-v*v
    let w := 2*u*v
    let a := m+w
    let c := (m-w)+(w-m)
    ((Split n a ∧ Split (n+12*h) c) ∨ (Split n c ∧ Split (n+12*h) a)) :=
  shape_rel (n:=n) (h:=h) Split (fun t => t.1) g

#print axioms shape
end GN25.Fixed

/- Finite obstruction table. The primality filter only needs the forward implication. -/

namespace GN25.Short
def ok (n : ℕ) : Bool :=
  if n ≤ 550 then decide n.Prime else Nat.beq (Nat.gcd n (Nat.factorial 550)) 1

theorem ok_prime {n : ℕ} (p : n.Prime) : ok n = true := by
  unfold ok
  split
  · exact decide_eq_true p
  next h =>
    change (Nat.gcd n (Nat.factorial 550) == 1) = true
    have rel := p.coprime_iff_not_dvd.mpr
      (show ¬n ∣ Nat.factorial 550 by
        intro d
        exact h ((p.dvd_factorial).mp d))
    exact beq_iff_eq.mpr rel

def starts (a b c : ℕ) : Bool := ok b && ok a && ok c
def pair (n h a b c : ℕ) : Bool := ok (n-a) && ok (n+6*h-b) && ok (n+12*h-c)

def traps : List (ℕ × List ℕ) := [
  (262756,[1,2,3,8]), (278666,[1,6,7,8]), (268714,[3,5,6]), (280346,[2,4,6]),
  (283004,[2,5,7]), (287996,[1,4,5]), (293794,[3,4,7]), (262414,[4,8]),
  (262418,[5,8]), (284156,[1,2,3,4])]

def escape (a b c : ℕ) : Bool := traps.any fun T =>
  T.2.any fun h => pair T.1 h a b c || pair T.1 h c b a

def hit (u v : ℕ) : Bool :=
  let m := u*u-v*v
  let w := 2*u*v
  let a := m+w
  let b := u*u+v*v
  let c := (m-w)+(w-m)
  decide (0 < v ∧ v < u ∧ b ≤ 293842) && starts a b c && escape a b c


def clean (q : ℕ → Bool) : ℕ → Bool
| 0 => true
| k+1 => q k && clean q k

theorem getClean {q : ℕ → Bool} {M : ℕ} (all : clean q M = true) (k : ℕ) (hk : k < M) :
    q k = true := by
  induction M with
  | zero => omega
  | succ m ih =>
    rw [clean,Bool.and_eq_true] at all
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with h|h
    · exact h.symm ▸ all.1
    · exact ih all.2 h

def fast (u : ℕ) := clean (fun v => !hit u v) u
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

theorem confirm : clean fast 543 = true := by decide +kernel

theorem no_hit : ∀ u v : Fin 543, hit u.val v.val = false := by
  intro u v
  by_cases e : v.val < u.val
  · have eq := getClean (q:=fun k => !hit u.val k) (getClean confirm u.val u.isLt) v.val e
    simpa using eq
  · simp [hit,e]
#print axioms no_hit
#print axioms ok_prime
end GN25.Short

/- Kernel-checked coverage of all pairs of admissible steps. -/

namespace GN25.Short
open GN25.Fixed

theorem bounds : ∀ t ∈ traps, 262144 ≤ t.1 ∧ t.1 % 2 = 0 ∧ t.1 ≤ 293794 ∧
    ∀ h ∈ t.2, 1 ≤ h ∧ h ≤ 8 := by decide +kernel

theorem blocked {n h : ℕ} {hs : List ℕ} (T : (n,hs) ∈ traps) (H : h ∈ hs) :
    ¬ AtStep n h := by
  intro S
  have hn : n ≤ 293794 := (bounds _ T).2.2.1
  have hh : h ≤ 8 := ((bounds _ T).2.2.2 h H).2
  obtain ⟨u,v,pv,lt,B,R⟩ := shape S
  let m := u*u-v*v
  let w := 2*u*v
  let a := m+w
  let c := (m-w)+(w-m)
  let b := u*u+v*v
  have hb : u*u+v*v ≤ n+6*h := B.2.1
  have hb' : b ≤ 293842 := by unfold b; omega
  have le : u < 543 := by nlinarith
  have hit' : hit u v = false := no_hit ⟨u,le⟩ ⟨v,by omega⟩
  have yes : hit u v = true := by
    change (decide (0 < v ∧ v < u ∧ b ≤ 293842) && starts a b c && escape a b c) = true
    rw [decide_eq_true (show 0 < v ∧ v < u ∧ b ≤ 293842 from ⟨pv,lt,hb'⟩),Bool.true_and]
    rw [Bool.and_eq_true]
    constructor
    · rcases R with ⟨A,C⟩|⟨C,A⟩ <;>
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok_prime B.1,ok_prime A.1⟩,ok_prime C.1⟩
    · apply List.any_eq_true.mpr
      refine ⟨(n,hs),T,List.any_eq_true.mpr ⟨h,H,?_⟩⟩
      change (pair n h a b c || pair n h c b a) = true
      rw [Bool.or_eq_true]
      rcases R with ⟨A,C⟩|⟨C,A⟩
      · left
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok_prime A.2.2,ok_prime B.2.2⟩,ok_prime C.2.2⟩
      · right
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok_prime C.2.2,ok_prime B.2.2⟩,ok_prime A.2.2⟩
  rw [hit'] at yes
  exact Bool.false_ne_true yes

theorem pairs : ∀ i j : Fin 9, 1 ≤ i.val → 1 ≤ j.val →
    traps.any (fun T => decide (i.val ∈ T.2 ∧ j.val ∈ T.2)) = true := by decide +kernel

theorem no_fixed_two (i j : ℕ) (a : 1 ≤ i) (b : i ≤ 8) (c : 1 ≤ j) (d : j ≤ 8) :
    ∃ n ≥ 262144, n % 2 = 0 ∧ n ≤ 293794 ∧ ¬AtStep n i ∧ ¬AtStep n j := by
  obtain ⟨⟨n,hs⟩,T,E⟩ := List.any_eq_true.mp (pairs ⟨i,by omega⟩ ⟨j,by omega⟩ a c)
  have e : i ∈ hs ∧ j ∈ hs := of_decide_eq_true E
  have g := bounds _ T
  exact ⟨n,g.1,g.2.1,g.2.2.1,blocked T e.1,blocked T e.2⟩

#print axioms no_fixed_two
end GN25.Short

/- A sufficient test for the smaller prime witnesses. -/
namespace GN25.Cluster

def VerifiedPrime (n : ℕ) : Prop :=
  if n ≤ 640 then n.Prime else n < 400000 ∧ Nat.gcd n (Nat.factorial 640) = 1
instance (n : ℕ) : Decidable (VerifiedPrime n) := by unfold VerifiedPrime; infer_instance
theorem VerifiedPrime.prime {n : ℕ} (h : VerifiedPrime n) : n.Prime := by
  unfold VerifiedPrime at h
  split at h
  · exact h
  next hl =>
    by_contra hn
    have m := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have fac := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have small : n.minFac ≤ 640 := by nlinarith [h.1]
    exact Nat.not_coprime_of_dvd_of_dvd fac (Nat.minFac_dvd _) (Nat.dvd_factorial (by omega) small) h.2

end GN25.Cluster

/- Positive certificates for the inputs that rule out fixed steps. -/
namespace GN25.Short
open GN25.Fixed GN25.Cluster
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem checked_split {n a : ℕ} (l : VerifiedPrime a) (m : a ≤ n) (r : VerifiedPrime (n-a)) :
    Split n a := ⟨l.prime,m,r.prime⟩

theorem works262756_4 : AtStep 262756 4 := by
  refine ⟨7583,25097,34673,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works278666_2 : AtStep 278666 2 := by
  refine ⟨17239,14149,10159,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works268714_1 : AtStep 268714 1 := by
  refine ⟨64793,56477,46703,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works280346_1 : AtStep 280346 1 := by
  refine ⟨185569,132049,20929,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works283004_1 : AtStep 283004 1 := by
  refine ⟨60127,51517,41143,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works287996_2 : AtStep 287996 2 := by
  refine ⟨30553,28597,26497,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works293794_1 : AtStep 293794 1 := by
  refine ⟨191,149,89,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works262414_1 : AtStep 262414 1 := by
  refine ⟨23561,16661,239,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works262418_1 : AtStep 262418 1 := by
  refine ⟨6577,4813,1753,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works284156_5 : AtStep 284156 5 := by
  refine ⟨73,4057,5737,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works284156_6 : AtStep 284156 6 := by
  refine ⟨43063,57373,68767,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works284156_7 : AtStep 284156 7 := by
  refine ⟨65479,129529,171079,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem works284156_8 : AtStep 284156 8 := by
  refine ⟨7,73,103,?_,?_,?_,by decide,by decide⟩
  all_goals exact checked_split (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem admits {n h : ℕ} (a : 1 ≤ h) (b : h ≤ 8) (w : AtStep n h) : Instance n := by
  obtain ⟨x,y,z,E⟩ := w
  exact ⟨h,x,y,z,a,b,E⟩

theorem all_examples_work : ∀ t ∈ traps, Instance t.1 := by
  simp only [traps,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨admits (by decide) (by decide) works262756_4,
    admits (by decide) (by decide) works278666_2,
    admits (by decide) (by decide) works268714_1,
    admits (by decide) (by decide) works280346_1,
    admits (by decide) (by decide) works283004_1,
    admits (by decide) (by decide) works287996_2,
    admits (by decide) (by decide) works293794_1,
    admits (by decide) (by decide) works262414_1,
    admits (by decide) (by decide) works262418_1,
    admits (by decide) (by decide) works284156_5⟩

theorem every_pair_fails (i j : ℕ) (a : 1 ≤ i) (b : i ≤ 8) (c : 1 ≤ j) (d : j ≤ 8) :
    ∃ n ≥ 262144, n % 2 = 0 ∧ n ≤ 293794 ∧ Instance n ∧ ¬AtStep n i ∧ ¬AtStep n j := by
  obtain ⟨⟨n,hs⟩,T,E⟩ := List.any_eq_true.mp (pairs ⟨i,by omega⟩ ⟨j,by omega⟩ a c)
  have e : i ∈ hs ∧ j ∈ hs := of_decide_eq_true E
  have g := bounds _ T
  exact ⟨n,g.1,g.2.1,g.2.2.1,all_examples_work _ T,blocked T e.1,blocked T e.2⟩

theorem exactly_last_four {h : ℕ} (lo : 1 ≤ h) (hi : h ≤ 8) :
    AtStep 284156 h ↔ 5 ≤ h := by
  constructor
  · intro g
    by_contra bad
    have e : h ∈ ([1,2,3,4] : List ℕ) := by simp; omega
    exact blocked (n:=284156) (by decide +kernel) e g
  · intro good
    rcases (show h=5 ∨ h=6 ∨ h=7 ∨ h=8 by omega) with rfl|rfl|rfl|rfl
    · exact works284156_5
    · exact works284156_6
    · exact works284156_7
    · exact works284156_8

#print axioms every_pair_fails
#print axioms exactly_last_four
end GN25.Short

/- Three finite obstructions for the relaxed condition. -/
namespace GN25.Rough
open GN25.Short

def test (k x : ℕ) : Bool := decide (2 ≤ x) && (Nat.gcd x (Nat.factorial k) == 1)
def check (n h k a b c : ℕ) : Bool := test k (n-a) && test k (n+6*h-b) && test k (n+12*h-c)
def targets : List (ℕ × ℕ × ℕ) := [(336206,1,37),(279506,1,43),(266626,8,43)]
def escapeAt (a b c : ℕ) := targets.any fun t =>
   check t.1 t.2.1 t.2.2 a b c || check t.1 t.2.1 t.2.2 c b a
def candidate (u v : ℕ) : Bool :=
  let m := u*u-v*v
  let w := 2*u*v
  let a := m+w
  let b := u*u+v*v
  let c := (m-w)+(w-m)
  decide (0 < v ∧ b ≤ 336212) && starts a b c && escapeAt a b c

def allRows (u : ℕ) := clean (fun v => !candidate u v) u
set_option maxRecDepth 131072 in
set_option maxHeartbeats 12000000 in
theorem checked : clean allRows 580 = true := by decide +kernel

theorem reject {u v : ℕ} (hu : u < 580) (hv : v < u) : candidate u v = false := by
  have e := getClean (q:=fun v => !candidate u v) (getClean checked u hu) v hv
  simpa using e

#print axioms reject
end GN25.Rough

/- Lower and upper bounds at the same inputs. -/

namespace GN25.Rough
open GN25.Short GN25.Fixed GN25.Cluster

def good (k n a : ℕ) := Nat.Prime a ∧ a ≤ n ∧ 2 ≤ n-a ∧ Nat.gcd (n-a) (Nat.factorial k) = 1
def possible (n h k : ℕ) : Prop :=
   ∃ a b c : ℕ, good k n a ∧ good k (n+6*h) b ∧ good k (n+12*h) c ∧
     a ≠ c ∧ a^2 + c^2 = 2*b^2

theorem valid {n h k a b c : ℕ} (A : good k n a) (B : good k (n+6*h) b)
    (C : good k (n+12*h) c) : check n h k a b c = true := by
  simp only [check,test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨A.2.2.1,A.2.2.2⟩,⟨B.2.2.1,B.2.2.2⟩⟩,⟨C.2.2.1,C.2.2.2⟩⟩

theorem too_far {n h k : ℕ} (t : (n,h,k) ∈ targets) : ¬possible n h k := by
  intro f
  have bd : ∀ s ∈ targets, s.1 + 6*s.2.1 ≤ 336212 := by decide +kernel
  have le : n + 6*h ≤ 336212 := bd _ t
  obtain ⟨u,v,pv,lt,B,R⟩ := shape_rel (n:=n) (h:=h) (good k) (fun i => i.1) f
  have mids : u*u+v*v ≤ 336212 := le_trans B.2.1 le
  have small : u < 580 := by nlinarith
  have neg := reject small lt
  let m := u*u-v*v
  let w := 2*u*v
  let a := m+w
  let c := (m-w)+(w-m)
  let b := u*u+v*v
  have pos : candidate u v = true := by
    change (decide (0 < v ∧ b ≤ 336212) && starts a b c && escapeAt a b c) = true
    rw [decide_eq_true (show 0 < v ∧ b ≤ 336212 from ⟨pv,mids⟩),Bool.true_and,Bool.and_eq_true]
    constructor
    · rcases R with ⟨A,C⟩|⟨C,A⟩ <;>
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok_prime B.1,ok_prime A.1⟩,ok_prime C.1⟩
    · apply List.any_eq_true.mpr
      refine ⟨(n,h,k),t,?_⟩
      change (check n h k a b c || check n h k c b a) = true
      rw [Bool.or_eq_true]
      rcases R with ⟨A,C⟩|⟨C,A⟩
      · exact Or.inl (valid A B C)
      · exact Or.inr (valid C B A)
  rw [neg] at pos
  exact Bool.false_ne_true pos

theorem accept {k n a : ℕ} (ha : VerifiedPrime a) (d : a ≤ n ∧ 2 ≤ n-a ∧ Nat.gcd (n-a) (Nat.factorial k) = 1) :
    good k n a := ⟨ha.prime,d⟩

set_option maxRecDepth 8192
theorem sharp37 : possible 336206 1 36 ∧ ¬possible 336206 1 37 := by
  refine ⟨⟨129553,91753,7297,?_,?_,?_,?_,?_⟩, too_far (by decide +kernel)⟩
  all_goals first | exact accept (by decide +kernel) (by decide +kernel) | decide +kernel

theorem sharp43a : possible 279506 1 42 ∧ ¬possible 279506 1 43 := by
  refine ⟨⟨135559,96289,12919,?_,?_,?_,?_,?_⟩, too_far (by decide +kernel)⟩
  all_goals first | exact accept (by decide +kernel) (by decide +kernel) | decide +kernel

theorem sharp43b : possible 266626 8 42 ∧ ¬possible 266626 8 43 := by
  refine ⟨⟨35393,57737,73583,?_,?_,?_,?_,?_⟩, too_far (by decide +kernel)⟩
  all_goals first | exact accept (by decide +kernel) (by decide +kernel) | decide +kernel

#print axioms sharp37
#print axioms sharp43a
#print axioms sharp43b
end GN25.Rough

/- Lucas certificates for larger primes. -/
namespace GN25.Pratt

def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let b := residue p a k (n/2)
    (b*b*(if n%2 = 0 then 1 else a)) % p

theorem residue_val (p a k n : ℕ) (le : n < 2^k) :
    (residue p a k n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using le
    simp [hn,residue]
  | succ k ih =>
    rw [pow_succ] at le
    have q := ih (n/2) (by omega)
    rw [residue, ZMod.natCast_mod, Nat.cast_mul,Nat.cast_mul,q,
        ← pow_add]
    split
    next e =>
      rw [Nat.cast_one,mul_one]
      congr 1
      omega
    next e =>
      rw [← pow_succ]
      congr 1
      omega

theorem factor {q : ℕ} (h : q.Prime) (xs : List ℕ) (ps : ∀ x ∈ xs, Nat.Prime x) (d : q ∣ xs.prod) :
    q ∈ xs := by
  induction xs with
  | nil =>
    simp only [List.prod_nil] at d
    exact (h.not_dvd_one d).elim
  | cons x xs ih =>
    rw [List.prod_cons] at d
    rcases h.dvd_mul.mp d with l|r
    · have p := ps x (by simp)
      have e := (Nat.prime_dvd_prime_iff_eq h p).mp l
      simp [e]
    · exact List.mem_cons_of_mem _ (ih (fun y hy => ps y (by simp [hy])) r)

theorem certify (p a : ℕ) (xs : List ℕ) (hp : 1 < p ∧ p < 2^48)
    (ps : ∀ x ∈ xs, Nat.Prime x) (d : p-1 = xs.prod)
    (one : residue p a 48 (p-1) = 1)
    (check : ∀ q ∈ xs, residue p a 48 ((p-1)/q) ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← residue_val p a 48 _ (by omega),one,Nat.cast_one]
  intro q hq dq
  have m := factor hq xs ps (d ▸ dq)
  have e : (p-1)/q < 2^48 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp.1⟩
  intro eq
  rw [← residue_val p a 48 _ e] at eq
  apply check q m
  have v := congrArg ZMod.val eq
  rw [ZMod.val_natCast,ZMod.val_one] at v
  have bd : residue p a 48 ((p-1)/q) < p := by
    rw [residue]
    exact Nat.mod_lt _ (by omega)
  rwa [Nat.mod_eq_of_lt bd] at v
#print axioms certify
end GN25.Pratt

/- Twelve isolated positive instances. No assertion about the intervening inputs. -/
namespace GN25.Records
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

theorem p107 : Nat.Prime 107 := by decide +kernel
theorem p2 : Nat.Prime 2 := by decide +kernel
theorem p857 : Nat.Prime 857 := by
  exact certify 857 3 [2, 2, 2, 107] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p107 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p31 : Nat.Prime 31 := by decide +kernel
theorem p3 : Nat.Prime 3 := by decide +kernel
theorem p1117 : Nat.Prime 1117 := by
  exact certify 1117 2 [2, 2, 3, 3, 31] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p3 (more p31 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p17 : Nat.Prime 17 := by decide +kernel
theorem p13 : Nat.Prime 13 := by decide +kernel
theorem p1327 : Nat.Prime 1327 := by
  exact certify 1327 3 [2, 3, 13, 17] (by decide +kernel)
    (more p2 (more p3 (more p13 (more p17 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p19 : Nat.Prime 19 := by decide +kernel
theorem p11 : Nat.Prime 11 := by decide +kernel
theorem p5 : Nat.Prime 5 := by decide +kernel
theorem p261251 : Nat.Prime 261251 := by
  exact certify 261251 2 [2, 5, 5, 5, 5, 11, 19] (by decide +kernel)
    (more p2 (more p5 (more p5 (more p5 (more p5 (more p11 (more p19 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p137 : Nat.Prime 137 := by decide +kernel
theorem p4294966441 : Nat.Prime 4294966441 := by
  exact certify 4294966441 11 [2, 2, 2, 3, 5, 137, 261251] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p5 (more p137 (more p261251 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p673 : Nat.Prime 673 := by decide +kernel
theorem p7 : Nat.Prime 7 := by decide +kernel
theorem p103643 : Nat.Prime 103643 := by
  exact certify 103643 2 [2, 7, 11, 673] (by decide +kernel)
    (more p2 (more p7 (more p11 (more p673 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p14510021 : Nat.Prime 14510021 := by
  exact certify 14510021 2 [2, 2, 5, 7, 103643] (by decide +kernel)
    (more p2 (more p2 (more p5 (more p7 (more p103643 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p37 : Nat.Prime 37 := by decide +kernel
theorem p4294966217 : Nat.Prime 4294966217 := by
  exact certify 4294966217 3 [2, 2, 2, 37, 14510021] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p37 (more p14510021 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p23 : Nat.Prime 23 := by decide +kernel
theorem p1151 : Nat.Prime 1151 := by
  exact certify 1151 17 [2, 5, 5, 23] (by decide +kernel)
    (more p2 (more p5 (more p5 (more p23 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p6907 : Nat.Prime 6907 := by
  exact certify 6907 2 [2, 3, 1151] (by decide +kernel)
    (more p2 (more p3 (more p1151 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p751 : Nat.Prime 751 := by decide +kernel
theorem p93368827 : Nat.Prime 93368827 := by
  exact certify 93368827 2 [2, 3, 3, 751, 6907] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p751 (more p6907 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4294966043 : Nat.Prime 4294966043 := by
  exact certify 4294966043 2 [2, 23, 93368827] (by decide +kernel)
    (more p2 (more p23 (more p93368827 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record4294967298 : Instance 4294967298 :=
  ⟨6,857,1117,1327,by decide,by decide,
    ⟨p857,by decide,p4294966441⟩,⟨p1117,by decide,p4294966217⟩,
    ⟨p1327,by decide,p4294966043⟩,by decide,by decide⟩
#print axioms record4294967298
theorem p131 : Nat.Prime 131 := by decide +kernel
theorem p3407 : Nat.Prime 3407 := by
  exact certify 3407 5 [2, 13, 131] (by decide +kernel)
    (more p2 (more p13 (more p131 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p81769 : Nat.Prime 81769 := by
  exact certify 81769 11 [2, 2, 2, 3, 3407] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p3407 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p79 : Nat.Prime 79 := by decide +kernel
theorem p61 : Nat.Prime 61 := by decide +kernel
theorem p57829 : Nat.Prime 57829 := by
  exact certify 57829 10 [2, 2, 3, 61, 79] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p61 (more p79 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1489 : Nat.Prime 1489 := by
  exact certify 1489 14 [2, 2, 2, 2, 3, 31] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p3 (more p31 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p29 : Nat.Prime 29 := by decide +kernel
theorem p42689 : Nat.Prime 42689 := by
  exact certify 42689 3 [2, 2, 2, 2, 2, 2, 23, 29] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p2 (more p2 (more p23 (more p29 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p241 : Nat.Prime 241 := by decide +kernel
theorem p555554647 : Nat.Prime 555554647 := by
  exact certify 555554647 3 [2, 3, 3, 3, 241, 42689] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p3 (more p241 (more p42689 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p49999918231 : Nat.Prime 49999918231 := by
  exact certify 49999918231 7 [2, 3, 3, 5, 555554647] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p5 (more p555554647 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p383 : Nat.Prime 383 := by decide +kernel
theorem p16087 : Nat.Prime 16087 := by
  exact certify 16087 5 [2, 3, 7, 383] (by decide +kernel)
    (more p2 (more p3 (more p7 (more p383 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p71 : Nat.Prime 71 := by decide +kernel
theorem p27412249 : Nat.Prime 27412249 := by
  exact certify 27412249 11 [2, 2, 2, 3, 71, 16087] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p71 (more p16087 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p49999942177 : Nat.Prime 49999942177 := by
  exact certify 49999942177 7 [2, 2, 2, 2, 2, 3, 19, 27412249] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p2 (more p3 (more p19 (more p27412249 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p67 : Nat.Prime 67 := by decide +kernel
theorem p1609 : Nat.Prime 1609 := by
  exact certify 1609 7 [2, 2, 2, 3, 67] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p67 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p83 : Nat.Prime 83 := by decide +kernel
theorem p32051281 : Nat.Prime 32051281 := by
  exact certify 32051281 7 [2, 2, 2, 2, 3, 5, 83, 1609] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p3 (more p5 (more p83 (more p1609 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p320512811 : Nat.Prime 320512811 := by
  exact certify 320512811 2 [2, 5, 32051281] (by decide +kernel)
    (more p2 (more p5 (more p32051281 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p8333333087 : Nat.Prime 8333333087 := by
  exact certify 8333333087 7 [2, 13, 320512811] (by decide +kernel)
    (more p2 (more p13 (more p320512811 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p49999998523 : Nat.Prime 49999998523 := by
  exact certify 49999998523 2 [2, 3, 8333333087] (by decide +kernel)
    (more p2 (more p3 (more p8333333087 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record50000000000 : Instance 50000000000 :=
  ⟨1,81769,57829,1489,by decide,by decide,
    ⟨p81769,by decide,p49999918231⟩,⟨p57829,by decide,p49999942177⟩,
    ⟨p1489,by decide,p49999998523⟩,by decide,by decide⟩
#print axioms record50000000000
theorem p43 : Nat.Prime 43 := by decide +kernel
theorem p41 : Nat.Prime 41 := by decide +kernel
theorem p3527 : Nat.Prime 3527 := by
  exact certify 3527 5 [2, 41, 43] (by decide +kernel)
    (more p2 (more p41 (more p43 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2539441 : Nat.Prime 2539441 := by
  exact certify 2539441 19 [2, 2, 2, 2, 3, 3, 5, 3527] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p3 (more p3 (more p5 (more p3527 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p56611 : Nat.Prime 56611 := by
  exact certify 56611 26 [2, 3, 3, 5, 17, 37] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p5 (more p17 (more p37 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3396661 : Nat.Prime 3396661 := by
  exact certify 3396661 2 [2, 2, 3, 5, 56611] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p5 (more p56611 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p193 : Nat.Prime 193 := by decide +kernel
theorem p3089 : Nat.Prime 3089 := by
  exact certify 3089 3 [2, 2, 2, 2, 193] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p193 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4077481 : Nat.Prime 4077481 := by
  exact certify 4077481 13 [2, 2, 2, 3, 5, 11, 3089] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p5 (more p11 (more p3089 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p22003 : Nat.Prime 22003 := by
  exact certify 22003 2 [2, 3, 19, 193] (by decide +kernel)
    (more p2 (more p3 (more p19 (more p193 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1381 : Nat.Prime 1381 := by
  exact certify 1381 2 [2, 2, 3, 5, 23] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p5 (more p23 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p80948684953 : Nat.Prime 80948684953 := by
  exact certify 80948684953 7 [2, 2, 2, 3, 3, 37, 1381, 22003] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p3 (more p37 (more p1381 (more p22003 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4447 : Nat.Prime 4447 := by
  exact certify 4447 3 [2, 3, 3, 13, 19] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p13 (more p19 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p426913 : Nat.Prime 426913 := by
  exact certify 426913 10 [2, 2, 2, 2, 2, 3, 4447] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p2 (more p3 (more p4447 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p229 : Nat.Prime 229 := by decide +kernel
theorem p80947827757 : Nat.Prime 80947827757 := by
  exact certify 80947827757 2 [2, 2, 3, 3, 23, 229, 426913] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p3 (more p23 (more p229 (more p426913 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p157 : Nat.Prime 157 := by decide +kernel
theorem p20411 : Nat.Prime 20411 := by
  exact certify 20411 6 [2, 5, 13, 157] (by decide +kernel)
    (more p2 (more p5 (more p13 (more p157 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p40823 : Nat.Prime 40823 := by
  exact certify 40823 5 [2, 20411] (by decide +kernel)
    (more p2 (more p20411 empty))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2204443 : Nat.Prime 2204443 := by
  exact certify 2204443 5 [2, 3, 3, 3, 40823] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p3 (more p40823 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p80947146961 : Nat.Prime 80947146961 := by
  exact certify 80947146961 11 [2, 2, 2, 2, 3, 3, 3, 5, 17, 2204443] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p3 (more p3 (more p3 (more p5 (more p17 (more p2204443 empty))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record80951224394 : Instance 80951224394 :=
  ⟨4,2539441,3396661,4077481,by decide,by decide,
    ⟨p2539441,by decide,p80948684953⟩,⟨p3396661,by decide,p80947827757⟩,
    ⟨p4077481,by decide,p80947146961⟩,by decide,by decide⟩
#print axioms record80951224394
theorem p103 : Nat.Prime 103 := by decide +kernel
theorem p1121671 : Nat.Prime 1121671 := by
  exact certify 1121671 13 [2, 3, 3, 5, 11, 11, 103] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p5 (more p11 (more p11 (more p103 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2269 : Nat.Prime 2269 := by
  exact certify 2269 2 [2, 2, 3, 3, 3, 3, 7] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p3 (more p3 (more p3 (more p7 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1225261 : Nat.Prime 1225261 := by
  exact certify 1225261 2 [2, 2, 3, 3, 3, 5, 2269] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p3 (more p3 (more p5 (more p2269 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p587 : Nat.Prime 587 := by decide +kernel
theorem p1320751 : Nat.Prime 1320751 := by
  exact certify 1320751 3 [2, 3, 3, 5, 5, 5, 587] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p5 (more p5 (more p5 (more p587 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p181 : Nat.Prime 181 := by decide +kernel
theorem p39821 : Nat.Prime 39821 := by
  exact certify 39821 2 [2, 2, 5, 11, 181] (by decide +kernel)
    (more p2 (more p2 (more p5 (more p11 (more p181 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p89 : Nat.Prime 89 := by decide +kernel
theorem p31151 : Nat.Prime 31151 := by
  exact certify 31151 7 [2, 5, 5, 7, 89] (by decide +kernel)
    (more p2 (more p5 (more p5 (more p7 (more p89 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p89313405913 : Nat.Prime 89313405913 := by
  exact certify 89313405913 10 [2, 2, 2, 3, 3, 31151, 39821] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p3 (more p31151 (more p39821 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p92431 : Nat.Prime 92431 := by
  exact certify 92431 6 [2, 3, 3, 5, 13, 79] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p5 (more p13 (more p79 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p173 : Nat.Prime 173 := by decide +kernel
theorem p1039 : Nat.Prime 1039 := by
  exact certify 1039 3 [2, 3, 173] (by decide +kernel)
    (more p2 (more p3 (more p173 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p89313302371 : Nat.Prime 89313302371 := by
  exact certify 89313302371 3 [2, 3, 5, 31, 1039, 92431] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p31 (more p1039 (more p92431 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p263 : Nat.Prime 263 := by decide +kernel
theorem p1579 : Nat.Prime 1579 := by
  exact certify 1579 3 [2, 3, 263] (by decide +kernel)
    (more p2 (more p3 (more p263 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p91583 : Nat.Prime 91583 := by
  exact certify 91583 5 [2, 29, 1579] (by decide +kernel)
    (more p2 (more p29 (more p1579 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1847 : Nat.Prime 1847 := by
  exact certify 1847 5 [2, 13, 71] (by decide +kernel)
    (more p2 (more p13 (more p71 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p89313206929 : Nat.Prime 89313206929 := by
  exact certify 89313206929 17 [2, 2, 2, 2, 3, 11, 1847, 91583] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p3 (more p11 (more p1847 (more p91583 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record89314527584 : Instance 89314527584 :=
  ⟨8,1121671,1225261,1320751,by decide,by decide,
    ⟨p1121671,by decide,p89313405913⟩,⟨p1225261,by decide,p89313302371⟩,
    ⟨p1320751,by decide,p89313206929⟩,by decide,by decide⟩
#print axioms record89314527584
theorem p124529 : Nat.Prime 124529 := by
  exact certify 124529 3 [2, 2, 2, 2, 43, 181] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p43 (more p181 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p113 : Nat.Prime 113 := by decide +kernel
theorem p3391 : Nat.Prime 3391 := by
  exact certify 3391 3 [2, 3, 5, 113] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p113 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p94949 : Nat.Prime 94949 := by
  exact certify 94949 2 [2, 2, 7, 3391] (by decide +kernel)
    (more p2 (more p2 (more p7 (more p3391 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p5023 : Nat.Prime 5023 := by
  exact certify 5023 3 [2, 3, 3, 3, 3, 31] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p3 (more p3 (more p31 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p50231 : Nat.Prime 50231 := by
  exact certify 50231 11 [2, 5, 5023] (by decide +kernel)
    (more p2 (more p5 (more p5023 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p7723 : Nat.Prime 7723 := by
  exact certify 7723 3 [2, 3, 3, 3, 11, 13] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p3 (more p11 (more p13 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1051 : Nat.Prime 1051 := by
  exact certify 1051 7 [2, 3, 5, 5, 7] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p5 (more p7 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p909089777 : Nat.Prime 909089777 := by
  exact certify 909089777 3 [2, 2, 2, 2, 7, 1051, 7723] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p7 (more p1051 (more p7723 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p99999875471 : Nat.Prime 99999875471 := by
  exact certify 99999875471 13 [2, 5, 11, 909089777] (by decide +kernel)
    (more p2 (more p5 (more p11 (more p909089777 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p347 : Nat.Prime 347 := by decide +kernel
theorem p2083 : Nat.Prime 2083 := by
  exact certify 2083 2 [2, 3, 347] (by decide +kernel)
    (more p2 (more p3 (more p347 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p95819 : Nat.Prime 95819 := by
  exact certify 95819 2 [2, 23, 2083] (by decide +kernel)
    (more p2 (more p23 (more p2083 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p766553 : Nat.Prime 766553 := by
  exact certify 766553 3 [2, 2, 2, 95819] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p95819 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3433 : Nat.Prime 3433 := by
  exact certify 3433 5 [2, 2, 2, 3, 11, 13] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p11 (more p13 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p99999905063 : Nat.Prime 99999905063 := by
  exact certify 99999905063 5 [2, 19, 3433, 766553] (by decide +kernel)
    (more p2 (more p19 (more p3433 (more p766553 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
theorem p4382887 : Nat.Prime 4382887 := by
  exact certify 4382887 3 [2, 3, 29, 25189] (by decide +kernel)
    (more p2 (more p3 (more p29 (more p25189 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p99999949793 : Nat.Prime 99999949793 := by
  exact certify 99999949793 3 [2, 2, 2, 2, 2, 23, 31, 4382887] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p2 (more p23 (more p31 (more p4382887 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record100000000000 : Instance 100000000000 :=
  ⟨2,124529,94949,50231,by decide,by decide,
    ⟨p124529,by decide,p99999875471⟩,⟨p94949,by decide,p99999905063⟩,
    ⟨p50231,by decide,p99999949793⟩,by decide,by decide⟩
#print axioms record100000000000
theorem p419 : Nat.Prime 419 := by decide +kernel
theorem p839 : Nat.Prime 839 := by
  exact certify 839 11 [2, 419] (by decide +kernel)
    (more p2 (more p419 empty))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4210103 : Nat.Prime 4210103 := by
  exact certify 4210103 5 [2, 13, 193, 839] (by decide +kernel)
    (more p2 (more p13 (more p193 (more p839 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1831 : Nat.Prime 1831 := by
  exact certify 1831 3 [2, 3, 5, 61] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p61 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p18311 : Nat.Prime 18311 := by
  exact certify 18311 13 [2, 5, 1831] (by decide +kernel)
    (more p2 (more p5 (more p1831 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p878929 : Nat.Prime 878929 := by
  exact certify 878929 19 [2, 2, 2, 2, 3, 18311] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p3 (more p18311 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3515717 : Nat.Prime 3515717 := by
  exact certify 3515717 2 [2, 2, 878929] (by decide +kernel)
    (more p2 (more p2 (more p878929 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1559 : Nat.Prime 1559 := by
  exact certify 1559 19 [2, 19, 41] (by decide +kernel)
    (more p2 (more p19 (more p41 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3119 : Nat.Prime 3119 := by
  exact certify 3119 7 [2, 1559] (by decide +kernel)
    (more p2 (more p1559 empty))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p53 : Nat.Prime 53 := by decide +kernel
theorem p2644913 : Nat.Prime 2644913 := by
  exact certify 2644913 3 [2, 2, 2, 2, 53, 3119] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p53 (more p3119 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p719 : Nat.Prime 719 := by decide +kernel
theorem p6097121 : Nat.Prime 6097121 := by
  exact certify 6097121 3 [2, 2, 2, 2, 2, 5, 53, 719] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p2 (more p5 (more p53 (more p719 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p12194243 : Nat.Prime 12194243 := by
  exact certify 12194243 2 [2, 6097121] (by decide +kernel)
    (more p2 (more p6097121 empty))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p111894373769 : Nat.Prime 111894373769 := by
  exact certify 111894373769 3 [2, 2, 2, 31, 37, 12194243] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p31 (more p37 (more p12194243 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4421 : Nat.Prime 4421 := by
  exact certify 4421 3 [2, 2, 5, 13, 17] (by decide +kernel)
    (more p2 (more p2 (more p5 (more p13 (more p17 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p420658151 : Nat.Prime 420658151 := by
  exact certify 420658151 7 [2, 5, 5, 11, 173, 4421] (by decide +kernel)
    (more p2 (more p5 (more p5 (more p11 (more p173 (more p4421 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p111895068167 : Nat.Prime 111895068167 := by
  exact certify 111895068167 5 [2, 7, 19, 420658151] (by decide +kernel)
    (more p2 (more p7 (more p19 (more p420658151 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p179 : Nat.Prime 179 := by decide +kernel
theorem p1433 : Nat.Prime 1433 := by
  exact certify 1433 3 [2, 2, 2, 179] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p179 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p77383 : Nat.Prime 77383 := by
  exact certify 77383 3 [2, 3, 3, 3, 1433] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p3 (more p1433 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p928597 : Nat.Prime 928597 := by
  exact certify 928597 2 [2, 2, 3, 77383] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p77383 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p232149251 : Nat.Prime 232149251 := by
  exact certify 232149251 2 [2, 5, 5, 5, 928597] (by decide +kernel)
    (more p2 (more p5 (more p5 (more p5 (more p928597 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p111895938983 : Nat.Prime 111895938983 := by
  exact certify 111895938983 5 [2, 241, 232149251] (by decide +kernel)
    (more p2 (more p241 (more p232149251 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record111898583872 : Instance 111898583872 :=
  ⟨2,4210103,3515717,2644913,by decide,by decide,
    ⟨p4210103,by decide,p111894373769⟩,⟨p3515717,by decide,p111895068167⟩,
    ⟨p2644913,by decide,p111895938983⟩,by decide,by decide⟩
#print axioms record111898583872
theorem p1259 : Nat.Prime 1259 := by
  exact certify 1259 2 [2, 17, 37] (by decide +kernel)
    (more p2 (more p17 (more p37 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p75541 : Nat.Prime 75541 := by
  exact certify 75541 2 [2, 2, 3, 5, 1259] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p5 (more p1259 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p453247 : Nat.Prime 453247 := by
  exact certify 453247 5 [2, 3, 75541] (by decide +kernel)
    (more p2 (more p3 (more p75541 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p47 : Nat.Prime 47 := by decide +kernel
theorem p9871 : Nat.Prime 9871 := by
  exact certify 9871 3 [2, 3, 5, 7, 47] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p7 (more p47 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1895233 : Nat.Prime 1895233 := by
  exact certify 1895233 13 [2, 2, 2, 2, 2, 2, 3, 9871] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p2 (more p2 (more p3 (more p9871 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p853 : Nat.Prime 853 := by
  exact certify 853 2 [2, 2, 3, 71] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p71 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3413 : Nat.Prime 3413 := by
  exact certify 3413 2 [2, 2, 853] (by decide +kernel)
    (more p2 (more p2 (more p853 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2641663 : Nat.Prime 2641663 := by
  exact certify 2641663 3 [2, 3, 3, 43, 3413] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p43 (more p3413 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p149 : Nat.Prime 149 := by decide +kernel
theorem p2087 : Nat.Prime 2087 := by
  exact certify 2087 5 [2, 7, 149] (by decide +kernel)
    (more p2 (more p7 (more p149 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p137743 : Nat.Prime 137743 := by
  exact certify 137743 3 [2, 3, 11, 2087] (by decide +kernel)
    (more p2 (more p3 (more p11 (more p2087 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p550973 : Nat.Prime 550973 := by
  exact certify 550973 2 [2, 2, 137743] (by decide +kernel)
    (more p2 (more p2 (more p137743 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p227 : Nat.Prime 227 := by decide +kernel
theorem p129823564099 : Nat.Prime 129823564099 := by
  exact certify 129823564099 3 [2, 3, 173, 227, 550973] (by decide +kernel)
    (more p2 (more p3 (more p173 (more p227 (more p550973 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p73 : Nat.Prime 73 := by decide +kernel
theorem p183377 : Nat.Prime 183377 := by
  exact certify 183377 3 [2, 2, 2, 2, 73, 157] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p73 (more p157 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p15770423 : Nat.Prime 15770423 := by
  exact certify 15770423 5 [2, 43, 183377] (by decide +kernel)
    (more p2 (more p43 (more p183377 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p129822122137 : Nat.Prime 129822122137 := by
  exact certify 129822122137 5 [2, 2, 2, 3, 7, 7, 7, 15770423] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p7 (more p7 (more p7 (more p15770423 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3293287 : Nat.Prime 3293287 := by
  exact certify 3293287 3 [2, 3, 263, 2087] (by decide +kernel)
    (more p2 (more p3 (more p263 (more p2087 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p59279167 : Nat.Prime 59279167 := by
  exact certify 59279167 6 [2, 3, 3, 3293287] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p3293287 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p129821375731 : Nat.Prime 129821375731 := by
  exact certify 129821375731 14 [2, 3, 5, 73, 59279167] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p73 (more p59279167 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record129824017346 : Instance 129824017346 :=
  ⟨4,453247,1895233,2641663,by decide,by decide,
    ⟨p453247,by decide,p129823564099⟩,⟨p1895233,by decide,p129822122137⟩,
    ⟨p2641663,by decide,p129821375731⟩,by decide,by decide⟩
#print axioms record129824017346
theorem p5987 : Nat.Prime 5987 := by
  exact certify 5987 2 [2, 41, 73] (by decide +kernel)
    (more p2 (more p41 (more p73 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4933289 : Nat.Prime 4933289 := by
  exact certify 4933289 3 [2, 2, 2, 103, 5987] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p103 (more p5987 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p797 : Nat.Prime 797 := by decide +kernel
theorem p59 : Nat.Prime 59 := by decide +kernel
theorem p3573749 : Nat.Prime 3573749 := by
  exact certify 3573749 2 [2, 2, 19, 59, 797] (by decide +kernel)
    (more p2 (more p2 (more p19 (more p59 (more p797 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p6101 : Nat.Prime 6101 := by
  exact certify 6101 2 [2, 2, 5, 5, 61] (by decide +kernel)
    (more p2 (more p2 (more p5 (more p5 (more p61 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p109819 : Nat.Prime 109819 := by
  exact certify 109819 3 [2, 3, 3, 6101] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p6101 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1098191 : Nat.Prime 1098191 := by
  exact certify 1098191 29 [2, 5, 109819] (by decide +kernel)
    (more p2 (more p5 (more p109819 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p16937 : Nat.Prime 16937 := by
  exact certify 16937 3 [2, 2, 2, 29, 73] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p29 (more p73 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p283 : Nat.Prime 283 := by decide +kernel
theorem p1274983487 : Nat.Prime 1274983487 := by
  exact certify 1274983487 5 [2, 7, 19, 283, 16937] (by decide +kernel)
    (more p2 (more p7 (more p19 (more p283 (more p16937 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p147898084493 : Nat.Prime 147898084493 := by
  exact certify 147898084493 2 [2, 2, 29, 1274983487] (by decide +kernel)
    (more p2 (more p2 (more p29 (more p1274983487 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p269 : Nat.Prime 269 := by decide +kernel
theorem p3229 : Nat.Prime 3229 := by
  exact certify 3229 6 [2, 2, 3, 269] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p269 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p12917 : Nat.Prime 12917 := by
  exact certify 12917 2 [2, 2, 3229] (by decide +kernel)
    (more p2 (more p2 (more p3229 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p491 : Nat.Prime 491 := by decide +kernel
theorem p983 : Nat.Prime 983 := by
  exact certify 983 5 [2, 491] (by decide +kernel)
    (more p2 (more p491 empty))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p203158577 : Nat.Prime 203158577 := by
  exact certify 203158577 3 [2, 2, 2, 2, 983, 12917] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p983 (more p12917 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p147899444057 : Nat.Prime 147899444057 := by
  exact certify 147899444057 3 [2, 2, 2, 7, 13, 203158577] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p7 (more p13 (more p203158577 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p9439 : Nat.Prime 9439 := by
  exact certify 9439 22 [2, 3, 11, 11, 13] (by decide +kernel)
    (more p2 (more p3 (more p11 (more p11 (more p13 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p947 : Nat.Prime 947 := by
  exact certify 947 2 [2, 11, 43] (by decide +kernel)
    (more p2 (more p11 (more p43 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p7577 : Nat.Prime 7577 := by
  exact certify 7577 3 [2, 2, 2, 947] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p947 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p143038607 : Nat.Prime 143038607 := by
  exact certify 143038607 5 [2, 7577, 9439] (by decide +kernel)
    (more p2 (more p7577 (more p9439 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p147901919639 : Nat.Prime 147901919639 := by
  exact certify 147901919639 13 [2, 11, 47, 143038607] (by decide +kernel)
    (more p2 (more p11 (more p47 (more p143038607 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record147903017782 : Instance 147903017782 :=
  ⟨4,4933289,3573749,1098191,by decide,by decide,
    ⟨p4933289,by decide,p147898084493⟩,⟨p3573749,by decide,p147899444057⟩,
    ⟨p1098191,by decide,p147901919639⟩,by decide,by decide⟩
#print axioms record147903017782
theorem p359 : Nat.Prime 359 := by decide +kernel
theorem p1549 : Nat.Prime 1549 := by
  exact certify 1549 2 [2, 2, 3, 3, 43] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p3 (more p43 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2161 : Nat.Prime 2161 := by
  exact certify 2161 23 [2, 2, 2, 2, 3, 3, 3, 5] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p3 (more p3 (more p3 (more p5 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p6377551 : Nat.Prime 6377551 := by
  exact certify 6377551 11 [2, 3, 5, 5, 17, 41, 61] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p5 (more p17 (more p41 (more p61 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1249999997 : Nat.Prime 1249999997 := by
  exact certify 1249999997 3 [2, 2, 7, 7, 6377551] (by decide +kernel)
    (more p2 (more p2 (more p7 (more p7 (more p6377551 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p149999999641 : Nat.Prime 149999999641 := by
  exact certify 149999999641 17 [2, 2, 2, 3, 5, 1249999997] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p5 (more p1249999997 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p941 : Nat.Prime 941 := by
  exact certify 941 2 [2, 2, 5, 47] (by decide +kernel)
    (more p2 (more p2 (more p5 (more p47 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p5647 : Nat.Prime 5647 := by
  exact certify 5647 3 [2, 3, 941] (by decide +kernel)
    (more p2 (more p3 (more p941 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p90353 : Nat.Prime 90353 := by
  exact certify 90353 3 [2, 2, 2, 2, 5647] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p5647 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p542119 : Nat.Prime 542119 := by
  exact certify 542119 3 [2, 3, 90353] (by decide +kernel)
    (more p2 (more p3 (more p90353 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p18432047 : Nat.Prime 18432047 := by
  exact certify 18432047 5 [2, 17, 542119] (by decide +kernel)
    (more p2 (more p17 (more p542119 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p313 : Nat.Prime 313 := by decide +kernel
theorem p149999998487 : Nat.Prime 149999998487 := by
  exact certify 149999998487 5 [2, 13, 313, 18432047] (by decide +kernel)
    (more p2 (more p13 (more p313 (more p18432047 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1567 : Nat.Prime 1567 := by
  exact certify 1567 3 [2, 3, 3, 3, 29] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p3 (more p29 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p75217 : Nat.Prime 75217 := by
  exact certify 75217 5 [2, 2, 2, 2, 3, 1567] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p3 (more p1567 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p919 : Nat.Prime 919 := by
  exact certify 919 7 [2, 3, 3, 3, 17] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p3 (more p17 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p149999997911 : Nat.Prime 149999997911 := by
  exact certify 149999997911 7 [2, 5, 7, 31, 919, 75217] (by decide +kernel)
    (more p2 (more p5 (more p7 (more p31 (more p919 (more p75217 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record150000000000 : Instance 150000000000 :=
  ⟨6,359,1549,2161,by decide,by decide,
    ⟨p359,by decide,p149999999641⟩,⟨p1549,by decide,p149999998487⟩,
    ⟨p2161,by decide,p149999997911⟩,by decide,by decide⟩
#print axioms record150000000000
theorem p487 : Nat.Prime 487 := by decide +kernel
theorem p1597361 : Nat.Prime 1597361 := by
  exact certify 1597361 3 [2, 2, 2, 2, 5, 41, 487] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p5 (more p41 (more p487 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2556761 : Nat.Prime 2556761 := by
  exact certify 2556761 3 [2, 2, 2, 5, 41, 1559] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p5 (more p41 (more p1559 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3243839 : Nat.Prime 3243839 := by
  exact certify 3243839 7 [2, 13, 17, 41, 179] (by decide +kernel)
    (more p2 (more p13 (more p17 (more p41 (more p179 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p80909 : Nat.Prime 80909 := by
  exact certify 80909 2 [2, 2, 113, 179] (by decide +kernel)
    (more p2 (more p2 (more p113 (more p179 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1291 : Nat.Prime 1291 := by
  exact certify 1291 2 [2, 3, 5, 43] (by decide +kernel)
    (more p2 (more p3 (more p5 (more p43 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p12911 : Nat.Prime 12911 := by
  exact certify 12911 23 [2, 5, 1291] (by decide +kernel)
    (more p2 (more p5 (more p1291 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p167138575841 : Nat.Prime 167138575841 := by
  exact certify 167138575841 3 [2, 2, 2, 2, 2, 5, 12911, 80909] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p2 (more p5 (more p12911 (more p80909 empty))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p251 : Nat.Prime 251 := by decide +kernel
theorem p25603 : Nat.Prime 25603 := by
  exact certify 25603 2 [2, 3, 17, 251] (by decide +kernel)
    (more p2 (more p3 (more p17 (more p251 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p307 : Nat.Prime 307 := by decide +kernel
theorem p47160727 : Nat.Prime 47160727 := by
  exact certify 47160727 3 [2, 3, 307, 25603] (by decide +kernel)
    (more p2 (more p3 (more p307 (more p25603 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p443 : Nat.Prime 443 := by decide +kernel
theorem p167137616489 : Nat.Prime 167137616489 := by
  exact certify 167137616489 3 [2, 2, 2, 443, 47160727] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p443 (more p47160727 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1021 : Nat.Prime 1021 := by
  exact certify 1021 10 [2, 2, 3, 5, 17] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p5 (more p17 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3675601 : Nat.Prime 3675601 := by
  exact certify 3675601 13 [2, 2, 2, 2, 3, 3, 5, 5, 1021] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p3 (more p3 (more p5 (more p5 (more p1021 empty)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p213184859 : Nat.Prime 213184859 := by
  exact certify 213184859 2 [2, 29, 3675601] (by decide +kernel)
    (more p2 (more p29 (more p3675601 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p83568464729 : Nat.Prime 83568464729 := by
  exact certify 83568464729 3 [2, 2, 2, 7, 7, 213184859] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p7 (more p7 (more p213184859 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p167136929459 : Nat.Prime 167136929459 := by
  exact certify 167136929459 2 [2, 83568464729] (by decide +kernel)
    (more p2 (more p83568464729 empty))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record167140173202 : Instance 167140173202 :=
  ⟨8,1597361,2556761,3243839,by decide,by decide,
    ⟨p1597361,by decide,p167138575841⟩,⟨p2556761,by decide,p167137616489⟩,
    ⟨p3243839,by decide,p167136929459⟩,by decide,by decide⟩
#print axioms record167140173202
theorem p647 : Nat.Prime 647 := by decide +kernel
theorem p5244583 : Nat.Prime 5244583 := by
  exact certify 5244583 5 [2, 3, 7, 193, 647] (by decide +kernel)
    (more p2 (more p3 (more p7 (more p193 (more p647 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p139 : Nat.Prime 139 := by decide +kernel
theorem p44203 : Nat.Prime 44203 := by
  exact certify 44203 5 [2, 3, 53, 139] (by decide +kernel)
    (more p2 (more p3 (more p53 (more p139 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3713053 : Nat.Prime 3713053 := by
  exact certify 3713053 14 [2, 2, 3, 7, 44203] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p7 (more p44203 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p6203 : Nat.Prime 6203 := by
  exact certify 6203 2 [2, 7, 443] (by decide +kernel)
    (more p2 (more p7 (more p443 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p260527 : Nat.Prime 260527 := by
  exact certify 260527 5 [2, 3, 7, 6203] (by decide +kernel)
    (more p2 (more p3 (more p7 (more p6203 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p709 : Nat.Prime 709 := by decide +kernel
theorem p577 : Nat.Prime 577 := by decide +kernel
theorem p55636649 : Nat.Prime 55636649 := by
  exact certify 55636649 3 [2, 2, 2, 17, 577, 709] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p17 (more p577 (more p709 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p183600941701 : Nat.Prime 183600941701 := by
  exact certify 183600941701 10 [2, 2, 3, 5, 5, 11, 55636649] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p5 (more p5 (more p11 (more p55636649 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p109 : Nat.Prime 109 := by decide +kernel
theorem p6323 : Nat.Prime 6323 := by
  exact certify 6323 2 [2, 29, 109] (by decide +kernel)
    (more p2 (more p29 (more p109 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p38734699 : Nat.Prime 38734699 := by
  exact certify 38734699 3 [2, 3, 1021, 6323] (by decide +kernel)
    (more p2 (more p3 (more p1021 (more p6323 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p183602473261 : Nat.Prime 183602473261 := by
  exact certify 183602473261 2 [2, 2, 3, 5, 79, 38734699] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p5 (more p79 (more p38734699 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p593 : Nat.Prime 593 := by decide +kernel
theorem p397 : Nat.Prime 397 := by decide +kernel
theorem p1883369 : Nat.Prime 1883369 := by
  exact certify 1883369 3 [2, 2, 2, 397, 593] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p397 (more p593 empty)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3766739 : Nat.Prime 3766739 := by
  exact certify 3766739 2 [2, 1883369] (by decide +kernel)
    (more p2 (more p1883369 empty))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p677 : Nat.Prime 677 := by decide +kernel
theorem p183605925817 : Nat.Prime 183605925817 := by
  exact certify 183605925817 7 [2, 2, 2, 3, 3, 677, 3766739] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p3 (more p677 (more p3766739 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record183606186284 : Instance 183606186284 :=
  ⟨5,5244583,3713053,260527,by decide,by decide,
    ⟨p5244583,by decide,p183600941701⟩,⟨p3713053,by decide,p183602473261⟩,
    ⟨p260527,by decide,p183605925817⟩,by decide,by decide⟩
#print axioms record183606186284
theorem p127 : Nat.Prime 127 := by decide +kernel
theorem p757 : Nat.Prime 757 := by decide +kernel
theorem p1063 : Nat.Prime 1063 := by
  exact certify 1063 3 [2, 3, 3, 59] (by decide +kernel)
    (more p2 (more p3 (more p3 (more p59 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2197609 : Nat.Prime 2197609 := by
  exact certify 2197609 13 [2, 2, 2, 3, 7, 103, 127] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p3 (more p7 (more p103 (more p127 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p199999999873 : Nat.Prime 199999999873 := by
  exact certify 199999999873 10 [2, 2, 2, 2, 2, 2, 2, 3, 3, 79, 2197609] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p2 (more p2 (more p2 (more p3 (more p3 (more p79 (more p2197609 empty)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p463 : Nat.Prime 463 := by decide +kernel
theorem p431 : Nat.Prime 431 := by decide +kernel
theorem p370370369 : Nat.Prime 370370369 := by
  exact certify 370370369 3 [2, 2, 2, 2, 2, 2, 29, 431, 463] (by decide +kernel)
    (more p2 (more p2 (more p2 (more p2 (more p2 (more p2 (more p29 (more p431 (more p463 empty)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p199999999261 : Nat.Prime 199999999261 := by
  exact certify 199999999261 2 [2, 2, 3, 3, 3, 5, 370370369] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p3 (more p3 (more p5 (more p370370369 empty)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3463 : Nat.Prime 3463 := by
  exact certify 3463 3 [2, 3, 577] (by decide +kernel)
    (more p2 (more p3 (more p577 empty)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p180077 : Nat.Prime 180077 := by
  exact certify 180077 3 [2, 2, 13, 3463] (by decide +kernel)
    (more p2 (more p2 (more p13 (more p3463 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p617 : Nat.Prime 617 := by decide +kernel
theorem p30851 : Nat.Prime 30851 := by
  exact certify 30851 2 [2, 5, 5, 617] (by decide +kernel)
    (more p2 (more p5 (more p5 (more p617 empty))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p199999998973 : Nat.Prime 199999998973 := by
  exact certify 199999998973 2 [2, 2, 3, 3, 30851, 180077] (by decide +kernel)
    (more p2 (more p2 (more p3 (more p3 (more p30851 (more p180077 empty))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem record200000000000 : Instance 200000000000 :=
  ⟨3,127,757,1063,by decide,by decide,
    ⟨p127,by decide,p199999999873⟩,⟨p757,by decide,p199999999261⟩,
    ⟨p1063,by decide,p199999998973⟩,by decide,by decide⟩
#print axioms record200000000000
end GN25.Records
