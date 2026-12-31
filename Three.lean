import GN25
import RangeA
import RangeB
import RangeC
import RangeD

/-!
# Exactly three fixed steps suffice on the first 65536 inputs

The lower bound uses the negative certificates in GN25.lean. The upper
bound uses the four contiguous blocks and the same set of three steps
on the entire interval. No condition on larger inputs is deduced.
-/

namespace GN25.Range
open GN25.Fixed

def Here (n : ℕ) := 262144 ≤ n ∧ n ≤ 393214 ∧ Even n

theorem three (n : ℕ) (hn : Here n) :
    ∃ h ∈ ([1,3,7] : List ℕ), AtStep n h := by
  obtain ⟨lo,hi,ev⟩ := hn
  have e : n%2 = 0 := by obtain ⟨k,rfl⟩ := ev; omega
  have q : GN25.Direct.Instance n := by
    by_cases a : n < 294912
    · exact GN25.Direct.through294910 lo (by omega) ev
    by_cases b : n < 327680
    · exact GN25.Direct.through327678 (by omega) (by omega) ev
    by_cases c : n < 360448
    · exact GN25.Direct.through360446 (by omega) (by omega) ev
    exact GN25.Direct.through393214 (by omega) hi ev
  obtain ⟨h,a,b,c,hmem,_,_,A,B,C,ne,eq⟩ := q
  exact ⟨h,by simpa using hmem,a,b,c,A,B,C,ne,eq⟩

theorem exact_three :
    (∀ n : ℕ, Here n → ∃ h ∈ ([1,3,7] : List ℕ), AtStep n h) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ 8 → 1 ≤ j → j ≤ 8 →
      ∃ n : ℕ, Here n ∧ ¬AtStep n i ∧ ¬AtStep n j) := by
  refine ⟨three,?_⟩
  intro i j a b c d
  obtain ⟨n,lo,e,hi,u,v⟩ := GN25.Short.no_fixed_two i j a b c d
  exact ⟨n,⟨lo,by omega,⟨n/2,by omega⟩⟩,u,v⟩

/-- The full six-prime predicate on this interval. -/
theorem initial (n : ℕ) (lo : 262144 ≤ n) (hi : n ≤ 393214)
    (ev : Even n) : GN25.Fixed.Instance n := by
  obtain ⟨h,m,a,b,c,Q⟩ := three n ⟨lo,hi,ev⟩
  have bounds : 1 ≤ h ∧ h ≤ 8 := by
    simp at m
    omega
  exact ⟨h,a,b,c,bounds.1,bounds.2,Q⟩

#print axioms exact_three
#print axioms initial
end GN25.Range
