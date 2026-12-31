import ClassCore
import Hit1
import Hit2
import Hit3
import Hit4
import Hit5
import Hit6
import Hit7
import Hit8
import Hit9
import Hit10
import Hit11

/-!
# Classification of the three-step subsets on [262144,441512]

Each positive certificate records a set of working steps which meets
every candidate triple. Every other triple has a separate obstruction.
The positive statements in this file have a finite upper bound.
-/
namespace GN25.Classification
open GN25.Fixed GN25.StepSets GN25.Hitting

theorem covered {n : ℕ} (r : InRange n) : All n := by
  obtain ⟨lo,hi,ev⟩ := r
  have even : n%2 = 0 := by obtain ⟨k,rfl⟩ := ev; omega
  by_cases h262144 : n < 278528
  · exact sub262144_278528 (by omega) h262144 even
  by_cases h278528 : n < 294912
  · exact sub278528_294912 (by omega) h278528 even
  by_cases h294912 : n < 311296
  · exact sub294912_311296 (by omega) h294912 even
  by_cases h311296 : n < 327680
  · exact sub311296_327680 (by omega) h311296 even
  by_cases h327680 : n < 344064
  · exact sub327680_344064 (by omega) h327680 even
  by_cases h344064 : n < 360448
  · exact sub344064_360448 (by omega) h344064 even
  by_cases h360448 : n < 376832
  · exact sub360448_376832 (by omega) h360448 even
  by_cases h376832 : n < 393216
  · exact sub376832_393216 (by omega) h376832 even
  by_cases h393216 : n < 409600
  · exact sub393216_409600 (by omega) h393216 even
  by_cases h409600 : n < 425984
  · exact sub409600_425984 (by omega) h409600 even
  exact sub425984_441514 (by omega) (by omega) even

theorem exactly_sixteen :
    candidates.length = 16 ∧ candidates.Nodup ∧
    (∀ t ∈ candidates, 1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 8) ∧
    ∀ i j k : ℕ, 1 ≤ i → i < j → j < k → k ≤ 8 →
      (Covers i j k ↔ (i,j,k) ∈ candidates) := by
  refine ⟨count.1,count.2.1,count.2.2,?_⟩
  intro i j k a b c d
  exact ⟨necessary a b c d,fun m _ r => works_mem m (covered r)⟩

theorem avoid_two {n : ℕ} (r : InRange n) (i j : ℕ) (hi : i ≤ 8) (hj : j ≤ 8) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 8 ∧ h ≠ i ∧ h ≠ j ∧ AtStep n h :=
  still_solvable (covered r) i j hi hj

theorem through441512 (n : ℕ) (lo : 262144 ≤ n) (hi : n ≤ 441512)
    (ev : Even n) : GN25.Fixed.Instance n := by
  obtain ⟨h,a,b,_,_,x,y,z,W⟩ := avoid_two ⟨lo,hi,ev⟩ 0 0 (by decide) (by decide)
  exact ⟨h,x,y,z,a,b,W⟩

#print axioms exactly_sixteen
#print axioms avoid_two
#print axioms through441512
end GN25.Classification
