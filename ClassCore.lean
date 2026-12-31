import Hitting
import Restrictions

namespace GN25.Classification
open GN25.Fixed GN25.Hitting GN25.StepSets

def InRange (n : ℕ) : Prop := 262144 ≤ n ∧ n ≤ 441512 ∧ Even n
def Covers (i j k : ℕ) : Prop :=
  ∀ n : ℕ, InRange n → AtStep n i ∨ AtStep n j ∨ AtStep n k

theorem lift_step {n h : ℕ} (v : available n h) : AtStep n h := by
  obtain ⟨a,b,c,A,x,X,B,y,Y,C,z,Z,e,q⟩ := v
  exact ⟨a,b,c,⟨sound A,x,sound X⟩,⟨sound B,y,sound Y⟩,⟨sound C,z,sound Z⟩,e,q⟩

theorem works_mem {n i j k : ℕ} (mem : (i,j,k) ∈ candidates) (p : All n) :
    AtStep n i ∨ AtStep n j ∨ AtStep n k := by
  rcases p _ mem with a|b|c
  · exact .inl (lift_step a)
  · exact .inr (.inl (lift_step b))
  · exact .inr (.inr (lift_step c))

theorem necessary {i j k : ℕ} (a : 1 ≤ i) (b : i < j) (c : j < k) (d : k ≤ 8)
    (good : Covers i j k) : (i,j,k) ∈ candidates := by
  by_contra h
  obtain ⟨n,lo,ev,hi,_,u,v,w⟩ := excluded a b c d h
  exact (good n ⟨lo,hi,ev⟩).elim u (fun e => e.elim v w)

theorem disjoint : ∀ i j : Fin 9, candidates.any (fun t =>
    decide (t.1 ≠ i.val ∧ t.1 ≠ j.val ∧ t.2.1 ≠ i.val ∧ t.2.1 ≠ j.val ∧
      t.2.2 ≠ i.val ∧ t.2.2 ≠ j.val)) = true := by decide +kernel

theorem still_solvable {n : ℕ} (a : All n) (i j : ℕ) (hi : i ≤ 8) (hj : j ≤ 8) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 8 ∧ h ≠ i ∧ h ≠ j ∧ AtStep n h := by
  obtain ⟨⟨x,y,z⟩,mem,b⟩ := List.any_eq_true.mp (disjoint ⟨i,by omega⟩ ⟨j,by omega⟩)
  have ne : x ≠ i ∧ x ≠ j ∧ y ≠ i ∧ y ≠ j ∧ z ≠ i ∧ z ≠ j := of_decide_eq_true b
  have L : 1 ≤ x ∧ x < y ∧ y < z ∧ z ≤ 8 := count.2.2 _ mem
  rcases works_mem mem a with e|e|e
  · exact ⟨x,by omega,by omega,ne.1,ne.2.1,e⟩
  · exact ⟨y,by omega,by omega,ne.2.2.1,ne.2.2.2.1,e⟩
  · exact ⟨z,by omega,by omega,ne.2.2.2.2.1,ne.2.2.2.2.2,e⟩

#print axioms necessary
#print axioms still_solvable
end GN25.Classification