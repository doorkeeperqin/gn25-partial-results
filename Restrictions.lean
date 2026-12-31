import StepSets
import GN25
import RangeA

namespace GN25.StepSets
open GN25.Fixed

theorem bounds : ∀ t ∈ traps, 262144 ≤ t.1 ∧ t.1 % 2 = 0 ∧ t.1 ≤ 441512 ∧
    ∀ h ∈ t.2, 1 ≤ h ∧ h ≤ 8 := by decide +kernel

theorem blocked {n h : ℕ} {hs : List ℕ} (T : (n,hs) ∈ traps) (H : h ∈ hs) :
    ¬ AtStep n h := by
  intro S
  have hn : n ≤ 441512 := (bounds _ T).2.2.1
  have hh : h ≤ 8 := ((bounds _ T).2.2.2 h H).2
  obtain ⟨u,v,pv,lt,B,R⟩ := shape S
  let m := u*u-v*v
  let w := 2*u*v
  let a := m+w
  let c := (m-w)+(w-m)
  let b := u*u+v*v
  have hb : u*u+v*v ≤ n+6*h := B.2.1
  have hb' : b ≤ 441560 := by unfold b; omega
  have le : u < 665 := by nlinarith
  have hit' : hit u v = false := no_hit ⟨u,le⟩ ⟨v,by omega⟩
  have yes : hit u v = true := by
    change (decide (0 < v ∧ v < u ∧ b ≤ 441560) && starts a b c && escape a b c) = true
    rw [decide_eq_true (show 0 < v ∧ v < u ∧ b ≤ 441560 from ⟨pv,lt,hb'⟩),Bool.true_and]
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

/-- A separate six-prime witness for each input in the exclusion table. -/
def tickets : List (ℕ × ℕ × ℕ × ℕ) := [
  (4,7583,25097,34673),
  (3,113623,80557,8287),
  (1,51239,36821,9281),
  (2,41969,44741,47351),
  (2,28697,20297,647),
  (2,30553,28597,26497),
  (2,113623,80557,8287),
  (1,6607,43177,60703),
  (1,64793,56477,46703),
  (3,6481,15541,21001),
  (1,6577,4813,1753),
  (1,1777,2437,2953),
  (1,10159,14149,17239),
  (2,26497,28597,30553),
  (2,17239,14149,10159),
  (1,185569,132049,20929),
  (1,17497,12373,193),
  (1,60127,51517,41143),
  (1,191,149,89),
  (5,73,4057,5737),
  (2,112687,100297,86143),
  (2,30553,28597,26497),
  (1,3169,34981,49369),
  (1,3593,12413,17183),
  (1,191,149,89),
  (2,3049,53281,75289),
  (1,13009,9601,3889),
  (2,4153,5077,5857),
  (3,1063,2017,2647),
  (4,12577,18013,22153),
  (1,233777,263573,290327),
  (3,144577,102397,8233),
  (1,4591,3361,1231),
  (1,8263,7753,7207),
  (1,127,757,1063),
  (1,184111,130729,16831)]

def pass (n : ℕ) : Prop := n ≤ 451584 ∧ ok n = true
instance (n : ℕ) : Decidable (pass n) := by unfold pass; infer_instance

theorem sound {n : ℕ} (h : pass n) : n.Prime := by
  obtain ⟨hi,h⟩ := h
  unfold ok at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · change (Nat.gcd n 403291461126605635584000000 == 1) = true at h
    rw [show 403291461126605635584000000 = Nat.factorial 26 by decide +kernel] at h
    exact GN25.Direct.via_gcd (k:=26) (by omega) (by omega) (beq_iff_eq.mp h)
  · change (Nat.gcd n prod672 == 1) = true at h
    rw [fact] at h
    exact GN25.Direct.via_gcd (k:=672) (by omega) (by omega) (beq_iff_eq.mp h)

def works (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (h,a,b,c) := t
  1 ≤ h ∧ h ≤ 8 ∧ pass a ∧ a ≤ n ∧ pass (n-a) ∧
    pass b ∧ b ≤ n+6*h ∧ pass (n+6*h-b) ∧
    pass c ∧ c ≤ n+12*h ∧ pass (n+12*h-c) ∧
    a ≠ c ∧ a^2+c^2=2*b^2

set_option synthInstance.maxSize 8192 in
instance (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Decidable (works n t) := by
  rcases t with ⟨h,a,b,c⟩
  dsimp only [works]
  infer_instance

set_option maxHeartbeats 12000000
theorem positives : ∀ T ∈ traps, tickets.any (fun t => decide (works T.1 t)) = true :=
  by decide +kernel

theorem solved {n : ℕ} {L : List ℕ} (m : (n,L) ∈ traps) : Instance n := by
  obtain ⟨⟨h,a,b,c⟩,_,Q⟩ := List.any_eq_true.mp (positives _ m)
  have p : works n (h,a,b,c) := of_decide_eq_true Q
  obtain ⟨l,r,A,x,X,B,y,Y,C,z,Z,e,q⟩ := p
  exact ⟨h,a,b,c,l,r,⟨sound A,x,sound X⟩,⟨sound B,y,sound Y⟩,⟨sound C,z,sound Z⟩,e,q⟩

theorem excluded {i j k : ℕ} (a : 1 ≤ i) (b : i < j) (c : j < k) (d : k ≤ 8)
    (e : (i,j,k) ∉ candidates) :
    ∃ n ≥ 262144, Even n ∧ n ≤ 441512 ∧ Instance n ∧
      ¬AtStep n i ∧ ¬AtStep n j ∧ ¬AtStep n k := by
  have h := exhaustive ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ a b c
  obtain ⟨⟨n,hs⟩,T,E⟩ := List.any_eq_true.mp (h.resolve_left e)
  have m : i ∈ hs ∧ j ∈ hs ∧ k ∈ hs := of_decide_eq_true E
  have g := bounds _ T
  have ev : n%2 = 0 := g.2.1
  exact ⟨n,g.1,⟨n/2,by omega⟩,g.2.2.1,solved T,blocked T m.1,blocked T m.2.1,blocked T m.2.2⟩

#print axioms count
#print axioms excluded
end GN25.StepSets
