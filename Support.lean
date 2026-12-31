import Hitting

namespace GN25.Support
open GN25.StepSets GN25.Hitting
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

/-- Bit zero selects step 1. Bit seven selects step 8. -/
def steps (m : ℕ) : List ℕ :=
  [1,2,3,4,5,6,7,8].filter (fun h => m.testBit (h-1))

def blockedMask (m : ℕ) : Bool :=
  traps.any (fun t => (steps m).all (fun h => decide (h ∈ t.2)))

def masks : List ℕ := (List.range 256).filter (fun m => !blockedMask m)

/-- The first component points to an already checked group. The second
component lists the additional steps with separate witness records. -/
def extension : ℕ → ℕ × List ℕ
  | 0 => (0,[1, 7])
  | 1 => (0,[1, 8])
  | 2 => (0,[2])
  | 3 => (0,[6])
  | 4 => (0,[7, 8])
  | 5 => (1,[1, 2])
  | 6 => (1,[1, 3])
  | 7 => (1,[1, 8])
  | 8 => (1,[2, 3])
  | 9 => (1,[2, 8])
  | 10 => (1,[3, 8])
  | 11 => (1,[5])
  | 12 => (2,[1, 3])
  | 13 => (2,[2])
  | 14 => (2,[8])
  | 15 => (3,[1, 2])
  | 16 => (3,[1, 3])
  | 17 => (3,[1, 4])
  | 18 => (3,[2, 3])
  | 19 => (3,[2, 4])
  | 20 => (4,[3])
  | 21 => (4,[4])
  | 22 => (4,[6])
  | 23 => (5,[2])
  | 24 => (5,[6])
  | 25 => (5,[7])
  | 26 => (7,[3])
  | 27 => (8,[])
  | 28 => (9,[])
  | 29 => (10,[])
  | _ => (0,[2])

def choices (k : ℕ) := group (extension k).1 ++ (extension k).2

theorem all_masks : masks.length = 174 ∧ masks.Nodup := by decide +kernel
theorem sizes : [0,1,2,3,4,5,6,7,8].map (fun n =>
    (masks.filter (fun m => (steps m).length == n)).length) =
    [0,0,0,16,65,56,28,8,1] := by decide +kernel

def touched (m k : ℕ) : Bool := (choices k).any fun h => decide (h ∈ steps m)
theorem intersections : ∀ m ∈ masks, ∀ k : Fin 32, touched m k.val = true := by decide +kernel

def AllMasks (n : ℕ) := ∀ m ∈ masks, ∃ h ∈ steps m, available n h

theorem union_ok {n w y : ℕ} (a : verify n (w/16) (group (w%16)) = true)
    (same : w%16 = (extension (y%32)).1)
    (b : verify n (y/32) (extension (y%32)).2 = true) : AllMasks n := by
  intro m mem
  have t : touched m (y%32) = true := intersections m mem ⟨y%32,by omega⟩
  obtain ⟨h,e,p⟩ := List.any_eq_true.mp t
  refine ⟨h,of_decide_eq_true p,?_⟩
  rcases List.mem_append.mp e with c | c
  · rw [same] at a
    exact verify_ok a h c
  · exact verify_ok b h c

def extend (n : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | w::ws,y::ys => decide (w%16 = (extension (y%32)).1) &&
    verify n (y/32) (extension (y%32)).2 && extend (n+2) ws ys

theorem extract_extra {lo : ℕ} {ws ys : List ℕ}
    (old : check lo ws = true) (cert : extend lo ws ys = true)
    (i : ℕ) (le : i < ws.length) : AllMasks (lo+2*i) := by
  induction ws generalizing ys lo i with
  | nil => simp at le
  | cons w ws ih =>
    rw [check,Bool.and_eq_true] at old
    rw [List.length_cons] at le
    cases ys with
    | nil => simp [extend] at cert
    | cons y ys =>
      rw [extend,Bool.and_eq_true,Bool.and_eq_true] at cert
      cases i with
      | zero =>
        simpa using union_ok old.1 (of_decide_eq_true cert.1.1) cert.1.2
      | succ j =>
        have r := ih old.2 cert.2 j (by omega)
        rwa [show lo+2+2*j = lo+2*(j+1) by omega] at r

#print axioms all_masks
#print axioms sizes
#print axioms extract_extra
end GN25.Support