import StepSets
namespace GN25.Hitting
open GN25.StepSets
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A small set of steps meeting every surviving triple. -/
def group : ℕ → List ℕ
  | 1 => [4,6,7]
  | 2 => [5,6,7]
  | 3 => [5,7,8]
  | 4 => [1,2,7,8]
  | 5 => [1,3,4,8]
  | 6 => [1,4,7,8]
  | 7 => [2,6,7,8]
  | 8 => [1,2,4,5,6]
  | 9 => [1,2,4,5,8]
  | 10 => [1,2,5,6,8]
  | _ => [3,4,5]

theorem meets : ∀ i : Fin 16, ∀ t ∈ candidates,
    t.1 ∈ group i.val ∨ t.2.1 ∈ group i.val ∨ t.2.2 ∈ group i.val := by decide +kernel

def P (x : ℕ) : Prop := x ≤ 451584 ∧ ok x = true
instance (x : ℕ) : Decidable (P x) := by unfold P; infer_instance

def valid (n h a b c : ℕ) : Prop :=
  P a ∧ a ≤ n ∧ P (n-a) ∧ P b ∧ b ≤ n+6*h ∧ P (n+6*h-b) ∧
  P c ∧ c ≤ n+12*h ∧ P (n+12*h-c) ∧ a ≠ c ∧ a^2+c^2 = 2*b^2
set_option synthInstance.maxSize 8192 in
instance (n h a b c : ℕ) : Decidable (valid n h a b c) := by unfold valid; infer_instance

def available (n h : ℕ) : Prop := ∃ a b c : ℕ, valid n h a b c

def decode (n h e : ℕ) : Bool :=
  let u := e/2048
  let v := (e/2)%1024
  let d := u*u-v*v
  let m := 2*u*v
  let a := d+m
  let b := u*u+v*v
  let c := (d-m)+(m-d)
  if e%2=0 then decide (valid n h a b c) else decide (valid n h c b a)

theorem decode_ok {n h e : ℕ} (q : decode n h e = true) : available n h := by
  unfold decode at q
  dsimp only at q
  split at q <;> exact ⟨_,_,_,of_decide_eq_true q⟩

def verify (n w : ℕ) (L : List ℕ) : Bool :=
  match L with
  | [] => true
  | h::t => decode n h (w%2097152) && verify n (w/2097152) t

theorem verify_ok {n w : ℕ} {L : List ℕ} (v : verify n w L = true) (h : ℕ) (mem : h ∈ L) :
    available n h := by
  induction L generalizing w with
  | nil => simp at mem
  | cons a t ih =>
    rw [verify, Bool.and_eq_true] at v
    rcases List.mem_cons.mp mem with e|e
    · subst h; exact decode_ok v.1
    · exact ih v.2 e

def All (n : ℕ) : Prop := ∀ t ∈ candidates,
  available n t.1 ∨ available n t.2.1 ∨ available n t.2.2

theorem record_ok {n w : ℕ} (v : verify n (w/16) (group (w%16)) = true) : All n := by
  intro t e
  rcases meets ⟨w%16,by omega⟩ t e with h | h | h
  · exact .inl (verify_ok v _ h)
  · exact .inr (.inl (verify_ok v _ h))
  · exact .inr (.inr (verify_ok v _ h))

def check (lo : ℕ) (L : List ℕ) : Bool :=
  match L with
  | [] => true
  | w::t => verify lo (w/16) (group (w%16)) && check (lo+2) t

theorem extract {lo : ℕ} {ws : List ℕ} (cert : check lo ws = true)
    (i : ℕ) (le : i < ws.length) : All (lo+2*i) := by
  induction ws generalizing lo i with
  | nil => simp at le
  | cons w t ih =>
    rw [check,Bool.and_eq_true] at cert
    rw [List.length_cons] at le
    cases i with
    | zero => simpa using record_ok cert.1
    | succ j =>
      have r := ih cert.2 j (by omega)
      rwa [show lo+2+2*j = lo+2*(j+1) by omega] at r

#print axioms extract
end GN25.Hitting