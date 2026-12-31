import ClassCore
import Support

namespace GN25.Support
open GN25.StepSets GN25.Fixed GN25.Classification

def CoversMask (m : ℕ) : Prop :=
  ∀ n : ℕ, InRange n → ∃ h ∈ steps m, AtStep n h

theorem failure {m : ℕ} (e : blockedMask m = true) :
    ∃ n : ℕ, InRange n ∧ Instance n ∧ ∀ h ∈ steps m, ¬AtStep n h := by
  obtain ⟨⟨n,T⟩,mem,v⟩ := List.any_eq_true.mp e
  have b := bounds _ mem
  have ev : n%2 = 0 := b.2.1
  refine ⟨n,⟨b.1,b.2.2.1,⟨n/2,by omega⟩⟩,solved mem,?_⟩
  intro h hs
  have H : h ∈ T := of_decide_eq_true (List.all_eq_true.mp v h hs)
  exact blocked mem H

theorem mask_criterion (table : ∀ {n : ℕ}, InRange n → AllMasks n)
    (m : ℕ) (hm : m < 256) : CoversMask m ↔ m ∈ masks := by
  constructor
  · intro g
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hm,?_⟩
    cases b : blockedMask m with
    | false => rfl
    | true =>
      obtain ⟨n,a,_,v⟩ := failure b
      obtain ⟨h,e,k⟩ := g n a
      exact False.elim (v h e k)
  · intro mem n hn
    obtain ⟨h,e,g⟩ := table hn m mem
    exact ⟨h,e,lift_step g⟩

def flag (i : ℕ) := if i = 0 then 0 else 2^(i-1)
def remaining (i j k : ℕ) := 255 ^^^ (flag i ||| flag j ||| flag k)

theorem remaining_ok : ∀ i j k : Fin 9,
    let m := remaining i.val j.val k.val
    m < 256 ∧ blockedMask m = false ∧
    ∀ h ∈ steps m, 1 ≤ h ∧ h ≤ 8 ∧ h ≠ i.val ∧ h ≠ j.val ∧ h ≠ k.val :=
  by decide +kernel

theorem skip (table : ∀ {n : ℕ}, InRange n → AllMasks n)
    {n : ℕ} (r : InRange n) (i j k : ℕ) (hi : i ≤ 8) (hj : j ≤ 8) (hk : k ≤ 8) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 8 ∧ h ≠ i ∧ h ≠ j ∧ h ≠ k ∧ AtStep n h := by
  let m := remaining i j k
  have e : m < 256 ∧ blockedMask m = false ∧
      ∀ h ∈ steps m, 1 ≤ h ∧ h ≤ 8 ∧ h ≠ i ∧ h ≠ j ∧ h ≠ k :=
    remaining_ok ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
  have g : m ∈ masks :=
    List.mem_filter.mpr ⟨List.mem_range.mpr e.1,by simp [e.2.1]⟩
  obtain ⟨h,mem,p⟩ := (mask_criterion table m e.1).mpr g n r
  obtain ⟨a,b,c,d,f⟩ := e.2.2 h mem
  exact ⟨h,a,b,c,d,f,p⟩

#print axioms mask_criterion
#print axioms skip
end GN25.Support