import MaskCore
import Plus1
import Plus2
import Plus3
import Plus4
import Plus5
import Plus6
import Plus7
import Plus8
import Plus9
import Plus10
import Plus11

/-!
# Which fixed sets of steps work throughout the initial interval?

Bit h-1 denotes the step h in 1 through 8. The interval is inclusive.
The table masks in Support.lean is computed from certified obstructions.
Each mask left in it is checked on all the even inputs using explicit witnesses.
-/
namespace GN25.Support
open GN25.Fixed GN25.Classification

theorem all_inputs {n : ℕ} (r : InRange n) : AllMasks n := by
  obtain ⟨lo,hi,ev⟩ := r
  have even : n%2 = 0 := by obtain ⟨k,rfl⟩ := ev; omega
  by_cases h262144 : n < 278528
  · exact part262144_278528 (by omega) h262144 even
  by_cases h278528 : n < 294912
  · exact part278528_294912 (by omega) h278528 even
  by_cases h294912 : n < 311296
  · exact part294912_311296 (by omega) h294912 even
  by_cases h311296 : n < 327680
  · exact part311296_327680 (by omega) h311296 even
  by_cases h327680 : n < 344064
  · exact part327680_344064 (by omega) h327680 even
  by_cases h344064 : n < 360448
  · exact part344064_360448 (by omega) h344064 even
  by_cases h360448 : n < 376832
  · exact part360448_376832 (by omega) h360448 even
  by_cases h376832 : n < 393216
  · exact part376832_393216 (by omega) h376832 even
  by_cases h393216 : n < 409600
  · exact part393216_409600 (by omega) h393216 even
  by_cases h409600 : n < 425984
  · exact part409600_425984 (by omega) h409600 even
  exact part425984_441514 (by omega) (by omega) even

theorem exactly_174 :
    masks.length = 174 ∧ masks.Nodup ∧ ∀ m < 256, (CoversMask m ↔ m ∈ masks) :=
  ⟨all_masks.1,all_masks.2,mask_criterion all_inputs⟩

theorem avoid_three {n : ℕ} (r : InRange n) (i j k : ℕ)
    (hi : i ≤ 8) (hj : j ≤ 8) (hk : k ≤ 8) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 8 ∧ h ≠ i ∧ h ≠ j ∧ h ≠ k ∧ AtStep n h :=
  skip all_inputs r i j k hi hj hk

theorem at_least_four {n : ℕ} (r : InRange n) :
    ∃ L : List ℕ, L.length = 4 ∧ L.Nodup ∧ ∀ h ∈ L, 1 ≤ h ∧ h ≤ 8 ∧ AtStep n h := by
  obtain ⟨a,la,ha,_,_,_,A⟩ := avoid_three r 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨b,lb,hb,ba,_,_,B⟩ := avoid_three r a a a ha ha ha
  obtain ⟨c,lc,hc,ca,cb,_,C⟩ := avoid_three r a b b ha hb hb
  obtain ⟨d,ld,hd,da,db,dc,D⟩ := avoid_three r a b c ha hb hc
  refine ⟨[d,c,b,a],rfl,by simp [ba,ca,cb,da,db,dc],?_⟩
  intro h e
  simp at e
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨ld,hd,D⟩
  · exact ⟨lc,hc,C⟩
  · exact ⟨lb,hb,B⟩
  · exact ⟨la,ha,A⟩

theorem tight :
    InRange 284156 ∧ ∀ h : ℕ, 1 ≤ h → h ≤ 8 →
      (AtStep 284156 h ↔ h ∈ ([5,6,7,8] : List ℕ)) := by
  refine ⟨⟨by decide,by decide,⟨142078,by decide⟩⟩,?_⟩
  intro h lo hi
  rw [GN25.Short.exactly_last_four lo hi]
  simp
  omega

#print axioms exactly_174
#print axioms sizes
#print axioms avoid_three
#print axioms at_least_four
#print axioms tight
end GN25.Support
