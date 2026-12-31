import Chart29

namespace GN25.Sieve.Advanced
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem belowLoss (z : ℕ) (A : List ℕ) (r k : ℕ) (lt : r < k) :
    (z &&& (A.getD r 0)) % 4095 ≤ loss z A k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [loss]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with h|h
    · subst r; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem lookup (p j : ℕ) (h : j < p) (f : ℕ → ℕ) :
    ((List.range p).map f).getD j 0 = f j := by
  simp [List.getD, h]

def early4 (m : ℕ) (t : Row) : Bool :=
  !bad 5 (m%5) t && !bad 7 (m%7) t && !bad 11 (m%11) t && !bad 13 (m%13) t

def passed29 (m : ℕ) (t : Row) : Bool :=
  early4 m t && !bad 17 (m%17) t && !bad 19 (m%19) t &&
    !bad 23 (m%23) t && !bad 29 (m%29) t

def lost29 (m p : ℕ) (t : Row) : Bool := early4 m t && bad p (m%p) t

theorem union29 (L : List Row) (m : ℕ) :
    L.countP (early4 m) ≤ L.countP (passed29 m) + L.countP (lost29 m 17) +
      L.countP (lost29 m 19) + L.countP (lost29 m 23) + L.countP (lost29 m 29) := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    have e : (if early4 m a then 1 else 0 : ℕ) ≤ (if passed29 m a then 1 else 0) +
        (if lost29 m 17 a then 1 else 0) + (if lost29 m 19 a then 1 else 0) +
        (if lost29 m 23 a then 1 else 0) + (if lost29 m 29 a then 1 else 0) := by
      unfold passed29 lost29
      cases early4 m a <;> cases bad 17 (m%17) a <;> cases bad 19 (m%19) a <;>
        cases bad 23 (m%23) a <;> cases bad 29 (m%29) a <;> decide
    simp only [List.countP_cons]
    omega

theorem count29 (L : List Row) (len : L.length < 4095) (ok : certified L = true)
    (m : ℕ) : 29 ≤ (L.filter (passed29 m)).length := by
  unfold certified at ok
  have a := getClean ok (m%5) (Nat.mod_lt _ (by decide))
  unfold block at a
  have b := getClean a (m%7) (Nat.mod_lt _ (by decide))
  have cc := getClean b (m%11) (Nat.mod_lt _ (by decide))
  have c := getClean cc (m%13) (Nat.mod_lt _ (by decide))
  let z := pack (early4 m) L
  have bound : 29 + loss z (forbidden L 17) 17 + loss z (forbidden L 19) 19 + loss z (forbidden L 23) 23 +
      loss z (forbidden L 29) 29 ≤ z % 4095 := by
    unfold margin allowed at c
    rw [lookup 5 (m%5) (Nat.mod_lt m (by decide)), lookup 7 (m%7) (Nat.mod_lt m (by decide)),
        lookup 11 (m%11) (Nat.mod_lt m (by decide)), lookup 13 (m%13) (Nat.mod_lt m (by decide))] at c
    simp only [pack_and] at c
    exact of_decide_eq_true c
  have each (p : ℕ) (hp : 0 < p) : L.countP (lost29 m p) ≤ loss z (forbidden L p) p := by
    have h := belowLoss z (forbidden L p) (m%p) p (Nat.mod_lt _ hp)
    unfold forbidden at h
    rw [lookup p (m%p) (Nat.mod_lt m hp)] at h
    unfold z at h
    rw [pack_and,pack_count _ _ len] at h
    exact h
  have zc : z % 4095 = L.countP (early4 m) := pack_count _ _ len
  rw [← List.countP_eq_length_filter]
  have h := union29 L m
  have h1 := each 17 (by decide)
  have h2 := each 19 (by decide)
  have h3 := each 23 (by decide)
  have h4 := each 29 (by decide)
  omega
theorem candidates29 (done1 : certified rows1 = true) (done2 : certified rows2 = true) (m : ℕ) :
    ∃ L : List Row, L.Nodup ∧ 29 ≤ L.length ∧
      ∀ t ∈ L, valid (m%3) t ∧ passed29 m t = true := by
  suffices help : ∀ (r : ℕ) (L : List Row), m%3 = 0 ∨ m%3 = r →
      L.Nodup → L.length < 4095 → L.all (fun x => decide (valid r x)) = true →
      certified L = true → ∃ L : List Row, L.Nodup ∧ 29 ≤ L.length ∧
      ∀ t ∈ L, valid (m%3) t ∧ passed29 m t = true by
    by_cases h : m%3 = 2
    · exact help 2 rows2 (.inr h) (sorted sorted2) len2 valid2 done2
    · exact help 1 rows1 (by omega) (sorted sorted1) len1 valid1 done1
  intro r L e nd len vr ok
  refine ⟨L.filter (passed29 m), nd.filter _, count29 L len ok m, ?_⟩
  intro t ht
  obtain ⟨mem,pass⟩ := List.mem_filter.mp ht
  have v : valid r t := of_decide_eq_true (List.all_eq_true.mp vr t mem)
  refine ⟨?_,pass⟩
  rcases e with e|e
  · rw [e]
    obtain ⟨hl,hu,la,lb,lc,pa,pb,pc,ne,q,uv,vw,uw,e2,e3,_⟩ := v
    exact ⟨hl,hu,la,lb,lc,pa,pb,pc,ne,q,uv,vw,uw,e2,e3,e3⟩
  · rwa [e]

def wheel29 : ℕ := 2*3*5*7*11*13*17*19*23*29

def screened29 (n : ℕ) (t : Row) : Prop :=
  let x := n - t.a
  let y := n + 6*t.h - t.b
  let z := n + 12*t.h - t.c
  1 ≤ t.h ∧ t.h ≤ 8 ∧ t.a.Prime ∧ t.b.Prime ∧ t.c.Prime ∧
  t.a ≠ t.c ∧ t.a^2 + t.c^2 = 2*t.b^2 ∧
  45 ≤ x ∧ 45 ≤ y ∧ 45 ≤ z ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
  Nat.Coprime wheel29 (x*y*z)

theorem lift29 {n : ℕ} (lo : 262144 ≤ n) (ev : n % 2 = 0) (t : Row)
    (V : valid ((n+96)%3) t) (P : passed29 (n+96) t = true) : screened29 n t := by
  obtain ⟨hl,hu,la,lb,lc,pa,pb,pc,ne,q,uv,vw,uw,e2,_,e3⟩ := V
  refine ⟨hl,hu,pa.prime,pb.prime,pc.prime,ne,q,by omega,by omega,by omega,?_,?_,?_,?_⟩
  · unfold Row.u Row.v at uv; omega
  · unfold Row.v Row.w at vw; omega
  · unfold Row.u Row.w at uw; omega
  let m := n+96
  have u : t.u ≤ m := by unfold Row.u m; omega
  have v : t.v ≤ m := by unfold Row.v m; omega
  have w : t.w ≤ m := by unfold Row.w m; omega
  have h2 : bad 2 (m%2) t = false := by rwa [show m%2 = 0 by unfold m; omega]
  have h (p : ℕ) := fun (a : p.Prime) => clean_factor p m t a u v w
  simp only [passed29, early4, Bool.and_eq_true, Bool.not_eq_true'] at P
  obtain ⟨⟨⟨⟨⟨⟨⟨e5,e7⟩,e11⟩,e13⟩,e17⟩,e19⟩,e23⟩,e29⟩ := P
  rw [show n-t.a = m-t.u by unfold m Row.u; omega,
      show n+6*t.h-t.b = m-t.v by unfold m Row.v; omega,
      show n+12*t.h-t.c = m-t.w by unfold m Row.w; omega]
  simp only [wheel29, Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h 2 (by decide) h2,h 3 (by decide) e3⟩,h 5 (by decide) e5⟩,
    h 7 (by decide) e7⟩,h 11 (by decide) e11⟩,h 13 (by decide) e13⟩,
    h 17 (by decide) e17⟩,h 19 (by decide) e19⟩,h 23 (by decide) e23⟩,h 29 (by decide) e29⟩

theorem lower (done1 : certified rows1 = true) (done2 : certified rows2 = true) {n : ℕ} (lo : 262144 ≤ n) (ev : n % 2 = 0) :
    ∃ L : List Row, L.Nodup ∧ 29 ≤ L.length ∧ ∀ t ∈ L, screened29 n t := by
  obtain ⟨L,nd,cnt,good⟩ := candidates29 done1 done2 (n+96)
  exact ⟨L,nd,cnt,fun t ht => lift29 lo ev t (good t ht).1 (good t ht).2⟩

theorem twenty_nine {n : ℕ} (lo : 262144 ≤ n) (ev : n % 2 = 0) :
    ∃ L : List Row, L.Nodup ∧ 29 ≤ L.length ∧ ∀ t ∈ L, screened29 n t := lower checked1 checked2 lo ev

#print axioms twenty_nine
end GN25.Sieve.Advanced
