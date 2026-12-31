import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial

namespace GN25.StepSets
set_option maxRecDepth 8192
def prod672 : ℕ :=
  0x11fae5861b9b536f302d81e1b3246b8941930b82d1cc7fecdb3c46b0040a74e6b9400fd7fb2fcd681141f0169fe7fafdde3711a834fd56b8d459d9d5dae6b8cc40aca154b3dcbc61907c44c0594f180197ca3d30d2f90650b4b59a694371f380dd8dc89e82105718a2a56849cdecd2d72a1a467c705b19c826c60776f8245efb7341feca48ef581f218599fbf9ff244792729b01c623c2e30857d993741da4d9d59a6bfd6165b96c1c1df292daf90c4bf258e51ac0393cd8049db139ad57bc7c7198961e81ad4e1dcfac97a51dd9971213997a41e25fa90a1dbe857295b4cc5aa417b096a52f5a7014d184b85ed4f46ede892d6370fe36894bf296b35514785e6f67ba9779182ce30dc317abdf139132069c40c409607ed63f584f9b70afe4cc91c254f568f481746b604aeaeb8579b32450e3e16b4da7c6c6a9cd1bfc7213e2cd5316f0304382e747bf1a7735749525634097566baf8aec804a4a7b97f4eb4b4ce787141a1988178e1e26c95b9b31ea20f7f2fc2f4228c773513c42f89de9d6194da237acd3be6739a38332edafa6b186b32169ae485533567cbbee8f30a5a68ecee0764d99af0857763367e52b622d40a7db0e4a239811f5c3b66a32b88e3dac549e29a3a85531133bff8af16ff287dfdcf12eb49e5a22339815b3e2a3c3824d9938c9ea100eabf371803da3228e852eed73f9c4c5d8113488d933b44bc1dbeea7b143a7ff8c6d2bf1ff48f6ef8776da48916735bac304877ec2c7b8b75ca4b5bcc698ceeff08b8fff03226c7bfcfdf5c8568a8f0170c713fc51133d601b75e4ed716ba9ab36854f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem fact : prod672 = Nat.factorial 672 := by decide +kernel

def ok (n : ℕ) : Bool :=
  if n ≤ 26 then decide n.Prime else if n ≤ 672 then Nat.beq (Nat.gcd n 403291461126605635584000000) 1 else Nat.beq (Nat.gcd n prod672) 1

theorem ok_prime {n : ℕ} (p : n.Prime) : ok n = true := by
  unfold ok
  split
  · exact decide_eq_true p
  next h =>
    split
    · change (Nat.gcd n 403291461126605635584000000 == 1) = true
      have rel := p.coprime_iff_not_dvd.mpr
        (show ¬n ∣ Nat.factorial 26 by
          intro d
          exact h ((p.dvd_factorial).mp d))
      rw [show 403291461126605635584000000 = Nat.factorial 26 by decide +kernel]
      exact beq_iff_eq.mpr rel
    next h =>
      change (Nat.gcd n prod672 == 1) = true
      have rel := p.coprime_iff_not_dvd.mpr
        (show ¬n ∣ Nat.factorial 672 by
          intro d
          exact h ((p.dvd_factorial).mp d))
      rw [fact]
      exact beq_iff_eq.mpr rel
  
def starts (a b c : ℕ) : Bool := ok b && ok a && ok c
def pair (n h a b c : ℕ) : Bool := ok (n-a) && ok (n+6*h-b) && ok (n+12*h-c)

def traps : List (ℕ × List ℕ) := [
  (262756,[1, 2, 3, 8]),
  (263042,[1, 2, 6]),
  (263056,[2, 6, 7]),
  (265606,[1, 5, 8]),
  (266404,[1, 3, 4]),
  (268124,[1, 7, 8]),
  (268196,[1, 4, 6]),
  (268208,[2, 4, 8]),
  (268714,[3, 5, 6]),
  (270392,[1, 2, 7]),
  (270668,[2, 3, 5]),
  (273704,[2, 3, 4]),
  (274166,[2, 3, 6]),
  (278288,[1, 4, 8]),
  (278666,[1, 6, 7, 8]),
  (280346,[2, 4, 6]),
  (281408,[3, 4, 6]),
  (283004,[2, 5, 7]),
  (283354,[3, 7, 8]),
  (284156,[1, 2, 3, 4]),
  (287366,[1, 3, 6]),
  (287996,[1, 4, 5]),
  (289946,[2, 6, 8]),
  (292954,[5, 6, 7]),
  (293794,[3, 4, 7]),
  (293876,[1, 3, 5]),
  (298088,[3, 4, 5]),
  (305996,[1, 3, 4, 8]),
  (308702,[1, 2, 5]),
  (312056,[1, 2, 3, 8]),
  (320746,[2, 5, 8]),
  (323186,[1, 2, 7, 8]),
  (332972,[2, 5, 6]),
  (335246,[3, 6, 7]),
  (417008,[3, 5, 8]),
  (441512,[4, 5, 6])]

def escape (a b c : ℕ) : Bool := traps.any fun T =>
  T.2.any fun h => pair T.1 h a b c || pair T.1 h c b a

def hit (u v : ℕ) : Bool :=
  let m := u*u-v*v
  let w := 2*u*v
  let a := m+w
  let b := u*u+v*v
  let c := (m-w)+(w-m)
  decide (0 < v ∧ v < u ∧ b ≤ 441560) && starts a b c && escape a b c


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

def batch (lo hi : ℕ) := clean (fun j => fast (lo+j)) (hi-lo)
theorem range_ok {lo hi u : ℕ} (cert : batch lo hi = true) (a : lo ≤ u) (b : u < hi) :
    fast u = true := by
  have q := getClean (q:=fun j => fast (lo+j)) cert (u-lo) (by omega)
  rwa [Nat.add_sub_of_le a] at q

theorem done0 : batch 0 10 = true := by decide +kernel
theorem done10 : batch 10 20 = true := by decide +kernel
theorem done20 : batch 20 30 = true := by decide +kernel
theorem done30 : batch 30 40 = true := by decide +kernel
theorem done40 : batch 40 50 = true := by decide +kernel
theorem done50 : batch 50 60 = true := by decide +kernel
theorem done60 : batch 60 70 = true := by decide +kernel
theorem done70 : batch 70 80 = true := by decide +kernel
theorem done80 : batch 80 90 = true := by decide +kernel
theorem done90 : batch 90 100 = true := by decide +kernel
theorem done100 : batch 100 110 = true := by decide +kernel
theorem done110 : batch 110 120 = true := by decide +kernel
theorem done120 : batch 120 130 = true := by decide +kernel
theorem done130 : batch 130 140 = true := by decide +kernel
theorem done140 : batch 140 150 = true := by decide +kernel
theorem done150 : batch 150 160 = true := by decide +kernel
theorem done160 : batch 160 170 = true := by decide +kernel
theorem done170 : batch 170 180 = true := by decide +kernel
theorem done180 : batch 180 190 = true := by decide +kernel
theorem done190 : batch 190 200 = true := by decide +kernel
theorem done200 : batch 200 210 = true := by decide +kernel
theorem done210 : batch 210 220 = true := by decide +kernel
theorem done220 : batch 220 230 = true := by decide +kernel
theorem done230 : batch 230 240 = true := by decide +kernel
theorem done240 : batch 240 250 = true := by decide +kernel
theorem done250 : batch 250 260 = true := by decide +kernel
theorem done260 : batch 260 270 = true := by decide +kernel
theorem done270 : batch 270 280 = true := by decide +kernel
theorem done280 : batch 280 290 = true := by decide +kernel
theorem done290 : batch 290 300 = true := by decide +kernel
theorem done300 : batch 300 310 = true := by decide +kernel
theorem done310 : batch 310 320 = true := by decide +kernel
theorem done320 : batch 320 330 = true := by decide +kernel
theorem done330 : batch 330 340 = true := by decide +kernel
theorem done340 : batch 340 350 = true := by decide +kernel
theorem done350 : batch 350 360 = true := by decide +kernel
theorem done360 : batch 360 370 = true := by decide +kernel
theorem done370 : batch 370 380 = true := by decide +kernel
theorem done380 : batch 380 390 = true := by decide +kernel
theorem done390 : batch 390 400 = true := by decide +kernel
theorem done400 : batch 400 410 = true := by decide +kernel
theorem done410 : batch 410 420 = true := by decide +kernel
theorem done420 : batch 420 430 = true := by decide +kernel
theorem done430 : batch 430 440 = true := by decide +kernel
theorem done440 : batch 440 450 = true := by decide +kernel
theorem done450 : batch 450 460 = true := by decide +kernel
theorem done460 : batch 460 470 = true := by decide +kernel
theorem done470 : batch 470 480 = true := by decide +kernel
theorem done480 : batch 480 490 = true := by decide +kernel
theorem done490 : batch 490 500 = true := by decide +kernel
theorem done500 : batch 500 510 = true := by decide +kernel
theorem done510 : batch 510 520 = true := by decide +kernel
theorem done520 : batch 520 530 = true := by decide +kernel
theorem done530 : batch 530 540 = true := by decide +kernel
theorem done540 : batch 540 550 = true := by decide +kernel
theorem done550 : batch 550 560 = true := by decide +kernel
theorem done560 : batch 560 570 = true := by decide +kernel
theorem done570 : batch 570 580 = true := by decide +kernel
theorem done580 : batch 580 590 = true := by decide +kernel
theorem done590 : batch 590 600 = true := by decide +kernel
theorem done600 : batch 600 610 = true := by decide +kernel
theorem done610 : batch 610 620 = true := by decide +kernel
theorem done620 : batch 620 630 = true := by decide +kernel
theorem done630 : batch 630 640 = true := by decide +kernel
theorem done640 : batch 640 650 = true := by decide +kernel
theorem done650 : batch 650 660 = true := by decide +kernel
theorem done660 : batch 660 665 = true := by decide +kernel

theorem confirm (u : ℕ) (b : u < 665) : fast u = true := by
  by_cases h0 : u < 10
  · exact range_ok done0 (by omega) h0
  by_cases h10 : u < 20
  · exact range_ok done10 (by omega) h10
  by_cases h20 : u < 30
  · exact range_ok done20 (by omega) h20
  by_cases h30 : u < 40
  · exact range_ok done30 (by omega) h30
  by_cases h40 : u < 50
  · exact range_ok done40 (by omega) h40
  by_cases h50 : u < 60
  · exact range_ok done50 (by omega) h50
  by_cases h60 : u < 70
  · exact range_ok done60 (by omega) h60
  by_cases h70 : u < 80
  · exact range_ok done70 (by omega) h70
  by_cases h80 : u < 90
  · exact range_ok done80 (by omega) h80
  by_cases h90 : u < 100
  · exact range_ok done90 (by omega) h90
  by_cases h100 : u < 110
  · exact range_ok done100 (by omega) h100
  by_cases h110 : u < 120
  · exact range_ok done110 (by omega) h110
  by_cases h120 : u < 130
  · exact range_ok done120 (by omega) h120
  by_cases h130 : u < 140
  · exact range_ok done130 (by omega) h130
  by_cases h140 : u < 150
  · exact range_ok done140 (by omega) h140
  by_cases h150 : u < 160
  · exact range_ok done150 (by omega) h150
  by_cases h160 : u < 170
  · exact range_ok done160 (by omega) h160
  by_cases h170 : u < 180
  · exact range_ok done170 (by omega) h170
  by_cases h180 : u < 190
  · exact range_ok done180 (by omega) h180
  by_cases h190 : u < 200
  · exact range_ok done190 (by omega) h190
  by_cases h200 : u < 210
  · exact range_ok done200 (by omega) h200
  by_cases h210 : u < 220
  · exact range_ok done210 (by omega) h210
  by_cases h220 : u < 230
  · exact range_ok done220 (by omega) h220
  by_cases h230 : u < 240
  · exact range_ok done230 (by omega) h230
  by_cases h240 : u < 250
  · exact range_ok done240 (by omega) h240
  by_cases h250 : u < 260
  · exact range_ok done250 (by omega) h250
  by_cases h260 : u < 270
  · exact range_ok done260 (by omega) h260
  by_cases h270 : u < 280
  · exact range_ok done270 (by omega) h270
  by_cases h280 : u < 290
  · exact range_ok done280 (by omega) h280
  by_cases h290 : u < 300
  · exact range_ok done290 (by omega) h290
  by_cases h300 : u < 310
  · exact range_ok done300 (by omega) h300
  by_cases h310 : u < 320
  · exact range_ok done310 (by omega) h310
  by_cases h320 : u < 330
  · exact range_ok done320 (by omega) h320
  by_cases h330 : u < 340
  · exact range_ok done330 (by omega) h330
  by_cases h340 : u < 350
  · exact range_ok done340 (by omega) h340
  by_cases h350 : u < 360
  · exact range_ok done350 (by omega) h350
  by_cases h360 : u < 370
  · exact range_ok done360 (by omega) h360
  by_cases h370 : u < 380
  · exact range_ok done370 (by omega) h370
  by_cases h380 : u < 390
  · exact range_ok done380 (by omega) h380
  by_cases h390 : u < 400
  · exact range_ok done390 (by omega) h390
  by_cases h400 : u < 410
  · exact range_ok done400 (by omega) h400
  by_cases h410 : u < 420
  · exact range_ok done410 (by omega) h410
  by_cases h420 : u < 430
  · exact range_ok done420 (by omega) h420
  by_cases h430 : u < 440
  · exact range_ok done430 (by omega) h430
  by_cases h440 : u < 450
  · exact range_ok done440 (by omega) h440
  by_cases h450 : u < 460
  · exact range_ok done450 (by omega) h450
  by_cases h460 : u < 470
  · exact range_ok done460 (by omega) h460
  by_cases h470 : u < 480
  · exact range_ok done470 (by omega) h470
  by_cases h480 : u < 490
  · exact range_ok done480 (by omega) h480
  by_cases h490 : u < 500
  · exact range_ok done490 (by omega) h490
  by_cases h500 : u < 510
  · exact range_ok done500 (by omega) h500
  by_cases h510 : u < 520
  · exact range_ok done510 (by omega) h510
  by_cases h520 : u < 530
  · exact range_ok done520 (by omega) h520
  by_cases h530 : u < 540
  · exact range_ok done530 (by omega) h530
  by_cases h540 : u < 550
  · exact range_ok done540 (by omega) h540
  by_cases h550 : u < 560
  · exact range_ok done550 (by omega) h550
  by_cases h560 : u < 570
  · exact range_ok done560 (by omega) h560
  by_cases h570 : u < 580
  · exact range_ok done570 (by omega) h570
  by_cases h580 : u < 590
  · exact range_ok done580 (by omega) h580
  by_cases h590 : u < 600
  · exact range_ok done590 (by omega) h590
  by_cases h600 : u < 610
  · exact range_ok done600 (by omega) h600
  by_cases h610 : u < 620
  · exact range_ok done610 (by omega) h610
  by_cases h620 : u < 630
  · exact range_ok done620 (by omega) h620
  by_cases h630 : u < 640
  · exact range_ok done630 (by omega) h630
  by_cases h640 : u < 650
  · exact range_ok done640 (by omega) h640
  by_cases h650 : u < 660
  · exact range_ok done650 (by omega) h650
  exact range_ok done660 (by omega) b

theorem no_hit : ∀ u v : Fin 665, hit u.val v.val = false := by
  intro u v
  by_cases e : v.val < u.val
  · have eq := getClean (q:=fun k => !hit u.val k) (confirm u.val u.isLt) v.val e
    simpa using eq
  · simp [hit,e]
#print axioms no_hit
#print axioms ok_prime
def candidates : List (ℕ × ℕ × ℕ) := [
  (1,3,7),
  (1,4,7),
  (1,5,6),
  (1,5,7),
  (2,3,7),
  (2,4,5),
  (2,4,7),
  (3,5,7),
  (3,6,8),
  (4,5,7),
  (4,5,8),
  (4,6,7),
  (4,6,8),
  (4,7,8),
  (5,6,8),
  (5,7,8)]

theorem count : candidates.length = 16 ∧ candidates.Nodup ∧
    ∀ t ∈ candidates, 1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 8 := by decide +kernel

theorem exhaustive : ∀ i j k : Fin 9, 1 ≤ i.val → i.val < j.val → j.val < k.val →
    (i.val,j.val,k.val) ∈ candidates ∨
    traps.any (fun T => decide (i.val ∈ T.2 ∧ j.val ∈ T.2 ∧ k.val ∈ T.2)) = true := by decide +kernel
#print axioms exhaustive
end GN25.StepSets
