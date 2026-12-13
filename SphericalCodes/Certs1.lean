module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SphericalCodes.Core

@[expose] public section
noncomputable section
open Finset
open scoped RealInnerProductSpace Classical
namespace Spherical

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem tau5 {C : Finset (E 5)} (h : IsSphericalCode 5 (1/2) C) : C.card ≤ 48 := by
  let f := fun t : ℝ => (96) * (t - (1/2)) * (1+t)^0 * ((5/96) * t^0 + (7/16) * t^1 + (49/96) * t^2)^2
  have hp : PositiveOn 5 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (353/72) * P 5 1 t + (371/36) * P 5 2 t + (623/44) * P 5 3 t + (833/72) * P 5 4 t + (2401/396) * P 5 5 t := by
      funext t
      unfold f P
      have z0 : zonal 5 t 1 0 = 1 := rfl
      have z1 : zonal 5 t 1 1 = t := rfl
      have z2 : zonal 5 t 1 2 = ((-1/4) * t^0 + (5/4) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 5 t 1 3 = ((-3/4) * t^1 + (7/4) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 5 t 1 4 = ((1/8) * t^0 + (-7/4) * t^2 + (21/8) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 5 t 1 5 = ((5/8) * t^1 + (-15/4) * t^3 + (33/8) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      rw [z1, z2, z3, z4, z5]
      ring
    rw [eq]
    repeat' first | apply pos_add | (apply pos_term <;> norm_num)
  have hs : ∀ t ∈ Set.Icc (-1 : ℝ) (1/2), f t ≤ 0 := by
    intro t ht
    have hm : 0 ≤ 1+t := by linarith [ht.1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ht.2))
        (pow_nonneg hm _)) (sq_nonneg _)
  have hu := basic_bound h 1 f (by norm_num) (by norm_num [f]) hp hs
  have hh : (C.card:ℝ) < ((48+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau10 {C : Finset (E 10)} (h : IsSphericalCode 10 (1/2) C) : C.card ≤ 605 := by
  let f := fun t : ℝ => (1210) * (t - (1/2)) * (1+t)^0 * ((-1/121) * t^0 + (10/121) * t^1 + (56/121) * t^2 + (56/121) * t^3)^2
  have hp : PositiveOn 10 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (95/11) * P 10 1 t + (369/11) * P 10 2 t + (905/11) * P 10 3 t + (1500/11) * P 10 4 t + (1773/11) * P 10 5 t + (1365/11) * P 10 6 t + (637/11) * P 10 7 t := by
      funext t
      unfold f P
      have z0 : zonal 10 t 1 0 = 1 := rfl
      have z1 : zonal 10 t 1 1 = t := rfl
      have z2 : zonal 10 t 1 2 = ((-1/9) * t^0 + (10/9) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 10 t 1 3 = ((-1/3) * t^1 + (4/3) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 10 t 1 4 = ((1/33) * t^0 + (-8/11) * t^2 + (56/33) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 10 t 1 5 = ((5/33) * t^1 + (-140/99) * t^3 + (224/99) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 10 t 1 6 = ((-5/429) * t^0 + (70/143) * t^2 + (-1120/429) * t^4 + (448/143) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 10 t 1 7 = ((-35/429) * t^1 + (560/429) * t^3 + (-672/143) * t^5 + (640/143) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      rw [z1, z2, z3, z4, z5, z6, z7]
      ring
    rw [eq]
    repeat' first | apply pos_add | (apply pos_term <;> norm_num)
  have hs : ∀ t ∈ Set.Icc (-1 : ℝ) (1/2), f t ≤ 0 := by
    intro t ht
    have hm : 0 ≤ 1+t := by linarith [ht.1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ht.2))
        (pow_nonneg hm _)) (sq_nonneg _)
  have hu := basic_bound h 1 f (by norm_num) (by norm_num [f]) hp hs
  have hh : (C.card:ℝ) < ((605+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau15 {C : Finset (E 15)} (h : IsSphericalCode 15 (1/2) C) : C.card ≤ 5460 := by
  let f := fun t : ℝ => (70992/13) * (t - (1/2)) * (1+t)^1 * ((-7/696) * t^0 + (-19/1392) * t^1 + (247/696) * t^2 + (931/1392) * t^3)^2
  have hp : PositiveOn 15 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (5361/377) * P 15 1 t + (663986/8671) * P 15 2 t + (185326/667) * P 15 3 t + (27939597/43355) * P 15 4 t + (10979467/9425) * P 15 5 t + (8429654/6003) * P 15 6 t + (276054534/216775) * P 15 7 t + (235758992/390195) * P 15 8 t := by
      funext t
      unfold f P
      have z0 : zonal 15 t 1 0 = 1 := rfl
      have z1 : zonal 15 t 1 1 = t := rfl
      have z2 : zonal 15 t 1 2 = ((-1/14) * t^0 + (15/14) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 15 t 1 3 = ((-3/14) * t^1 + (17/14) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 15 t 1 4 = ((3/224) * t^0 + (-51/112) * t^2 + (323/224) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 15 t 1 5 = ((15/224) * t^1 + (-95/112) * t^3 + (57/32) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 15 t 1 6 = ((-5/1344) * t^0 + (95/448) * t^2 + (-95/64) * t^4 + (437/192) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 15 t 1 7 = ((-5/192) * t^1 + (35/64) * t^3 + (-161/64) * t^5 + (575/192) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 15 t 1 8 = ((1/768) * t^0 + (-7/64) * t^2 + (161/128) * t^4 + (-805/192) * t^6 + (1035/256) * t^8) := by
        rw [zonal, z7, z6]
        push_cast
        ring
      rw [z1, z2, z3, z4, z5, z6, z7, z8]
      ring
    rw [eq]
    repeat' first | apply pos_add | (apply pos_term <;> norm_num)
  have hs : ∀ t ∈ Set.Icc (-1 : ℝ) (1/2), f t ≤ 0 := by
    intro t ht
    have hm : 0 ≤ 1+t := by linarith [ht.1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ht.2))
        (pow_nonneg hm _)) (sq_nonneg _)
  have hu := basic_bound h 1 f (by norm_num) (by norm_num [f]) hp hs
  have hh : (C.card:ℝ) < ((5460+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau20 {C : Finset (E 20)} (h : IsSphericalCode 20 (1/2) C) : C.card ≤ 39655 := by
  let f := fun t : ℝ => (79310) * (t - (1/2)) * (1+t)^0 * ((-1/721) * t^0 + (-18/721) * t^1 + (12/721) * t^2 + (312/721) * t^3 + (416/721) * t^4)^2
  have hp : PositiveOn 20 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (12900/721) * P 20 1 t + (90079/721) * P 20 2 t + (5467820/9373) * P 20 3 t + (182970/103) * P 20 4 t + (5778850/1339) * P 20 5 t + (745085/103) * P 20 6 t + (126327960/12257) * P 20 7 t + (6249100/721) * P 20 8 t + (81238300/12257) * P 20 9 t := by
      funext t
      unfold f P
      have z0 : zonal 20 t 1 0 = 1 := rfl
      have z1 : zonal 20 t 1 1 = t := rfl
      have z2 : zonal 20 t 1 2 = ((-1/19) * t^0 + (20/19) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 20 t 1 3 = ((-3/19) * t^1 + (22/19) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 20 t 1 4 = ((1/133) * t^0 + (-44/133) * t^2 + (176/133) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 20 t 1 5 = ((5/133) * t^1 + (-80/133) * t^3 + (208/133) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 20 t 1 6 = ((-5/3059) * t^0 + (360/3059) * t^2 + (-3120/3059) * t^4 + (832/437) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 20 t 1 7 = ((-5/437) * t^1 + (130/437) * t^3 + (-728/437) * t^5 + (1040/437) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 20 t 1 8 = ((1/2185) * t^0 + (-104/2185) * t^2 + (1456/2185) * t^4 + (-5824/2185) * t^6 + (6656/2185) * t^8) := by
        rw [zonal, z7, z6]
        push_cast
        ring
      have z9 : zonal 20 t 1 9 = ((9/2185) * t^1 + (-336/2185) * t^3 + (3024/2185) * t^5 + (-9216/2185) * t^7 + (8704/2185) * t^9) := by
        rw [zonal, z8, z7]
        push_cast
        ring
      rw [z1, z2, z3, z4, z5, z6, z7, z8, z9]
      ring
    rw [eq]
    repeat' first | apply pos_add | (apply pos_term <;> norm_num)
  have hs : ∀ t ∈ Set.Icc (-1 : ℝ) (1/2), f t ≤ 0 := by
    intro t ht
    have hm : 0 ≤ 1+t := by linarith [ht.1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ht.2))
        (pow_nonneg hm _)) (sq_nonneg _)
  have hu := basic_bound h 1 f (by norm_num) (by norm_num [f]) hp hs
  have hh : (C.card:ℝ) < ((39655+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem angle6 {C : Finset (E 6)} (h : IsSphericalCode 6 (1/4) C) : C.card ≤ 27 := by
  let f := fun t : ℝ => (36) * (t - (1/4)) * (1+t)^0 * ((1/3) * t^0 + (2/3) * t^1)^2
  have hp : PositiveOn 6 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (6) * P 6 1 t + (10) * P 6 2 t + (10) * P 6 3 t := by
      funext t
      unfold f P
      have z0 : zonal 6 t 1 0 = 1 := rfl
      have z1 : zonal 6 t 1 1 = t := rfl
      have z2 : zonal 6 t 1 2 = ((-1/5) * t^0 + (6/5) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 6 t 1 3 = ((-3/5) * t^1 + (8/5) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      rw [z1, z2, z3]
      ring
    rw [eq]
    repeat' first | apply pos_add | (apply pos_term <;> norm_num)
  have hs : ∀ t ∈ Set.Icc (-1 : ℝ) (1/4), f t ≤ 0 := by
    intro t ht
    have hm : 0 ≤ 1+t := by linarith [ht.1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ht.2))
        (pow_nonneg hm _)) (sq_nonneg _)
  have hu := basic_bound h 1 f (by norm_num) (by norm_num [f]) hp hs
  have hh : (C.card:ℝ) < ((27+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

end Spherical
