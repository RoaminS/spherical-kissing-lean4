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

theorem tau6 {C : Finset (E 6)} (h : IsSphericalCode 6 (1/2) C) : C.card ≤ 84 := by
  let f := fun t : ℝ => (84) * (t - (1/2)) * (1+t)^1 * ((1/35) * t^0 + (2/5) * t^1 + (4/7) * t^2)^2
  have hp : PositiveOn 6 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (27/5) * P 6 1 t + (338/25) * P 6 2 t + (107/5) * P 6 3 t + (3909/175) * P 6 4 t + (76/5) * P 6 5 t + (36/7) * P 6 6 t := by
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
      have z4 : zonal 6 t 1 4 = ((3/35) * t^0 + (-48/35) * t^2 + (16/7) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 6 t 1 5 = ((3/7) * t^1 + (-20/7) * t^3 + (24/7) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 6 t 1 6 = ((-1/21) * t^0 + (10/7) * t^2 + (-40/7) * t^4 + (16/3) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      rw [z1, z2, z3, z4, z5, z6]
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
  have hh : (C.card:ℝ) < ((84+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau11 {C : Finset (E 11)} (h : IsSphericalCode 11 (1/2) C) : C.card ≤ 945 := by
  let f := fun t : ℝ => (43472/23) * (t - (1/2)) * (1+t)^0 * ((-3/304) * t^0 + (17/304) * t^1 + (135/304) * t^2 + (155/304) * t^3)^2
  have hp : PositiveOn 11 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (144683/14858) * P 11 1 t + (604695/14858) * P 11 2 t + (15479420/141151) * P 11 3 t + (1616450/8303) * P 11 4 t + (3803085/14858) * P 11 5 t + (59734675/282302) * P 11 6 t + (17177875/141151) * P 11 7 t := by
      funext t
      unfold f P
      have z0 : zonal 11 t 1 0 = 1 := rfl
      have z1 : zonal 11 t 1 1 = t := rfl
      have z2 : zonal 11 t 1 2 = ((-1/10) * t^0 + (11/10) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 11 t 1 3 = ((-3/10) * t^1 + (13/10) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 11 t 1 4 = ((1/40) * t^0 + (-13/20) * t^2 + (13/8) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 11 t 1 5 = ((1/8) * t^1 + (-5/4) * t^3 + (17/8) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 11 t 1 6 = ((-1/112) * t^0 + (45/112) * t^2 + (-255/112) * t^4 + (323/112) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 11 t 1 7 = ((-1/16) * t^1 + (17/16) * t^3 + (-323/80) * t^5 + (323/80) * t^7) := by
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
  have hh : (C.card:ℝ) < ((945+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau16 {C : Finset (E 16)} (h : IsSphericalCode 16 (1/2) C) : C.card ≤ 8364 := by
  let f := fun t : ℝ => (16728) * (t - (1/2)) * (1+t)^0 * ((-3/697) * t^0 + (-12/697) * t^1 + (96/697) * t^2 + (352/697) * t^3 + (264/697) * t^4)^2
  have hp : PositiveOn 16 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (548/41) * P 16 1 t + (3213/41) * P 16 2 t + (1702880/5863) * P 16 3 t + (30532/41) * P 16 4 t + (8272800/5863) * P 16 5 t + (80940/41) * P 16 6 t + (1070688/533) * P 16 7 t + (56430/41) * P 16 8 t + (248292/533) * P 16 9 t := by
      funext t
      unfold f P
      have z0 : zonal 16 t 1 0 = 1 := rfl
      have z1 : zonal 16 t 1 1 = t := rfl
      have z2 : zonal 16 t 1 2 = ((-1/15) * t^0 + (16/15) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 16 t 1 3 = ((-1/5) * t^1 + (6/5) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 16 t 1 4 = ((1/85) * t^0 + (-36/85) * t^2 + (24/17) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 16 t 1 5 = ((1/17) * t^1 + (-40/51) * t^3 + (88/51) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 16 t 1 6 = ((-1/323) * t^0 + (60/323) * t^2 + (-440/323) * t^4 + (704/323) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 16 t 1 7 = ((-7/323) * t^1 + (154/323) * t^3 + (-3696/1615) * t^5 + (4576/1615) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 16 t 1 8 = ((1/969) * t^0 + (-88/969) * t^2 + (352/323) * t^4 + (-18304/4845) * t^6 + (18304/4845) * t^8) := by
        rw [zonal, z7, z6]
        push_cast
        ring
      have z9 : zonal 16 t 1 9 = ((3/323) * t^1 + (-96/323) * t^3 + (3744/1615) * t^5 + (-9984/1615) * t^7 + (1664/323) * t^9) := by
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
  have hh : (C.card:ℝ) < ((8364+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau21 {C : Finset (E 21)} (h : IsSphericalCode 21 (1/2) C) : C.card ≤ 59693 := by
  let f := fun t : ℝ => (2029566/17) * (t - (1/2)) * (1+t)^0 * ((-17/16808) * t^0 + (-105/4202) * t^1 + (5/8404) * t^2 + (1755/4202) * t^3 + (10215/16808) * t^4)^2
  have hp : PositiveOn 21 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (1915452/94163) * P 21 1 t + (13712140/94163) * P 21 2 t + (19175390500/26271477) * P 21 3 t + (390119730/171709) * P 21 4 t + (3467934526/586179) * P 21 5 t + (614472600/60929) * P 21 6 t + (45671914200/2919053) * P 21 7 t + (424392900750/32109583) * P 21 8 t + (374394255300/32109583) * P 21 9 t := by
      funext t
      unfold f P
      have z0 : zonal 21 t 1 0 = 1 := rfl
      have z1 : zonal 21 t 1 1 = t := rfl
      have z2 : zonal 21 t 1 2 = ((-1/20) * t^0 + (21/20) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 21 t 1 3 = ((-3/20) * t^1 + (23/20) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 21 t 1 4 = ((3/440) * t^0 + (-69/220) * t^2 + (115/88) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 21 t 1 5 = ((3/88) * t^1 + (-25/44) * t^3 + (135/88) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 21 t 1 6 = ((-1/704) * t^0 + (75/704) * t^2 + (-675/704) * t^4 + (1305/704) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 21 t 1 7 = ((-7/704) * t^1 + (189/704) * t^3 + (-5481/3520) * t^5 + (8091/3520) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 21 t 1 8 = ((7/18304) * t^0 + (-189/4576) * t^2 + (5481/9152) * t^4 + (-56637/22880) * t^6 + (24273/8320) * t^8) := by
        rw [zonal, z7, z6]
        push_cast
        ring
      have z9 : zonal 21 t 1 9 = ((63/18304) * t^1 + (-609/4576) * t^3 + (56637/45760) * t^5 + (-8091/2080) * t^7 + (6293/1664) * t^9) := by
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
  have hh : (C.card:ℝ) < ((59693+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem angle7 {C : Finset (E 7)} (h : IsSphericalCode 7 (1/3) C) : C.card ≤ 56 := by
  let f := fun t : ℝ => (84) * (t - (1/3)) * (1+t)^0 * ((1/8) * t^0 + (1/2) * t^1 + (3/8) * t^2)^2
  have hp : PositiveOn 7 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (63/11) * P 7 1 t + (150/11) * P 7 2 t + (238/13) * P 7 3 t + (147/11) * P 7 4 t + (567/143) * P 7 5 t := by
      funext t
      unfold f P
      have z0 : zonal 7 t 1 0 = 1 := rfl
      have z1 : zonal 7 t 1 1 = t := rfl
      have z2 : zonal 7 t 1 2 = ((-1/6) * t^0 + (7/6) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 7 t 1 3 = ((-1/2) * t^1 + (3/2) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 7 t 1 4 = ((1/16) * t^0 + (-9/8) * t^2 + (33/16) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 7 t 1 5 = ((5/16) * t^1 + (-55/24) * t^3 + (143/48) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      rw [z1, z2, z3, z4, z5]
      ring
    rw [eq]
    repeat' first | apply pos_add | (apply pos_term <;> norm_num)
  have hs : ∀ t ∈ Set.Icc (-1 : ℝ) (1/3), f t ≤ 0 := by
    intro t ht
    have hm : 0 ≤ 1+t := by linarith [ht.1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ht.2))
        (pow_nonneg hm _)) (sq_nonneg _)
  have hu := basic_bound h 1 f (by norm_num) (by norm_num [f]) hp hs
  have hh : (C.card:ℝ) < ((56+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

end Spherical
