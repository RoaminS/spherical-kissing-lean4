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

theorem tau7 {C : Finset (E 7)} (h : IsSphericalCode 7 (1/2) C) : C.card ≤ 142 := by
  let f := fun t : ℝ => (1848/13) * (t - (1/2)) * (1+t)^1 * ((1/88) * t^0 + (4/11) * t^1 + (5/8) * t^2)^2
  have hp : PositiveOn 7 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (931/143) * P 7 1 t + (376920/20449) * P 7 2 t + (62384/1859) * P 7 3 t + (61691/1573) * P 7 4 t + (57645/1859) * P 7 5 t + (2100/169) * P 7 6 t := by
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
      have z6 : zonal 7 t 1 6 = ((-1/32) * t^0 + (33/32) * t^2 + (-143/32) * t^4 + (143/32) * t^6) := by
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
  have hh : (C.card:ℝ) < ((142+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau12 {C : Finset (E 12)} (h : IsSphericalCode 12 (1/2) C) : C.card ≤ 1478 := by
  let f := fun t : ℝ => (5915/2) * (t - (1/2)) * (1+t)^0 * ((-9/845) * t^0 + (6/169) * t^1 + (72/169) * t^2 + (464/845) * t^3)^2
  have hp : PositiveOn 12 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (4361/390) * P 12 1 t + (38731/780) * P 12 2 t + (28721/195) * P 12 3 t + (35871/130) * P 12 4 t + (78568/195) * P 12 5 t + (136213/390) * P 12 6 t + (47096/195) * P 12 7 t := by
      funext t
      unfold f P
      have z0 : zonal 12 t 1 0 = 1 := rfl
      have z1 : zonal 12 t 1 1 = t := rfl
      have z2 : zonal 12 t 1 2 = ((-1/11) * t^0 + (12/11) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 12 t 1 3 = ((-3/11) * t^1 + (14/11) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 12 t 1 4 = ((3/143) * t^0 + (-84/143) * t^2 + (224/143) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 12 t 1 5 = ((15/143) * t^1 + (-160/143) * t^3 + (288/143) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 12 t 1 6 = ((-1/143) * t^0 + (48/143) * t^2 + (-288/143) * t^4 + (384/143) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 12 t 1 7 = ((-7/143) * t^1 + (126/143) * t^3 + (-504/143) * t^5 + (48/13) * t^7) := by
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
  have hh : (C.card:ℝ) < ((1478+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau17 {C : Finset (E 17)} (h : IsSphericalCode 17 (1/2) C) : C.card ≤ 12373 := by
  let f := fun t : ℝ => (321708/13) * (t - (1/2)) * (1+t)^0 * ((-13/3984) * t^0 + (-7/332) * t^1 + (63/664) * t^2 + (161/332) * t^3 + (1771/3984) * t^4)^2
  have hp : PositiveOn 17 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (75633/5395) * P 17 1 t + (468616/5395) * P 17 2 t + (378413336/1116765) * P 17 3 t + (3436652/3735) * P 17 4 t + (306972740/166083) * P 17 5 t + (33300008/12035) * P 17 6 t + (1535978696/501735) * P 17 7 t + (3259444034/1408095) * P 17 8 t + (44575099492/43650945) * P 17 9 t := by
      funext t
      unfold f P
      have z0 : zonal 17 t 1 0 = 1 := rfl
      have z1 : zonal 17 t 1 1 = t := rfl
      have z2 : zonal 17 t 1 2 = ((-1/16) * t^0 + (17/16) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 17 t 1 3 = ((-3/16) * t^1 + (19/16) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 17 t 1 4 = ((1/96) * t^0 + (-19/48) * t^2 + (133/96) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 17 t 1 5 = ((5/96) * t^1 + (-35/48) * t^3 + (161/96) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 17 t 1 6 = ((-1/384) * t^0 + (21/128) * t^2 + (-161/128) * t^4 + (805/384) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 17 t 1 7 = ((-7/384) * t^1 + (161/384) * t^3 + (-805/384) * t^5 + (345/128) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 17 t 1 8 = ((7/8448) * t^0 + (-161/2112) * t^2 + (4025/4224) * t^4 + (-2415/704) * t^6 + (10005/2816) * t^8) := by
        rw [zonal, z7, z6]
        push_cast
        ring
      have z9 : zonal 17 t 1 9 = ((21/2816) * t^1 + (-175/704) * t^3 + (2835/1408) * t^5 + (-3915/704) * t^7 + (13485/2816) * t^9) := by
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
  have hh : (C.card:ℝ) < ((12373+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau22 {C : Finset (E 22)} (h : IsSphericalCode 22 (1/2) C) : C.card ≤ 88391 := by
  let f := fun t : ℝ => (707135/8) * (t - (1/2)) * (1+t)^1 * ((-3/4945) * t^0 + (-24/989) * t^1 + (-84/4945) * t^2 + (392/989) * t^3 + (3192/4945) * t^4)^2
  have hp : PositiveOn 22 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (25883/1376) * P 22 1 t + (796803/5504) * P 22 2 t + (3992989/5504) * P 22 3 t + (1798720/731) * P 22 4 t + (302044743/46784) * P 22 5 t + (72933707/5848) * P 22 6 t + (53214161/2752) * P 22 7 t + (124675551/5848) * P 22 8 t + (1652313663/93568) * P 22 9 t + (729701973/93568) * P 22 10 t := by
      funext t
      unfold f P
      have z0 : zonal 22 t 1 0 = 1 := rfl
      have z1 : zonal 22 t 1 1 = t := rfl
      have z2 : zonal 22 t 1 2 = ((-1/21) * t^0 + (22/21) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 22 t 1 3 = ((-1/7) * t^1 + (8/7) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 22 t 1 4 = ((1/161) * t^0 + (-48/161) * t^2 + (208/161) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 22 t 1 5 = ((5/161) * t^1 + (-260/483) * t^3 + (104/69) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 22 t 1 6 = ((-1/805) * t^0 + (78/805) * t^2 + (-104/115) * t^4 + (208/115) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 22 t 1 7 = ((-1/115) * t^1 + (28/115) * t^3 + (-168/115) * t^5 + (256/115) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 22 t 1 8 = ((1/3105) * t^0 + (-112/3105) * t^2 + (112/207) * t^4 + (-7168/3105) * t^6 + (8704/3105) * t^8) := by
        rw [zonal, z7, z6]
        push_cast
        ring
      have z9 : zonal 22 t 1 9 = ((1/345) * t^1 + (-8/69) * t^3 + (128/115) * t^5 + (-8704/2415) * t^7 + (8704/2415) * t^9) := by
        rw [zonal, z8, z7]
        push_cast
        ring
      have z10 : zonal 22 t 1 10 = ((-1/10005) * t^0 + (10/667) * t^2 + (-640/2001) * t^4 + (4352/2001) * t^6 + (-26112/4669) * t^8 + (330752/70035) * t^10) := by
        rw [zonal, z9, z8]
        push_cast
        ring
      rw [z1, z2, z3, z4, z5, z6, z7, z8, z9, z10]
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
  have hh : (C.card:ℝ) < ((88391+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem angle22 {C : Finset (E 22)} (h : IsSphericalCode 22 (1/6) C) : C.card ≤ 275 := by
  let f := fun t : ℝ => (330) * (t - (1/6)) * (1+t)^0 * ((1/5) * t^0 + (4/5) * t^1)^2
  have hp : PositiveOn 22 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (22) * P 22 1 t + (336/5) * P 22 2 t + (924/5) * P 22 3 t := by
      funext t
      unfold f P
      have z0 : zonal 22 t 1 0 = 1 := rfl
      have z1 : zonal 22 t 1 1 = t := rfl
      have z2 : zonal 22 t 1 2 = ((-1/21) * t^0 + (22/21) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 22 t 1 3 = ((-1/7) * t^1 + (8/7) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      rw [z1, z2, z3]
      ring
    rw [eq]
    repeat' first | apply pos_add | (apply pos_term <;> norm_num)
  have hs : ∀ t ∈ Set.Icc (-1 : ℝ) (1/6), f t ≤ 0 := by
    intro t ht
    have hm : 0 ≤ 1+t := by linarith [ht.1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ht.2))
        (pow_nonneg hm _)) (sq_nonneg _)
  have hu := basic_bound h 1 f (by norm_num) (by norm_num [f]) hp hs
  have hh : (C.card:ℝ) < ((275+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

end Spherical
