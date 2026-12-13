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

theorem tau8 {C : Finset (E 8)} (h : IsSphericalCode 8 (1/2) C) : C.card ≤ 240 := by
  let f := fun t : ℝ => (480) * (t - (1/2)) * (1+t)^0 * ((1/6) * t^1 + (1/2) * t^2 + (1/3) * t^3)^2
  have hp : PositiveOn 8 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (7) * P 8 1 t + (45/2) * P 8 2 t + (91/2) * P 8 3 t + (497/8) * P 8 4 t + (175/3) * P 8 5 t + (275/8) * P 8 6 t + (55/6) * P 8 7 t := by
      funext t
      unfold f P
      have z0 : zonal 8 t 1 0 = 1 := rfl
      have z1 : zonal 8 t 1 1 = t := rfl
      have z2 : zonal 8 t 1 2 = ((-1/7) * t^0 + (8/7) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 8 t 1 3 = ((-3/7) * t^1 + (10/7) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 8 t 1 4 = ((1/21) * t^0 + (-20/21) * t^2 + (40/21) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 8 t 1 5 = ((5/21) * t^1 + (-40/21) * t^3 + (8/3) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 8 t 1 6 = ((-5/231) * t^0 + (60/77) * t^2 + (-40/11) * t^4 + (128/33) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 8 t 1 7 = ((-5/33) * t^1 + (70/33) * t^3 + (-224/33) * t^5 + (64/11) * t^7) := by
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
  have hh : (C.card:ℝ) < ((240+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau13 {C : Finset (E 13)} (h : IsSphericalCode 13 (1/2) C) : C.card ≤ 2328 := by
  let f := fun t : ℝ => (25610/11) * (t - (1/2)) * (1+t)^1 * ((-15/1379) * t^0 + (51/2758) * t^1 + (561/1379) * t^2 + (1615/2758) * t^3)^2
  have hp : PositiveOn 13 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (168337/15169) * P 13 1 t + (109073100/2017477) * P 13 2 t + (30666844/183407) * P 13 3 t + (859815346/2442209) * P 13 4 t + (3605894370/6628853) * P 13 5 t + (107954080/183407) * P 13 6 t + (1079010400/2442209) * P 13 7 t + (411166080/2442209) * P 13 8 t := by
      funext t
      unfold f P
      have z0 : zonal 13 t 1 0 = 1 := rfl
      have z1 : zonal 13 t 1 1 = t := rfl
      have z2 : zonal 13 t 1 2 = ((-1/12) * t^0 + (13/12) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 13 t 1 3 = ((-1/4) * t^1 + (5/4) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 13 t 1 4 = ((1/56) * t^0 + (-15/28) * t^2 + (85/56) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 13 t 1 5 = ((5/56) * t^1 + (-85/84) * t^3 + (323/168) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 13 t 1 6 = ((-5/896) * t^0 + (255/896) * t^2 + (-1615/896) * t^4 + (323/128) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 13 t 1 7 = ((-5/128) * t^1 + (95/128) * t^3 + (-399/128) * t^5 + (437/128) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 13 t 1 8 = ((5/2304) * t^0 + (-95/576) * t^2 + (665/384) * t^4 + (-3059/576) * t^6 + (10925/2304) * t^8) := by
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
  have hh : (C.card:ℝ) < ((2328+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau18 {C : Finset (E 18)} (h : IsSphericalCode 18 (1/2) C) : C.card ≤ 18199 := by
  let f := fun t : ℝ => (254790/7) * (t - (1/2)) * (1+t)^0 * ((-7/2831) * t^0 + (-66/2831) * t^1 + (176/2831) * t^2 + (1320/2831) * t^3 + (1408/2831) * t^4)^2
  have hp : PositiveOn 18 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (202446/13559) * P 18 1 t + (1315120/13559) * P 18 2 t + (5421504/13559) * P 18 3 t + (15430356/13559) * P 18 4 t + (2533578/1043) * P 18 5 t + (7406322/1937) * P 18 6 t + (62388810/13559) * P 18 7 t + (49960416/13559) * P 18 8 t + (27251136/13559) * P 18 9 t := by
      funext t
      unfold f P
      have z0 : zonal 18 t 1 0 = 1 := rfl
      have z1 : zonal 18 t 1 1 = t := rfl
      have z2 : zonal 18 t 1 2 = ((-1/17) * t^0 + (18/17) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 18 t 1 3 = ((-3/17) * t^1 + (20/17) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 18 t 1 4 = ((3/323) * t^0 + (-120/323) * t^2 + (440/323) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 18 t 1 5 = ((15/323) * t^1 + (-220/323) * t^3 + (528/323) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 18 t 1 6 = ((-5/2261) * t^0 + (330/2261) * t^2 + (-2640/2261) * t^4 + (4576/2261) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 18 t 1 7 = ((-5/323) * t^1 + (120/323) * t^3 + (-624/323) * t^5 + (832/323) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 18 t 1 8 = ((5/7429) * t^0 + (-480/7429) * t^2 + (6240/7429) * t^4 + (-23296/7429) * t^6 + (24960/7429) * t^8) := by
        rw [zonal, z7, z6]
        push_cast
        ring
      have z9 : zonal 18 t 1 9 = ((45/7429) * t^1 + (-1560/7429) * t^3 + (13104/7429) * t^5 + (-37440/7429) * t^7 + (33280/7429) * t^9) := by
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
  have hh : (C.card:ℝ) < ((18199+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau23 {C : Finset (E 23)} (h : IsSphericalCode 23 (1/2) C) : C.card ≤ 130340 := by
  let f := fun t : ℝ => (104141700/799) * (t - (1/2)) * (1+t)^1 * ((-7/26832) * t^0 + (-1/43) * t^1 + (-145/4472) * t^2 + (145/387) * t^3 + (54839/80496) * t^4)^2
  have hp : PositiveOn 23 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (2154571/103071) * P 23 1 t + (1583462500/9585603) * P 23 2 t + (935725008/1065067) * P 23 3 t + (29324611622/9585603) * P 23 4 t + (874308890/103071) * P 23 5 t + (663730317470/39407479) * P 23 6 t + (1091807689650/39407479) * P 23 7 t + (437533113895/13845871) * P 23 8 t + (35698570365/1271209) * P 23 9 t + (223123439300/16525717) * P 23 10 t := by
      funext t
      unfold f P
      have z0 : zonal 23 t 1 0 = 1 := rfl
      have z1 : zonal 23 t 1 1 = t := rfl
      have z2 : zonal 23 t 1 2 = ((-1/22) * t^0 + (23/22) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 23 t 1 3 = ((-3/22) * t^1 + (25/22) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 23 t 1 4 = ((1/176) * t^0 + (-25/88) * t^2 + (225/176) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 23 t 1 5 = ((5/176) * t^1 + (-45/88) * t^3 + (261/176) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 23 t 1 6 = ((-5/4576) * t^0 + (405/4576) * t^2 + (-3915/4576) * t^4 + (8091/4576) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 23 t 1 7 = ((-35/4576) * t^1 + (1015/4576) * t^3 + (-6293/4576) * t^5 + (899/416) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 23 t 1 8 = ((5/18304) * t^0 + (-145/4576) * t^2 + (4495/9152) * t^4 + (-899/416) * t^6 + (4495/1664) * t^8) := by
        rw [zonal, z7, z6]
        push_cast
        ring
      have z9 : zonal 23 t 1 9 = ((45/18304) * t^1 + (-465/4576) * t^3 + (837/832) * t^5 + (-1395/416) * t^7 + (5735/1664) * t^9) := by
        rw [zonal, z8, z7]
        push_cast
        ring
      have z10 : zonal 23 t 1 10 = ((-3/36608) * t^0 + (465/36608) * t^2 + (-465/1664) * t^4 + (3255/1664) * t^6 + (-17205/3328) * t^8 + (1147/256) * t^10) := by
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
  have hh : (C.card:ℝ) < ((130340+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem angle23 {C : Finset (E 23)} (h : IsSphericalCode 23 (1/3) C) : C.card ≤ 4600 := by
  let f := fun t : ℝ => (6900) * (t - (1/3)) * (1+t)^0 * ((1/8) * t^1 + (1/2) * t^2 + (3/8) * t^3)^2
  have hp : PositiveOn 23 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (1495/87) * P 23 1 t + (27500/261) * P 23 2 t + (359260/899) * P 23 3 t + (254771/279) * P 23 4 t + (124775/87) * P 23 5 t + (1151150/899) * P 23 6 t + (403650/899) * P 23 7 t := by
      funext t
      unfold f P
      have z0 : zonal 23 t 1 0 = 1 := rfl
      have z1 : zonal 23 t 1 1 = t := rfl
      have z2 : zonal 23 t 1 2 = ((-1/22) * t^0 + (23/22) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 23 t 1 3 = ((-3/22) * t^1 + (25/22) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 23 t 1 4 = ((1/176) * t^0 + (-25/88) * t^2 + (225/176) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 23 t 1 5 = ((5/176) * t^1 + (-45/88) * t^3 + (261/176) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 23 t 1 6 = ((-5/4576) * t^0 + (405/4576) * t^2 + (-3915/4576) * t^4 + (8091/4576) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 23 t 1 7 = ((-35/4576) * t^1 + (1015/4576) * t^3 + (-6293/4576) * t^5 + (899/416) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      rw [z1, z2, z3, z4, z5, z6, z7]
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
  have hh : (C.card:ℝ) < ((4600+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

end Spherical
