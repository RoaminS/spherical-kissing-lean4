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

theorem tau4 {C : Finset (E 4)} (h : IsSphericalCode 4 (1/2) C) : C.card ≤ 26 := by
  let f := fun t : ℝ => (52) * (t - (1/2)) * (1+t)^0 * ((1/13) * t^0 + (6/13) * t^1 + (6/13) * t^2)^2
  have hp : PositiveOn 4 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (49/13) * P 4 1 t + (171/26) * P 4 2 t + (96/13) * P 4 3 t + (135/26) * P 4 4 t + (27/13) * P 4 5 t := by
      funext t
      unfold f P
      have z0 : zonal 4 t 1 0 = 1 := rfl
      have z1 : zonal 4 t 1 1 = t := rfl
      have z2 : zonal 4 t 1 2 = ((-1/3) * t^0 + (4/3) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 4 t 1 3 = ((-1) * t^1 + (2) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 4 t 1 4 = ((1/5) * t^0 + (-12/5) * t^2 + (16/5) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 4 t 1 5 = ((1) * t^1 + (-16/3) * t^3 + (16/3) * t^5) := by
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
  have hh : (C.card:ℝ) < ((26+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau9 {C : Finset (E 9)} (h : IsSphericalCode 9 (1/2) C) : C.card ≤ 384 := by
  let f := fun t : ℝ => (56100/73) * (t - (1/2)) * (1+t)^0 * ((-9/1700) * t^0 + (201/1700) * t^1 + (819/1700) * t^2 + (689/1700) * t^3)^2
  have hp : PositiveOn 9 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (240429/31025) * P 9 1 t + (856108/31025) * P 9 2 t + (32471328/527425) * P 9 3 t + (9875772/105485) * P 9 4 t + (58400364/589475) * P 9 5 t + (36197304/527425) * P 9 6 t + (250652688/10021075) * P 9 7 t := by
      funext t
      unfold f P
      have z0 : zonal 9 t 1 0 = 1 := rfl
      have z1 : zonal 9 t 1 1 = t := rfl
      have z2 : zonal 9 t 1 2 = ((-1/8) * t^0 + (9/8) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 9 t 1 3 = ((-3/8) * t^1 + (11/8) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 9 t 1 4 = ((3/80) * t^0 + (-33/40) * t^2 + (143/80) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 9 t 1 5 = ((3/16) * t^1 + (-13/8) * t^3 + (39/16) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 9 t 1 6 = ((-1/64) * t^0 + (39/64) * t^2 + (-195/64) * t^4 + (221/64) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 9 t 1 7 = ((-7/64) * t^1 + (105/64) * t^3 + (-357/64) * t^5 + (323/64) * t^7) := by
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
  have hh : (C.card:ℝ) < ((384+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau14 {C : Finset (E 14)} (h : IsSphericalCode 14 (1/2) C) : C.card ≤ 3546 := by
  let f := fun t : ℝ => (10640/3) * (t - (1/2)) * (1+t)^1 * ((-1/95) * t^0 + (36/95) * t^2 + (12/19) * t^3)^2
  have hp : PositiveOn 14 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (707/57) * P 14 1 t + (200096/3135) * P 14 2 t + (11739/55) * P 14 3 t + (297115/627) * P 14 4 t + (225862/285) * P 14 5 t + (951048/1045) * P 14 6 t + (157794/209) * P 14 7 t + (3570/11) * P 14 8 t := by
      funext t
      unfold f P
      have z0 : zonal 14 t 1 0 = 1 := rfl
      have z1 : zonal 14 t 1 1 = t := rfl
      have z2 : zonal 14 t 1 2 = ((-1/13) * t^0 + (14/13) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 14 t 1 3 = ((-3/13) * t^1 + (16/13) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 14 t 1 4 = ((1/65) * t^0 + (-32/65) * t^2 + (96/65) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 14 t 1 5 = ((1/13) * t^1 + (-12/13) * t^3 + (24/13) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 14 t 1 6 = ((-1/221) * t^0 + (54/221) * t^2 + (-360/221) * t^4 + (528/221) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 14 t 1 7 = ((-7/221) * t^1 + (140/221) * t^3 + (-616/221) * t^5 + (704/221) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 14 t 1 8 = ((7/4199) * t^0 + (-560/4199) * t^2 + (6160/4199) * t^4 + (-19712/4199) * t^6 + (1408/323) * t^8) := by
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
  have hh : (C.card:ℝ) < ((3546+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau19 {C : Finset (E 19)} (h : IsSphericalCode 19 (1/2) C) : C.card ≤ 26771 := by
  let f := fun t : ℝ => (53542) * (t - (1/2)) * (1+t)^0 * ((-21/11272) * t^0 + (-69/2818) * t^1 + (207/5636) * t^2 + (1265/2818) * t^3 + (6095/11272) * t^4)^2
  have hp : PositiveOn 19 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (478610/29589) * P 19 1 t + (154068/1409) * P 19 2 t + (684319276/1430135) * P 19 3 t + (173393620/122583) * P 19 4 t + (20371945122/6333455) * P 19 5 t + (688333558/131037) * P 19 6 t + (281005858/40861) * P 19 7 t + (7207471590/1266691) * P 19 8 t + (14116629500/3800073) * P 19 9 t := by
      funext t
      unfold f P
      have z0 : zonal 19 t 1 0 = 1 := rfl
      have z1 : zonal 19 t 1 1 = t := rfl
      have z2 : zonal 19 t 1 2 = ((-1/18) * t^0 + (19/18) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 19 t 1 3 = ((-1/6) * t^1 + (7/6) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 19 t 1 4 = ((1/120) * t^0 + (-7/20) * t^2 + (161/120) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 19 t 1 5 = ((1/24) * t^1 + (-23/36) * t^3 + (115/72) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 19 t 1 6 = ((-1/528) * t^0 + (23/176) * t^2 + (-575/528) * t^4 + (345/176) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 19 t 1 7 = ((-7/528) * t^1 + (175/528) * t^3 + (-315/176) * t^5 + (435/176) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 19 t 1 8 = ((7/12672) * t^0 + (-175/3168) * t^2 + (525/704) * t^4 + (-1015/352) * t^6 + (4495/1408) * t^8) := by
        rw [zonal, z7, z6]
        push_cast
        ring
      have z9 : zonal 19 t 1 9 = ((7/1408) * t^1 + (-63/352) * t^3 + (5481/3520) * t^5 + (-8091/1760) * t^7 + (2697/640) * t^9) := by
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
  have hh : (C.card:ℝ) < ((26771+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem tau24 {C : Finset (E 24)} (h : IsSphericalCode 24 (1/2) C) : C.card ≤ 196560 := by
  let f := fun t : ℝ => (393120) * (t - (1/2)) * (1+t)^0 * ((-1/90) * t^1 + (-1/30) * t^2 + (7/45) * t^3 + (8/15) * t^4 + (16/45) * t^5)^2
  have hp : PositiveOn 24 (fun t => f t - 1) := by
    have eq : (fun t => f t - 1) = fun t => (339/17) * P 24 1 t + (5681/34) * P 24 2 t + (10787/12) * P 24 3 t + (908155/272) * P 24 4 t + (9185579/969) * P 24 5 t + (18623813/912) * P 24 6 t + (45076941/1292) * P 24 7 t + (2306486/51) * P 24 8 t + (2514590/57) * P 24 9 t + (9408035/323) * P 24 10 t + (8601632/969) * P 24 11 t := by
      funext t
      unfold f P
      have z0 : zonal 24 t 1 0 = 1 := rfl
      have z1 : zonal 24 t 1 1 = t := rfl
      have z2 : zonal 24 t 1 2 = ((-1/23) * t^0 + (24/23) * t^2) := by
        rw [zonal, z1, z0]
        push_cast
        ring
      have z3 : zonal 24 t 1 3 = ((-3/23) * t^1 + (26/23) * t^3) := by
        rw [zonal, z2, z1]
        push_cast
        ring
      have z4 : zonal 24 t 1 4 = ((3/575) * t^0 + (-156/575) * t^2 + (728/575) * t^4) := by
        rw [zonal, z3, z2]
        push_cast
        ring
      have z5 : zonal 24 t 1 5 = ((3/115) * t^1 + (-56/115) * t^3 + (168/115) * t^5) := by
        rw [zonal, z4, z3]
        push_cast
        ring
      have z6 : zonal 24 t 1 6 = ((-1/1035) * t^0 + (28/345) * t^2 + (-56/69) * t^4 + (1792/1035) * t^6) := by
        rw [zonal, z5, z4]
        push_cast
        ring
      have z7 : zonal 24 t 1 7 = ((-7/1035) * t^1 + (14/69) * t^3 + (-448/345) * t^5 + (2176/1035) * t^7) := by
        rw [zonal, z6, z5]
        push_cast
        ring
      have z8 : zonal 24 t 1 8 = ((7/30015) * t^0 + (-56/2001) * t^2 + (896/2001) * t^4 + (-60928/30015) * t^6 + (8704/3335) * t^8) := by
        rw [zonal, z7, z6]
        push_cast
        ring
      have z9 : zonal 24 t 1 9 = ((7/3335) * t^1 + (-896/10005) * t^3 + (15232/16675) * t^5 + (-52224/16675) * t^7 + (165376/50025) * t^9) := by
        rw [zonal, z8, z7]
        push_cast
        ring
      have z10 : zonal 24 t 1 10 = ((-7/103385) * t^0 + (224/20677) * t^2 + (-15232/62031) * t^4 + (182784/103385) * t^6 + (-496128/103385) * t^8 + (1323008/310155) * t^10) := by
        rw [zonal, z9, z8]
        push_cast
        ring
      have z11 : zonal 24 t 1 11 = ((-77/103385) * t^1 + (2618/62031) * t^3 + (-62832/103385) * t^5 + (341088/103385) * t^7 + (-454784/62031) * t^9 + (578816/103385) * t^11) := by
        rw [zonal, z10, z9]
        push_cast
        ring
      rw [z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11]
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
  have hh : (C.card:ℝ) < ((196560+1 : ℕ):ℝ) :=
    lt_of_le_of_lt hu (by norm_num [f])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

end Spherical
