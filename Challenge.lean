module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib

@[expose] public section
noncomputable section
open Finset
open scoped RealInnerProductSpace Classical
namespace Spherical

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsSphericalCode (d : ℕ) (c : ℝ) (C : Finset (E d)) : Prop :=
  (∀ x ∈ C, ‖x‖ = 1) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ⟪x, y⟫ ≤ c)

def zonal (d : ℕ) (t s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n+2 => ((d : ℝ) + n - 1)⁻¹ *
      (((d : ℝ) + 2*n) * t * zonal d t s (n+1) - (n+1 : ℝ) * s * zonal d t s n)

def P (d k : ℕ) (t : ℝ) : ℝ := zonal d t 1 k

def block (d k : ℕ) (w : ℝ → ℝ) (u v t : ℝ) : ℝ :=
  w u * w v * zonal d (t-u*v) ((1-u^2)*(1-v^2)) k
theorem normalized (d k : ℕ) (hd : 2 ≤ d) : P d k 1 = 1 := by sorry

theorem gegenbauer_psd {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (C : Finset (E d))
    (h : ∀ x ∈ C, ‖x‖ = 1) (w : E d → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, w x * w y * P d k ⟪x, y⟫ := by sorry

theorem delsarte {d : ℕ} {c : ℝ} {C : Finset (E d)} (hd : 2 ≤ d)
    (h : IsSphericalCode d c C) (a : ℝ) (s : Finset ℕ) (b : ℕ → ℝ)
    (f : ℝ → ℝ) (ha : 0 < a) (hb : ∀ k ∈ s, 0 ≤ b k)
    (hf : ∀ t, f t = a + ∑ k ∈ s, b k * P d k t)
    (hs : ∀ t ∈ Set.Icc (-1 : ℝ) c, f t ≤ 0) :
    (C.card : ℝ) ≤ f 1 / a := by sorry

theorem bv_positive {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (C : Finset (E (d+1)))
    (h : ∀ x ∈ C, ‖x‖ = 1) (w : ℝ → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, block d k w ⟪x,y⟫ ⟪x,z⟫ ⟪y,z⟫ := by sorry

theorem bv_bound {d : ℕ} (hd : 2 ≤ d) (C : Finset (E (d+1))) (h : ∀ x ∈ C, ‖x‖ = 1)
    (s : Finset ℕ) (k : ℕ → ℕ) (w : ℕ → ℝ → ℝ) (A B : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ u v t, F u v t = 1 + ∑ j ∈ s, block d (k j) (w j) u v t)
    (hub : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
      F ⟪x,y⟫ ⟪x,z⟫ ⟪y,z⟫ + F ⟪y,z⟫ ⟪y,x⟫ ⟪z,x⟫ +
        F ⟪z,x⟫ ⟪z,y⟫ ⟪x,y⟫ ≤
        (if x = y then B else 0) + (if y = z then B else 0) +
        (if z = x then B else 0) + (if x = y ∧ y = z then 3*(A-B) else 0)) :
    (C.card : ℝ)^3 ≤ C.card*A + (C.card : ℝ)*(C.card-1:ℝ)*B := by sorry

theorem tau4 {C : Finset (E 4)} (h : IsSphericalCode 4 (1/2) C) : C.card ≤ 26 := by sorry

theorem tau5 {C : Finset (E 5)} (h : IsSphericalCode 5 (1/2) C) : C.card ≤ 48 := by sorry

theorem tau6 {C : Finset (E 6)} (h : IsSphericalCode 6 (1/2) C) : C.card ≤ 84 := by sorry

theorem tau7 {C : Finset (E 7)} (h : IsSphericalCode 7 (1/2) C) : C.card ≤ 142 := by sorry

theorem tau8 {C : Finset (E 8)} (h : IsSphericalCode 8 (1/2) C) : C.card ≤ 240 := by sorry

theorem tau9 {C : Finset (E 9)} (h : IsSphericalCode 9 (1/2) C) : C.card ≤ 384 := by sorry

theorem tau10 {C : Finset (E 10)} (h : IsSphericalCode 10 (1/2) C) : C.card ≤ 605 := by sorry

theorem tau11 {C : Finset (E 11)} (h : IsSphericalCode 11 (1/2) C) : C.card ≤ 945 := by sorry

theorem tau12 {C : Finset (E 12)} (h : IsSphericalCode 12 (1/2) C) : C.card ≤ 1478 := by sorry

theorem tau13 {C : Finset (E 13)} (h : IsSphericalCode 13 (1/2) C) : C.card ≤ 2328 := by sorry

theorem tau14 {C : Finset (E 14)} (h : IsSphericalCode 14 (1/2) C) : C.card ≤ 3546 := by sorry

theorem tau15 {C : Finset (E 15)} (h : IsSphericalCode 15 (1/2) C) : C.card ≤ 5460 := by sorry

theorem tau16 {C : Finset (E 16)} (h : IsSphericalCode 16 (1/2) C) : C.card ≤ 8364 := by sorry

theorem tau17 {C : Finset (E 17)} (h : IsSphericalCode 17 (1/2) C) : C.card ≤ 12373 := by sorry

theorem tau18 {C : Finset (E 18)} (h : IsSphericalCode 18 (1/2) C) : C.card ≤ 18199 := by sorry

theorem tau19 {C : Finset (E 19)} (h : IsSphericalCode 19 (1/2) C) : C.card ≤ 26771 := by sorry

theorem tau20 {C : Finset (E 20)} (h : IsSphericalCode 20 (1/2) C) : C.card ≤ 39655 := by sorry

theorem tau21 {C : Finset (E 21)} (h : IsSphericalCode 21 (1/2) C) : C.card ≤ 59693 := by sorry

theorem tau22 {C : Finset (E 22)} (h : IsSphericalCode 22 (1/2) C) : C.card ≤ 88391 := by sorry

theorem tau23 {C : Finset (E 23)} (h : IsSphericalCode 23 (1/2) C) : C.card ≤ 130340 := by sorry

theorem tau24 {C : Finset (E 24)} (h : IsSphericalCode 24 (1/2) C) : C.card ≤ 196560 := by sorry

theorem angle6 {C : Finset (E 6)} (h : IsSphericalCode 6 (1/4) C) : C.card ≤ 27 := by sorry

theorem angle7 {C : Finset (E 7)} (h : IsSphericalCode 7 (1/3) C) : C.card ≤ 56 := by sorry

theorem angle22 {C : Finset (E 22)} (h : IsSphericalCode 22 (1/6) C) : C.card ≤ 275 := by sorry

theorem angle23 {C : Finset (E 23)} (h : IsSphericalCode 23 (1/3) C) : C.card ≤ 4600 := by sorry
end Spherical
