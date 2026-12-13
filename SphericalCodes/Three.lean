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

open scoped Classical InnerProductSpace

theorem projection (x : E (d+1)) (h : ‖x‖ = 1) :
    ∃ g : E (d+1) → E d, ∀ y z, ⟪g y,g z⟫ = ⟪y,z⟫ - ⟪x,y⟫*⟪x,z⟫ := by
  have hn : x ≠ 0 := by intro e; simp [e] at h
  let : Fact (Module.finrank ℝ (E (d+1)) = d+1) := ⟨by simp [E]⟩
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d hn
  let g : E (d+1) → ↥(ℝ ∙ x)ᗮ := fun y => ⟨y - ⟪x,y⟫ • x, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [inner_sub_right,real_inner_smul_right,h]⟩
  refine ⟨fun y => B.repr (g y), fun y z => ?_⟩
  rw [LinearIsometryEquiv.inner_map_map]
  change ⟪y - ⟪x,y⟫ • x,z - ⟪x,z⟫ • x⟫ = _
  rw [inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
    inner_sub_right,real_inner_smul_right,self_one h,real_inner_comm x y]
  ring

theorem bv_positive {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (C : Finset (E (d+1)))
    (h : ∀ x ∈ C, ‖x‖ = 1) (w : ℝ → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, block d k w ⟪x,y⟫ ⟪x,z⟫ ⟪y,z⟫ := by
  refine sum_nonneg fun x hx => ?_
  obtain ⟨g,hg⟩ := projection x (h x hx)
  convert (gramK hd k).nonneg C (fun y => vec (g y)) (fun y => w ⟪x,y⟫) using 1
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  simp only [block,K,ip_vec,hg,self_one (h y hy), self_one (h z hz),sq]

theorem rotate_sum {β : Type} (C : Finset β) (F : β → β → β → ℝ) :
    (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, F y z x) = ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, F x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem bv_bound {d : ℕ} (hd : 2 ≤ d) (C : Finset (E (d+1))) (h : ∀ x ∈ C, ‖x‖ = 1)
    (s : Finset ℕ) (k : ℕ → ℕ) (w : ℕ → ℝ → ℝ) (A B : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ u v t, F u v t = 1 + ∑ j ∈ s, block d (k j) (w j) u v t)
    (hub : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
      F ⟪x,y⟫ ⟪x,z⟫ ⟪y,z⟫ + F ⟪y,z⟫ ⟪y,x⟫ ⟪z,x⟫ +
        F ⟪z,x⟫ ⟪z,y⟫ ⟪x,y⟫ ≤
        (if x = y then B else 0) + (if y = z then B else 0) +
        (if z = x then B else 0) + (if x = y ∧ y = z then 3*(A-B) else 0)) :
    (C.card : ℝ)^3 ≤ C.card*A + (C.card : ℝ)*(C.card-1:ℝ)*B := by
  let G := fun x y z : E (d+1) => F ⟪x,y⟫ ⟪x,z⟫ ⟪y,z⟫
  have low : (C.card:ℝ)^3 ≤ ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, G x y z := by
    simp only [G,hf,sum_add_distrib,sum_const,nsmul_eq_mul]
    have hpos := sum_nonneg (s := s) (fun j _ => bv_positive hd (k j) C h (w j))
    have perm (H : ℕ → E (d+1) → E (d+1) → E (d+1) → ℝ) :
        (∑ j ∈ s, ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, H j x y z) =
          ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ j ∈ s, H j x y z := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_comm
    rw [perm] at hpos
    linarith
  have high := sum_le_sum (s := C) fun x hx => sum_le_sum (s := C) fun y hy =>
    sum_le_sum (s := C) fun z hz => hub x hx y hy z hz
  have diag : (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, if x = y ∧ y = z then 3*(A-B) else 0) =
      C.card * (3*(A-B)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    trans ∑ y ∈ C, if x = y then 3*(A-B) else 0
    · refine sum_congr rfl fun y hy => ?_
      by_cases e : x = y <;> simp [e,hy]
    · simp [hx]
  have pair : (∑ x ∈ C, ∑ y ∈ C, ∑ _z ∈ C, if x = y then B else 0) =
      (C.card:ℝ)*(C.card*B) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    simp [hx]
  have p2 := rotate_sum C (fun x y _ => if x = y then B else 0)
  have p3 := rotate_sum C (fun _ y z => if y = z then B else 0)
  have g2 := rotate_sum C G
  have g3 := rotate_sum C (fun x y z => G y z x)
  simp only [sum_add_distrib] at high
  simp only [G] at g2 g3 low
  linarith
end Spherical
