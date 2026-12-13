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

set_option maxHeartbeats 1600000

/-- Two first derivatives and one mixed derivative at the origin. -/
def Jet (F : ℝ → ℝ → ℝ) (a b c m : ℝ) : Prop :=
  F 0 0 = a ∧ HasDerivAt (fun u => F u 0) b 0 ∧
  ∃ g : ℝ → ℝ, (∀ u, HasDerivAt (F u) (g u) 0) ∧ g 0 = c ∧ HasDerivAt g m 0

variable {F G : ℝ → ℝ → ℝ} {a b c m A B C M : ℝ}

theorem Jet.const (a : ℝ) : Jet (fun _ _ => a) a 0 0 0 :=
  ⟨rfl, hasDerivAt_const _ _, fun _ => 0, fun _ => hasDerivAt_const _ _, rfl,
    hasDerivAt_const _ _⟩

theorem Jet.sub (h : Jet F a b c m) (k : Jet G A B C M) :
    Jet (fun u v => F u v - G u v) (a-A) (b-B) (c-C) (m-M) := by
  obtain ⟨e,f,g,h,i,j⟩ := h
  obtain ⟨E',p,q,r,s,t⟩ := k
  exact ⟨by simp [e,E'], f.sub p, fun u => g u - q u, fun u => (h u).sub (r u),
    by simp [i,s], j.sub t⟩

theorem Jet.mul (h : Jet F a b c m) (k : Jet G A B C M) :
    Jet (fun u v => F u v * G u v) (a*A) (b*A+a*B) (c*A+a*C)
      (m*A+c*B+(b*C+a*M)) := by
  obtain ⟨e,f,g,h,i,j⟩ := h
  obtain ⟨E',p,q,r,s,t⟩ := k
  refine ⟨by simp [e,E'], ?_, fun u => g u * G u 0 + F u 0 * q u,
    fun u => (h u).mul (r u), by simp [i,s,e,E'], ?_⟩
  · simpa only [e,E'] using! f.mul p
  · simpa only [e,E',i,s] using! (j.mul p).add (f.mul t)

theorem Jet.scale (r : ℝ) (h : Jet F a b c m) :
    Jet (fun u v => r * F u v) (r*a) (r*b) (r*c) (r*m) := by
  simpa only [zero_mul,zero_add] using (Jet.const r).mul h

variable {d : ℕ}
abbrev V (d : ℕ) := Fin d → ℝ
def ip (x y : V d) := ∑ i, x i * y i
def sh (x : V d) (i : Fin d) (u : ℝ) : V d := fun j => x j + if j = i then u else 0

theorem shift_ip (x y : V d) (i : Fin d) (u v : ℝ) :
    ip (sh x i u) (sh y i v) = ip x y + y i * u + (x i + u) * v := by
  simp only [ip,sh,add_mul,mul_add,ite_mul,mul_ite,mul_zero,zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  ring

theorem jetT (x y : V d) (i : Fin d) :
    Jet (fun u v => ip (sh x i u) (sh y i v)) (ip x y) (y i) (x i) 1 := by
  simp only [shift_ip]
  refine ⟨by ring, ?_, fun u => x i + u, ?_, by ring, ?_⟩
  · simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (y i)).const_add (ip x y))
  · intro u
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (x i + u)).const_add (ip x y + y i*u))
  · simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x i))

theorem jetS (x y : V d) (i : Fin d) :
    Jet (fun u v => ip (sh x i u) (sh x i u) * ip (sh y i v) (sh y i v))
      (ip x x * ip y y) (2 * ip y y * x i) (2 * ip x x * y i) (4 * (x i*y i)) := by
  have H (z : V d) : HasDerivAt (fun u => ip (sh z i u) (sh z i u)) (2*z i) 0 := by
    simp only [shift_ip]
    convert (((hasDerivAt_id' (0 : ℝ)).const_mul (z i)).const_add (ip z z)).add
      (((hasDerivAt_id' (0 : ℝ)).const_add (z i)).mul (hasDerivAt_id' (0 : ℝ))) using 1
    ring
  have Z (z : V d) : ip (sh z i 0) (sh z i 0) = ip z z := by simp [shift_ip]
  refine ⟨by simp only [Z], ?_, fun u => ip (sh x i u) (sh x i u) * (2*y i),
    fun u => (H y).const_mul _, by simp only [Z]; ring, ?_⟩
  · simp only [Z y]
    convert (H x).mul_const (ip y y) using 1
    ring
  · convert (H x).mul_const (2*y i) using 1
    ring

def K (n : ℕ) (x y : V d) := zonal d (ip x y) (ip x x * ip y y) n

def DataAt (n : ℕ) (x y : V d) : Prop :=
  ∃ X Y Z : V d,
    (∀ i, Jet (fun u v => K n (sh x i u) (sh y i v)) (K n x y) (X i) (Y i) (Z i)) ∧
    ip x X = n * K n x y ∧ ip y Y = n * K n x y ∧
    ip y X = ip y y * (n * K (n-1) x y) ∧
    ip x Y = ip x x * (n * K (n-1) x y) ∧
    (∑ i, Z i) = ((d : ℝ) + 2*n - 2) * (n * K (n-1) x y)

theorem ip_swap (x y : V d) : ip y x = ip x y := by
  unfold ip
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem prev (hd : 2 ≤ d) (x y : V d) (n : ℕ) :
    ((d : ℝ) + n - 2) * K (n+1) x y =
      ((d : ℝ) + 2*n - 2) * ip x y * K n x y - n * (ip x x * ip y y) * K (n-1) x y := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  cases n with
  | zero => simp [K,zonal]
  | succ k =>
    have h : (d : ℝ) + k - 1 ≠ 0 := by linarith [(Nat.cast_nonneg (α := ℝ) k)]
    simp only [Nat.succ_sub_one,Nat.cast_succ,K]
    rw [zonal]
    field_simp
    ring

theorem Krec (n : ℕ) (x y : V d) :
    K (n+2) x y = ((d : ℝ)+n-1)⁻¹ *
      (((d : ℝ)+2*n) * (ip x y * K (n+1) x y) -
        (n+1 : ℝ) * ((ip x x * ip y y) * K n x y)) := by
  unfold K
  rw [zonal]
  ring

theorem ip_step (w u v X U : V d) (D r l p q t s b : ℝ) :
    ip w (fun i => D * (r * (u i * p + t * X i) - l * (2*b*v i*q + s*U i))) =
      D * (r * (ip w u * p + t * ip w X) - l * (2*b*ip w v*q + s*ip w U)) := by
  simp only [ip, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem inv_eq_aux {a b c : ℝ} (h : a ≠ 0) : a⁻¹*b = c ↔ b = a*c := by
  constructor
  · rintro rfl
    field_simp
  · rintro rfl
    field_simp

theorem dataStep (hd : 2 ≤ d) (x y : V d) (n : ℕ)
    (h : DataAt n x y) (k : DataAt (n+1) x y) : DataAt (n+2) x y := by
  obtain ⟨U,W,R,j,ux,wy,uy,wx,sr⟩ := h
  obtain ⟨X,Y,Z,f,xx,yy,yx,xy,sz⟩ := k
  let D := ((d : ℝ) + n - 1)⁻¹
  let r := (d : ℝ)+2*n
  let l := (n : ℝ)+1
  let a := ip x x
  let b := ip y y
  let t := ip x y
  let p := K (n+1) x y
  let q := K n x y
  refine ⟨fun i => D*(r*(y i*p+t*X i)-l*(2*b*x i*q+a*b*U i)),
          fun i => D*(r*(x i*p+t*Y i)-l*(2*a*y i*q+a*b*W i)),
          fun i => D*(r*(1*p+x i*X i+(y i*Y i+t*Z i))-
            l*(4*(x i*y i)*q+2*a*y i*U i+(2*b*x i*W i+a*b*R i))), ?_, ?_⟩
  · intro i
    simp only [Krec n]
    exact Jet.scale D ((Jet.scale r ((jetT x y i).mul (f i))).sub
      (Jet.scale l ((jetS x y i).mul (j i))))
  have tr : (∑ i, D*(r*(1*p+x i*X i+(y i*Y i+t*Z i))-
            l*(4*(x i*y i)*q+2*a*y i*U i+(2*b*x i*W i+a*b*R i)))) =
      D*(r*((d:ℝ)*p+ip x X+(ip y Y+t*∑ i, Z i)) -
        l*(4*ip x y*q+2*a*ip y U+(2*b*ip x W+a*b*∑ i, R i))) := by
    have cp : (d:ℝ)*p = ∑ _i : Fin d, p := by simp
    rw [cp]
    simp only [ip, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have nz : (d:ℝ)+n-1 ≠ 0 := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have key := prev hd x y n
  rw [tr, ip_step, ip_step, ip_step, ip_step]
  simp only [D,r,l,a,b,t,p,q,xx,yy,yx,xy,ux,wy,uy,wx,sz,sr,
    ip_swap x y,Nat.succ_sub_one,Nat.cast_succ]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Krec n]
    ring
  · rw [Krec n]
    ring
  · rw [inv_eq_aux nz]
    linear_combination -(ip y y * ((n:ℝ)+1)) * key
  · rw [inv_eq_aux nz]
    linear_combination -(ip x x * ((n:ℝ)+1)) * key
  · rw [inv_eq_aux nz]
    linear_combination -(((d:ℝ)+2*n+2) * ((n:ℝ)+1)) * key

theorem dataAll (hd : 2 ≤ d) (x y : V d) (n : ℕ) : DataAt n x y := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => Jet.const 1, ?_⟩
    simp [ip]
  | one =>
    refine ⟨y,x,fun _ => 1, fun i => jetT x y i, ?_⟩
    simp [K,zonal,ip_swap x y]
  | more n h k => exact dataStep hd x y n h k

abbrev DiffOp := (ℝ → ℝ) →ₗ[ℝ] ℝ

theorem diff_exists : ∃ L : DiffOp, ∀ (f : ℝ → ℝ) (b : ℝ), HasDerivAt f b 0 → L f = b := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | DifferentiableAt ℝ f 0}
      zero_mem' := differentiableAt_const _
      add_mem' := fun hf hg => DifferentiableAt.add hf hg
      smul_mem' := fun r _ hf => DifferentiableAt.const_smul hf r }
  have ds (f : S) : HasDerivAt (fun x => f.val x) (deriv f.val 0) 0 :=
    (show DifferentiableAt ℝ f.val 0 from f.property).hasDerivAt
  let T : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => deriv f.val 0
      map_add' := fun f g => ((ds f).add (ds g)).deriv
      map_smul' := fun r f => ((ds f).const_mul r).deriv }
  obtain ⟨L,hL⟩ := T.exists_extend
  refine ⟨L,fun f b hb => ?_⟩
  have h := DFunLike.congr_fun hL (⟨f,hb.differentiableAt⟩ : S)
  exact (show L f = deriv f 0 from h).trans hb.deriv

inductive Gram {α : Type} : (α → α → ℝ) → Prop
  | sq (f : α → ℝ) : Gram (fun x y => f x * f y)
  | scale {F : α → α → ℝ} (a : ℝ) (h : 0 ≤ a) : Gram F → Gram (fun x y => a * F x y)
  | sum {ι : Type} [Fintype ι] (F : ι → α → α → ℝ) :
      (∀ i, Gram (F i)) → Gram (fun x y => ∑ i, F i x y)

variable {α : Type} {H : α → α → ℝ}

theorem lin_mul {ι : Type} (L : (ι → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) (f : ι → ℝ) :
    L (fun x => a * f x) = a * L f := L.map_smul a f

theorem lin_mul' {ι : Type} (L : (ι → ℝ) →ₗ[ℝ] ℝ) (f : ι → ℝ) (a : ℝ) :
    L (fun x => f x * a) = L f * a := by
  simp only [mul_comm _ a,lin_mul]

theorem lin_sum {ι β : Type} [Fintype β] (L : (ι → ℝ) →ₗ[ℝ] ℝ) (f : ι → β → ℝ) :
    L (fun x => ∑ i, f x i) = ∑ i, L (fun x => f x i) := by
  rw [← map_sum]
  congr 1
  funext x
  simp

theorem Gram.lift (h : Gram H) (L : α → (α → ℝ) →ₗ[ℝ] ℝ) :
    Gram (fun x y => L x (fun u => L y (H u))) := by
  induction h with
  | sq f =>
    simp only [lin_mul,lin_mul']
    exact Gram.sq (fun x => L x f)
  | scale a ha _ ih =>
    simp only [lin_mul]
    exact Gram.scale a ha ih
  | sum F _ ih =>
    simp only [lin_sum]
    exact Gram.sum _ ih

def raiseOp (L : DiffOp) (r : ℝ) (i : Fin d) (x : V d) : (V d → ℝ) →ₗ[ℝ] ℝ where
  toFun f := r * x i * f x - ip x x * L (fun u => f (sh x i u))
  map_add' f g := by
    have h := L.map_add (fun u => f (sh x i u)) (fun u => g (sh x i u))
    simp only [Pi.add_apply] at h ⊢
    change L (fun u => f (sh x i u) + g (sh x i u)) = _ at h
    rw [h]; ring
  map_smul' a f := by
    simp only [Pi.smul_apply,smul_eq_mul, RingHom.id_apply, lin_mul]
    ring

theorem lifted (L : DiffOp) (hL : ∀ (f : ℝ → ℝ) b, HasDerivAt f b 0 → L f = b)
    (r : ℝ) (x y : V d) (i : Fin d) (H : V d → V d → ℝ)
    (h : Jet (fun u v => H (sh x i u) (sh y i v)) (H x y) b c m) :
    raiseOp L r i x (fun u => raiseOp L r i y (H u)) =
      r^2*(x i*y i)*H x y - r*ip y y*(x i*c) - r*ip x x*(y i*b)
        + ip x x*ip y y*m := by
  obtain ⟨_,hx,g,hg,hc,hm⟩ := h
  have hz (z : V d) : sh z i 0 = z := by funext j; simp [sh]
  simp only [hz y] at hx
  have eq (u : ℝ) : raiseOp L r i y (H (sh x i u)) =
      r*y i*H (sh x i u) y - ip y y*g u := by
    change _ - _ * L _ = _
    rw [hL _ _ (hg u)]
  have eq0 := eq 0
  rw [hz x,hc] at eq0
  change r*x i*raiseOp L r i y (H x) - ip x x*L (fun u => raiseOp L r i y (H (sh x i u))) = _
  simp only [eq0,eq]
  rw [hL (fun u => r*y i*H (sh x i u) y - ip y y*g u) _ ((hx.const_mul (r*y i)).sub (hm.const_mul (ip y y)))]
  ring

theorem gramK (hd : 2 ≤ d) (n : ℕ) : Gram (@K d n) := by
  obtain ⟨L,hL⟩ := diff_exists
  induction n with
  | zero =>
    change Gram (fun _ _ : V d => (1:ℝ))
    simpa using (Gram.sq (fun _ : V d => (1:ℝ)))
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact Gram.sum (fun i (x y : V d) => x i * y i) (fun i => Gram.sq (fun x : V d => x i))
    let r := (d:ℝ)+2*n-2
    let l := (d:ℝ)+n-2
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hr : 0 < r := by unfold r; linarith
    have hl : 0 < l := by unfold l; linarith
    let F := fun (i : Fin d) (x y : V d) => raiseOp L r i x (fun u => raiseOp L r i y (K n u))
    have e : @K d (n+1) = fun x y => (r*l)⁻¹ * ∑ i, F i x y := by
      funext x y
      obtain ⟨X,Y,Z,j,_,_,hy,hx,hz⟩ := dataAll hd x y n
      have s : (∑ i, F i x y) = r^2*ip x y*K n x y - r*ip y y*ip x Y -
          r*ip x x*ip y X + ip x x*ip y y*(∑ i, Z i) := by
        change (∑ i, F i x y) = r^2*(∑ i, x i*y i)*K n x y - r*ip y y*(∑ i, x i*Y i) -
          r*ip x x*(∑ i, y i*X i) + ip x x*ip y y*(∑ i, Z i)
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact sum_congr rfl fun i _ => lifted L hL r x y i (K n) (j i)
      rw [s,hx,hy,hz,eq_comm,inv_eq_aux (mul_pos hr hl).ne']
      unfold l r
      linear_combination -((d:ℝ)+2*n-2) * prev hd x y n
    rw [e]
    exact Gram.scale _ (by positivity) (Gram.sum F fun i => ih.lift (raiseOp L r i))

theorem Gram.nonneg {β : Type} (h : Gram H) (C : Finset β) (g : β → α) (w : β → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, w x * w y * H (g x) (g y) := by
  induction h with
  | sq f =>
    convert sq_nonneg (∑ x ∈ C, w x * f (g x)) using 1
    rw [pow_two, Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun y _ => by ring
  | scale a ha _ ih =>
    convert mul_nonneg ha ih using 1
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  | sum F _ ih =>
    simp only [Finset.mul_sum]
    exact by
      convert sum_nonneg (s := univ) (fun i _ => ih i) using 1
      symm
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm

def vec (x : E d) : V d := fun i => x i
theorem ip_vec (x y : E d) : ip (vec x) (vec y) = ⟪x,y⟫ := by
  simp [ip,vec,PiLp.inner_apply,mul_comm]

theorem self_one {x : E d} (h : ‖x‖ = 1) : ⟪x,x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,h,one_pow]

theorem normalized (d k : ℕ) (hd : 2 ≤ d) : P d k 1 = 1 := by
  unfold P
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h k =>
    have nz : (d:ℝ)+n-1 ≠ 0 := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
    rw [zonal, h, k, inv_eq_aux nz]
    ring

theorem gegenbauer_psd {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (C : Finset (E d))
    (h : ∀ x ∈ C, ‖x‖ = 1) (w : E d → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, w x * w y * P d k ⟪x, y⟫ := by
  convert (gramK hd k).nonneg C vec w using 1
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  simp only [K,P,ip_vec,self_one (h x hx),self_one (h y hy),one_mul]

def PositiveOn (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ C : Finset (E d), (∀ x ∈ C, ‖x‖ = 1) → 0 ≤ ∑ x ∈ C, ∑ y ∈ C, f ⟪x,y⟫

theorem pos_term (hd : 2 ≤ d) (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    PositiveOn d (fun t => a * P d k t) := by
  intro C h
  simpa only [one_mul, Finset.mul_sum] using
    mul_nonneg ha (gegenbauer_psd hd k C h (fun _ => 1))

theorem pos_add {f g : ℝ → ℝ} (hf : PositiveOn d f) (hg : PositiveOn d g) :
    PositiveOn d (fun t => f t + g t) := by
  intro C h
  simp only [sum_add_distrib]
  exact add_nonneg (hf C h) (hg C h)

theorem basic_bound {c : ℝ} {C : Finset (E d)} (h : IsSphericalCode d c C)
    (a : ℝ) (f : ℝ → ℝ) (ha : 0 < a) (h1 : 0 ≤ f 1) (hp : PositiveOn d (fun t => f t - a))
    (hs : ∀ t ∈ Set.Icc (-1 : ℝ) c, f t ≤ 0) :
    (C.card : ℝ) ≤ f 1 / a := by
  classical
  by_cases he : C.Nonempty
  · have H := hp C h.1
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at H
    have hu : (∑ x ∈ C, ∑ y ∈ C, f ⟪x,y⟫) ≤ ∑ _x ∈ C, f 1 := by
      refine sum_le_sum fun x hx => ?_
      calc
        _ ≤ ∑ y ∈ C, if x = y then f 1 else 0 := by
          refine sum_le_sum fun y hy => ?_
          split
          · next e => subst y; rw [self_one (h.1 x hx)]
          · next ne =>
              have hl := abs_real_inner_le_norm x y
              rw [h.1 x hx,h.1 y hy,one_mul] at hl
              exact hs _ ⟨(abs_le.mp hl).1,h.2 x hx y hy ne⟩
        _ = _ := by simp [hx]
    rw [sum_const,nsmul_eq_mul] at hu
    have hc : 0 < (C.card:ℝ) := by exact_mod_cast card_pos.mpr he
    exact (le_div_iff₀ ha).mpr (le_of_mul_le_mul_left ((sub_nonneg.mp H).trans hu) hc)
  · rw [not_nonempty_iff_eq_empty.mp he]
    simpa using div_nonneg h1 ha.le

theorem delsarte {d : ℕ} {c : ℝ} {C : Finset (E d)} (hd : 2 ≤ d)
    (h : IsSphericalCode d c C) (a : ℝ) (s : Finset ℕ) (b : ℕ → ℝ)
    (f : ℝ → ℝ) (ha : 0 < a) (hb : ∀ k ∈ s, 0 ≤ b k)
    (hf : ∀ t, f t = a + ∑ k ∈ s, b k * P d k t)
    (hs : ∀ t ∈ Set.Icc (-1 : ℝ) c, f t ≤ 0) :
    (C.card : ℝ) ≤ f 1 / a := by
  have h1 : 0 ≤ f 1 := by
    rw [hf]
    exact add_nonneg ha.le (sum_nonneg fun k hk => by rw [normalized d k hd, mul_one]; exact hb k hk)
  apply basic_bound h a f ha h1 _ hs
  intro T ht
  simp only [hf,add_sub_cancel_left]
  convert sum_nonneg (s := s) (fun i hi => pos_term hd i _ (hb i hi) T ht) using 1
  symm
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm
end Spherical
