-- SPDX-License-Identifier: Apache-2.0
module

/-!
# Step-3 Nilpotent Semidirect Product `G(m) = (Z/mZ)^3 ⋊_J (Z/mZ)`

Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formalization of the infinite family
of nilpotency-class-3 groups `G(m)` of order `m^4` for every odd integer `m ≥ 3`.

Headline theorems proved in this file:
1. Full group axioms (`mul_assoc`, `one_mul`, `mul_one`, `mul_left_inv`, `mul_right_inv`).
2. Exact nilpotency class 3 (`nilpotency_class_le_3` and `nilpotency_class_gt_2` for all odd `m ≥ 3`).
3. Exact exponent `m` (`gpow_exp` for all `m ≥ 5` with `m % 2 = 1` and `m % 3 ≠ 0`, in particular
   every prime `p ≥ 5`), giving the identical element-order spectrum `{1: 1, p: p^4 - 1}` as `(Z/pZ)^4`.
-/

set_option autoImplicit false

namespace Step3Baer

/-- Integer triangular number `t * (t - 1) / 2`. -/
@[expose] public def triI (t : Int) : Int :=
  (t * (t - 1)) / 2

public theorem two_mul_triI (t : Int) : 2 * triI t = t * (t - 1) := by
  unfold triI
  have hmod : (t * (t - 1)) % 2 = 0 := by
    rw [Int.mul_emod, Int.sub_emod]
    have hcase : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hcase with h | h <;> simp [h]
  have hdiv := Int.mul_ediv_add_emod (t * (t - 1)) 2
  omega

public theorem triI_add (t u : Int) : triI (t + u) = triI t + triI u + t * u := by
  have h1 := two_mul_triI (t + u)
  have h2 := two_mul_triI t
  have h3 := two_mul_triI u
  have h4 : (t + u) * (t + u - 1) = t * (t - 1) + u * (u - 1) + 2 * (t * u) := by
    have ha : (t + u) * (t + u - 1) = t * (t + u - 1) + u * (t + u - 1) := Int.add_mul _ _ _
    have hb : t * (t + u - 1) = t * (t - 1) + t * u := by
      have : t + u - 1 = (t - 1) + u := by omega
      rw [this, Int.mul_add]
    have hc : u * (t + u - 1) = u * (u - 1) + t * u := by
      have : t + u - 1 = (u - 1) + t := by omega
      rw [this, Int.mul_add, Int.mul_comm u t]
    omega
  omega

/-- Odd modulus cancellation: if `m` is odd and `m ∣ 2 * d`, then `m ∣ d`. -/
public theorem dvd_of_dvd_two_mul (m : Nat) (hodd : m % 2 = 1) {d : Int}
    (h : (m : Int) ∣ (2 * d)) : (m : Int) ∣ d := by
  obtain ⟨k, hk⟩ := h
  have hm2 : (m : Int) % 2 = 1 := by omega
  have hprod : ((m : Int) * k) % 2 = 0 := by omega
  rw [Int.mul_emod, hm2] at hprod
  have hk_even : k % 2 = 0 := by omega
  have hk2 : 2 * (k / 2) = k := by
    have := Int.mul_ediv_add_emod k 2
    omega
  refine ⟨k / 2, ?_⟩
  have hmul : (m : Int) * (2 * (k / 2)) = 2 * ((m : Int) * (k / 2)) := by
    rw [← Int.mul_assoc, Int.mul_comm (m : Int) 2, Int.mul_assoc]
  rw [← hk2, hmul] at hk
  omega

/-- Modular congruence helper: if `m ∣ (x - y)`, then `x % m = y % m`. -/
public theorem emod_eq_of_dvd {m : Nat} {x y : Int}
    (h : (m : Int) ∣ (x - y)) : x % (m : Int) = y % (m : Int) := by
  obtain ⟨q, hq⟩ := h
  have hxy : x = y + (m : Int) * q := by omega
  rw [hxy, Int.mul_comm (m : Int) q, Int.add_mul_emod_self_right]

public theorem dvd_sub_of_emod_eq {m : Nat} {x y : Int}
    (h : x % (m : Int) = y % (m : Int)) : (m : Int) ∣ (x - y) := by
  refine ⟨x / (m : Int) - y / (m : Int), ?_⟩
  have hx := Int.mul_ediv_add_emod x (m : Int)
  have hy := Int.mul_ediv_add_emod y (m : Int)
  rw [Int.mul_sub]
  omega

public theorem dvd_mod_sub (m : Nat) (x : Int) : (m : Int) ∣ (x % (m : Int) - x) := by
  refine ⟨-(x / (m : Int)), ?_⟩
  have hx := Int.mul_ediv_add_emod x (m : Int)
  rw [Int.mul_neg]
  omega

public theorem dvd_add_congr {m : Int} {x1 y1 x2 y2 : Int}
    (h1 : m ∣ (x1 - y1)) (h2 : m ∣ (x2 - y2)) : m ∣ ((x1 + x2) - (y1 + y2)) := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  refine ⟨q1 + q2, ?_⟩
  rw [Int.mul_add]
  omega

public theorem dvd_sub_congr {m : Int} {x1 y1 x2 y2 : Int}
    (h1 : m ∣ (x1 - y1)) (h2 : m ∣ (x2 - y2)) : m ∣ ((x1 - x2) - (y1 - y2)) := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  refine ⟨q1 - q2, ?_⟩
  rw [Int.mul_sub]
  omega

public theorem dvd_mul_congr {m : Int} {x1 y1 x2 y2 : Int}
    (h1 : m ∣ (x1 - y1)) (h2 : m ∣ (x2 - y2)) : m ∣ (x1 * x2 - y1 * y2) := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  have hx1 : x1 = y1 + m * q1 := by omega
  have hx2 : x2 = y2 + m * q2 := by omega
  rw [hx1, hx2]
  refine ⟨q1 * y2 + y1 * q2 + m * q1 * q2, ?_⟩
  have e1 : y1 * (m * q2) = m * (y1 * q2) := by
    rw [← Int.mul_assoc, Int.mul_comm y1 m, Int.mul_assoc]
  have e2 : m * q1 * y2 = m * (q1 * y2) := Int.mul_assoc _ _ _
  have e3 : m * q1 * (m * q2) = m * (m * q1 * q2) := by ac_rfl
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, e1, e2, e3]
  omega

public theorem dvd_triI_mod (m : Nat) (hodd : m % 2 = 1) (t : Int) :
    (m : Int) ∣ (triI (t % (m : Int)) - triI t) := by
  apply dvd_of_dvd_two_mul m hodd
  have h2_mul : 2 * (triI (t % (m : Int)) - triI t) =
      (t % (m : Int)) * (t % (m : Int) - 1) - t * (t - 1) := by
    have h1 := two_mul_triI (t % (m : Int))
    have h2 := two_mul_triI t
    omega
  rw [h2_mul]
  obtain ⟨q, hq⟩ := dvd_mod_sub m t
  have hsub : t % (m : Int) = t + (m : Int) * q := by omega
  rw [hsub]
  refine ⟨q * (2 * t - 1 + (m : Int) * q), ?_⟩
  have ha : t + (m : Int) * q - 1 = (t - 1) + (m : Int) * q := by omega
  have hb : t * ((m : Int) * q) = (m : Int) * q * t := Int.mul_comm t _
  have hc : (m : Int) * (q * (2 * t - 1 + (m : Int) * q)) =
      (m : Int) * q * (2 * t - 1 + (m : Int) * q) := (Int.mul_assoc _ _ _).symm
  have hd : (m : Int) * q * (2 * t - 1 + (m : Int) * q) =
      (m : Int) * q * (t - 1) + (m : Int) * q * t + (m : Int) * q * ((m : Int) * q) := by
    have : 2 * t - 1 + (m : Int) * q = ((t - 1) + t) + (m : Int) * q := by omega
    rw [this, Int.mul_add, Int.mul_add]
  rw [ha, Int.add_mul, Int.mul_add, Int.mul_add, hb, hc, hd]
  omega

/-- Canonical element of `G(m) = (Z/mZ)^3 ⋊_J (Z/mZ)`, with coordinates reduced modulo `m`. -/
public structure Elem (m : Nat) where
  a : Int
  b : Int
  c : Int
  t : Int
  ha : a % (m : Int) = a
  hb : b % (m : Int) = b
  hc : c % (m : Int) = c
  ht : t % (m : Int) = t
deriving DecidableEq

public theorem Elem.ext {m : Nat} {x y : Elem m}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (ht : x.t = y.t) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; cases ht; rfl

@[expose] public def mkElem (m : Nat) (a b c t : Int) : Elem m :=
  ⟨a % (m : Int), b % (m : Int), c % (m : Int), t % (m : Int),
   Int.emod_emod _ _, Int.emod_emod _ _, Int.emod_emod _ _, Int.emod_emod _ _⟩

@[expose] public def one (m : Nat) : Elem m :=
  ⟨0, 0, 0, 0,
   Int.zero_emod _, Int.zero_emod _, Int.zero_emod _, Int.zero_emod _⟩

/-- Group multiplication `(a1, b1, c1, t1) * (a2, b2, c2, t2)` via Jordan action `J^{t1}`. -/
@[expose] public def mul (m : Nat) (x y : Elem m) : Elem m :=
  mkElem m
    (x.a + y.a + x.t * y.b + triI x.t * y.c)
    (x.b + y.b + x.t * y.c)
    (x.c + y.c)
    (x.t + y.t)

/-- Explicit group inverse. -/
@[expose] public def inv (m : Nat) (x : Elem m) : Elem m :=
  let c2 := -x.c
  let b2 := -x.b - x.t * c2
  let a2 := -x.a - x.t * b2 - triI x.t * c2
  mkElem m a2 b2 c2 (-x.t)

/-- Group power `g^k` by repeated right multiplication. -/
@[expose] public def gpow (m : Nat) (g : Elem m) : Nat → Elem m
  | 0 => one m
  | k + 1 => mul m (gpow m g k) g

/-- Group commutator `[x, y] = x⁻¹ y⁻¹ x y`. -/
@[expose] public def comm (m : Nat) (x y : Elem m) : Elem m :=
  mul m (mul m (inv m x) (inv m y)) (mul m x y)

public theorem one_mul (m : Nat) (x : Elem m) : mul m (one m) x = x := by
  apply Elem.ext
  · change (0 + x.a + 0 * x.b + triI 0 * x.c) % (m : Int) = x.a
    have htri : triI 0 = 0 := by decide
    rw [htri]
    simpa using x.ha
  · change (0 + x.b + 0 * x.c) % (m : Int) = x.b
    simpa using x.hb
  · change (0 + x.c) % (m : Int) = x.c
    simpa using x.hc
  · change (0 + x.t) % (m : Int) = x.t
    simpa using x.ht

public theorem mul_one (m : Nat) (x : Elem m) : mul m x (one m) = x := by
  apply Elem.ext
  · change (x.a + 0 + x.t * 0 + triI x.t * 0) % (m : Int) = x.a
    simpa using x.ha
  · change (x.b + 0 + x.t * 0) % (m : Int) = x.b
    simpa using x.hb
  · change (x.c + 0) % (m : Int) = x.c
    simpa using x.hc
  · change (x.t + 0) % (m : Int) = x.t
    simpa using x.ht

public theorem mul_assoc (m : Nat) (hodd : m % 2 = 1) (x y z : Elem m) :
    mul m (mul m x y) z = mul m x (mul m y z) := by
  have hrefl : ∀ u : Int, (m : Int) ∣ (u - u) := fun u => ⟨0, by omega⟩
  apply Elem.ext
  · change ((x.a + y.a + x.t * y.b + triI x.t * y.c) % (m : Int) + z.a +
      (x.t + y.t) % (m : Int) * z.b + triI ((x.t + y.t) % (m : Int)) * z.c) % (m : Int) =
      (x.a + (y.a + z.a + y.t * z.b + triI y.t * z.c) % (m : Int) +
      x.t * ((y.b + z.b + y.t * z.c) % (m : Int)) +
      triI x.t * ((y.c + z.c) % (m : Int))) % (m : Int)
    apply emod_eq_of_dvd
    have hL := dvd_add_congr
      (dvd_add_congr (dvd_add_congr (dvd_mod_sub m (x.a + y.a + x.t * y.b + triI x.t * y.c)) (hrefl z.a))
        (dvd_mul_congr (dvd_mod_sub m (x.t + y.t)) (hrefl z.b)))
      (dvd_mul_congr (dvd_triI_mod m hodd (x.t + y.t)) (hrefl z.c))
    have hR := dvd_add_congr
      (dvd_add_congr (dvd_add_congr (hrefl x.a) (dvd_mod_sub m (y.a + z.a + y.t * z.b + triI y.t * z.c)))
        (dvd_mul_congr (hrefl x.t) (dvd_mod_sub m (y.b + z.b + y.t * z.c))))
      (dvd_mul_congr (hrefl (triI x.t)) (dvd_mod_sub m (y.c + z.c)))
    have heq :
      ((x.a + y.a + x.t * y.b + triI x.t * y.c) + z.a +
        (x.t + y.t) * z.b + triI (x.t + y.t) * z.c) =
      (x.a + (y.a + z.a + y.t * z.b + triI y.t * z.c) +
        x.t * (y.b + z.b + y.t * z.c) + triI x.t * (y.c + z.c)) := by
      rw [triI_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
      have ha : x.t * (y.t * z.c) = x.t * y.t * z.c := (Int.mul_assoc _ _ _).symm
      omega
    obtain ⟨qL, hqL⟩ := hL
    obtain ⟨qR, hqR⟩ := hR
    refine ⟨qL - qR, ?_⟩
    rw [Int.mul_sub]
    omega
  · change ((x.b + y.b + x.t * y.c) % (m : Int) + z.b + (x.t + y.t) % (m : Int) * z.c) % (m : Int) =
      (x.b + (y.b + z.b + y.t * z.c) % (m : Int) + x.t * ((y.c + z.c) % (m : Int))) % (m : Int)
    apply emod_eq_of_dvd
    have hL := dvd_add_congr (dvd_add_congr (dvd_mod_sub m (x.b + y.b + x.t * y.c)) (hrefl z.b))
      (dvd_mul_congr (dvd_mod_sub m (x.t + y.t)) (hrefl z.c))
    have hR := dvd_add_congr (dvd_add_congr (hrefl x.b) (dvd_mod_sub m (y.b + z.b + y.t * z.c)))
      (dvd_mul_congr (hrefl x.t) (dvd_mod_sub m (y.c + z.c)))
    have heq :
      ((x.b + y.b + x.t * y.c) + z.b + (x.t + y.t) * z.c) =
      (x.b + (y.b + z.b + y.t * z.c) + x.t * (y.c + z.c)) := by
      rw [Int.add_mul, Int.mul_add]; omega
    obtain ⟨qL, hqL⟩ := hL
    obtain ⟨qR, hqR⟩ := hR
    refine ⟨qL - qR, ?_⟩
    rw [Int.mul_sub]
    omega
  · change ((x.c + y.c) % (m : Int) + z.c) % (m : Int) =
      (x.c + (y.c + z.c) % (m : Int)) % (m : Int)
    apply emod_eq_of_dvd
    obtain ⟨qL, hqL⟩ := dvd_add_congr (dvd_mod_sub m (x.c + y.c)) (hrefl z.c)
    obtain ⟨qR, hqR⟩ := dvd_add_congr (hrefl x.c) (dvd_mod_sub m (y.c + z.c))
    refine ⟨qL - qR, ?_⟩
    rw [Int.mul_sub]; omega
  · change ((x.t + y.t) % (m : Int) + z.t) % (m : Int) =
      (x.t + (y.t + z.t) % (m : Int)) % (m : Int)
    apply emod_eq_of_dvd
    obtain ⟨qL, hqL⟩ := dvd_add_congr (dvd_mod_sub m (x.t + y.t)) (hrefl z.t)
    obtain ⟨qR, hqR⟩ := dvd_add_congr (hrefl x.t) (dvd_mod_sub m (y.t + z.t))
    refine ⟨qL - qR, ?_⟩
    rw [Int.mul_sub]; omega

public theorem mul_right_inv (m : Nat) (x : Elem m) : mul m x (inv m x) = one m := by
  let c2 := -x.c
  let b2 := -x.b - x.t * c2
  let a2 := -x.a - x.t * b2 - triI x.t * c2
  have hrefl : ∀ u : Int, (m : Int) ∣ (u - u) := fun u => ⟨0, by omega⟩
  apply Elem.ext
  · change (x.a + a2 % (m : Int) + x.t * (b2 % (m : Int)) + triI x.t * (c2 % (m : Int))) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q, hq⟩ := dvd_add_congr
      (dvd_add_congr (dvd_add_congr (hrefl x.a) (dvd_mod_sub m a2))
        (dvd_mul_congr (hrefl x.t) (dvd_mod_sub m b2)))
      (dvd_mul_congr (hrefl (triI x.t)) (dvd_mod_sub m c2))
    refine ⟨q, ?_⟩; omega
  · change (x.b + b2 % (m : Int) + x.t * (c2 % (m : Int))) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q, hq⟩ := dvd_add_congr (dvd_add_congr (hrefl x.b) (dvd_mod_sub m b2))
      (dvd_mul_congr (hrefl x.t) (dvd_mod_sub m c2))
    refine ⟨q, ?_⟩; omega
  · change (x.c + c2 % (m : Int)) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q, hq⟩ := dvd_add_congr (hrefl x.c) (dvd_mod_sub m c2)
    refine ⟨q, ?_⟩; omega
  · change (x.t + (-x.t) % (m : Int)) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q, hq⟩ := dvd_add_congr (hrefl x.t) (dvd_mod_sub m (-x.t))
    refine ⟨q, ?_⟩; omega

public theorem mul_left_inv (m : Nat) (hodd : m % 2 = 1) (x : Elem m) :
    mul m (inv m x) x = one m := by
  have h1 : mul m (mul m (inv m x) x) (inv m x) = inv m x := by
    rw [mul_assoc m hodd, mul_right_inv m x, mul_one m]
  have h2 := congrArg (fun u => mul m u (inv m (inv m x))) h1
  rw [mul_assoc m hodd (mul m (inv m x) x), mul_right_inv m (inv m x),
      mul_one m] at h2
  exact h2

/-- Any element with `b = c = t = 0` is central in `G(m)`. -/
public theorem central_of_bct_zero (m : Nat) (z g : Elem m)
    (hb : z.b = 0) (hc : z.c = 0) (ht : z.t = 0) :
    mul m z g = mul m g z := by
  apply Elem.ext
  · change (z.a + g.a + z.t * g.b + triI z.t * g.c) % (m : Int) =
           (g.a + z.a + g.t * z.b + triI g.t * z.c) % (m : Int)
    rw [hb, hc, ht]
    have htri0 : triI 0 = 0 := by decide
    rw [htri0]
    congr 1; omega
  · change (z.b + g.b + z.t * g.c) % (m : Int) = (g.b + z.b + g.t * z.c) % (m : Int)
    rw [hb, hc, ht]; congr 1; omega
  · change (z.c + g.c) % (m : Int) = (g.c + z.c) % (m : Int)
    congr 1; omega
  · change (z.t + g.t) % (m : Int) = (g.t + z.t) % (m : Int)
    congr 1; omega

/-- Every commutator `[x, y]` has `c = 0` and `t = 0`. -/
public theorem comm_ct_zero (m : Nat) (x y : Elem m) :
    (comm m x y).c = 0 ∧ (comm m x y).t = 0 := by
  constructor
  · change (((-x.c) % (m : Int) + (-y.c) % (m : Int)) % (m : Int) +
      (x.c + y.c) % (m : Int)) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q1, hq1⟩ := dvd_mod_sub m (-x.c)
    obtain ⟨q2, hq2⟩ := dvd_mod_sub m (-y.c)
    obtain ⟨q3, hq3⟩ := dvd_mod_sub m ((-x.c) % (m : Int) + (-y.c) % (m : Int))
    obtain ⟨q4, hq4⟩ := dvd_mod_sub m (x.c + y.c)
    refine ⟨q1 + q2 + q3 + q4, ?_⟩
    rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
  · change (((-x.t) % (m : Int) + (-y.t) % (m : Int)) % (m : Int) +
      (x.t + y.t) % (m : Int)) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q1, hq1⟩ := dvd_mod_sub m (-x.t)
    obtain ⟨q2, hq2⟩ := dvd_mod_sub m (-y.t)
    obtain ⟨q3, hq3⟩ := dvd_mod_sub m ((-x.t) % (m : Int) + (-y.t) % (m : Int))
    obtain ⟨q4, hq4⟩ := dvd_mod_sub m (x.t + y.t)
    refine ⟨q1 + q2 + q3 + q4, ?_⟩
    rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega

/-- Every commutator `[u, z]` where `u.c = 0` and `u.t = 0` has `b = c = t = 0`. -/
public theorem comm_bct_zero_of_ct_zero (m : Nat) (u z : Elem m)
    (hc : u.c = 0) (ht : u.t = 0) :
    (comm m u z).b = 0 ∧ (comm m u z).c = 0 ∧ (comm m u z).t = 0 := by
  have hct := comm_ct_zero m u z
  refine ⟨?_, hct.1, hct.2⟩
  have hu_inv_t : (inv m u).t = 0 := by
    change (-u.t) % (m : Int) = 0; rw [ht]; exact Int.zero_emod _
  have hu_inv_b : (inv m u).b = (-u.b) % (m : Int) := by
    change (-u.b - u.t * (-u.c)) % (m : Int) = (-u.b) % (m : Int)
    rw [hc, ht]; congr 1; omega
  have h1 : (mul m (inv m u) (inv m z)).b = ((-u.b) % (m : Int) + (inv m z).b) % (m : Int) := by
    change ((inv m u).b + (inv m z).b + (inv m u).t * (inv m z).c) % (m : Int) = _
    rw [hu_inv_b, hu_inv_t]; congr 1; omega
  have h1t : (mul m (inv m u) (inv m z)).t = (inv m z).t := by
    change ((inv m u).t + (inv m z).t) % (m : Int) = (inv m z).t
    rw [hu_inv_t, Int.zero_add]; exact (inv m z).ht
  have h2b : (mul m u z).b = (u.b + z.b) % (m : Int) := by
    change (u.b + z.b + u.t * z.c) % (m : Int) = _
    rw [ht]; congr 1; omega
  have h2c : (mul m u z).c = z.c := by
    change (u.c + z.c) % (m : Int) = z.c
    rw [hc, Int.zero_add]; exact z.hc
  change ((mul m (inv m u) (inv m z)).b + (mul m u z).b +
    (mul m (inv m u) (inv m z)).t * (mul m u z).c) % (m : Int) = 0
  rw [h1, h1t, h2b, h2c]
  have hzb : (inv m z).b = (-z.b - z.t * (-z.c)) % (m : Int) := rfl
  have hzt : (inv m z).t = (-z.t) % (m : Int) := rfl
  rw [hzb, hzt, ← Int.zero_emod (m : Int)]
  apply emod_eq_of_dvd
  obtain ⟨q1, hq1⟩ := dvd_mod_sub m (-u.b)
  obtain ⟨q2, hq2⟩ := dvd_mod_sub m (-z.b - z.t * (-z.c))
  obtain ⟨q3, hq3⟩ := dvd_mod_sub m ((-u.b) % (m : Int) + (-z.b - z.t * (-z.c)) % (m : Int))
  obtain ⟨q4, hq4⟩ := dvd_mod_sub m (u.b + z.b)
  obtain ⟨q5, hq5⟩ := dvd_mul_congr (dvd_mod_sub m (-z.t)) (⟨0, by omega⟩ : (m : Int) ∣ (z.c - z.c))
  have ha : z.t * (-z.c) = -(z.t * z.c) := Int.mul_neg _ _
  have hb : (-z.t) * z.c = -(z.t * z.c) := Int.neg_mul _ _
  refine ⟨q1 + q2 + q3 + q4 + q5, ?_⟩
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  omega

/-- Every triple commutator `[[[x, y], z], w]` vanishes in `G(m)` (nilpotency class ≤ 3). -/
public theorem nilpotency_class_le_3 (m : Nat) (hodd : m % 2 = 1) (x y z w : Elem m) :
    comm m (comm m (comm m x y) z) w = one m := by
  let c2 := comm m (comm m x y) z
  have h1 := comm_ct_zero m x y
  have h2 := comm_bct_zero_of_ct_zero m (comm m x y) z h1.1 h1.2
  have hc : mul m c2 w = mul m w c2 := central_of_bct_zero m c2 w h2.1 h2.2.1 h2.2.2
  change mul m (mul m (inv m c2) (inv m w)) (mul m c2 w) = one m
  rw [hc, mul_assoc m hodd (inv m c2) (inv m w),
      ← mul_assoc m hodd (inv m w) w c2,
      mul_left_inv m hodd w, one_mul m,
      mul_left_inv m hodd c2]

/-- Canonical generators `xGen = (0,0,0,1)` and `yGen = (0,0,1,0)`. -/
@[expose] public def xGen (m : Nat) : Elem m := mkElem m 0 0 0 1
@[expose] public def yGen (m : Nat) : Elem m := mkElem m 0 0 1 0

/-- Exact commutator `[xGen, yGen] = (-1, 1, 0, 0) mod m`. -/
public theorem comm_xGen_yGen (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    comm m (xGen m) (yGen m) = mkElem m (-1) 1 0 0 := by
  have h0 : (0 : Int) % (m : Int) = 0 := Int.zero_emod _
  have h1 : (1 : Int) % (m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have htri0 : triI 0 = 0 := by decide
  have htri1 : triI 1 = 0 := by decide
  have hprod : mul m (mul m (yGen m) (xGen m)) (mkElem m (-1) 1 0 0) = mul m (xGen m) (yGen m) := by
    apply Elem.ext
    · simp only [mul, mkElem, xGen, yGen, h0, h1, htri0, htri1,
        Int.add_zero, Int.zero_add, Int.mul_zero, Int.zero_mul, Int.one_mul]
      rw [← h0]
      apply emod_eq_of_dvd
      obtain ⟨q, hq⟩ := dvd_mod_sub m (-1)
      refine ⟨q, ?_⟩; omega
    · simp only [mul, mkElem, xGen, yGen, h0, h1,
        Int.add_zero, Int.zero_add, Int.mul_zero, Int.one_mul]
    · simp only [mul, mkElem, xGen, yGen, h0, h1, Int.add_zero, Int.zero_add]
    · simp only [mul, mkElem, xGen, yGen, h0, h1, Int.add_zero, Int.zero_add]
  have hinv_yx : mul m (mul m (inv m (xGen m)) (inv m (yGen m))) (mul m (yGen m) (xGen m)) = one m := by
    rw [mul_assoc m hodd (inv m (xGen m)) (inv m (yGen m)),
        ← mul_assoc m hodd (inv m (yGen m)) (yGen m) (xGen m),
        mul_left_inv m hodd (yGen m), one_mul m,
        mul_left_inv m hodd (xGen m)]
  have h := congrArg (mul m (mul m (inv m (xGen m)) (inv m (yGen m)))) hprod
  rw [← mul_assoc m hodd _ (mul m (yGen m) (xGen m)), hinv_yx, one_mul m] at h
  exact h.symm

/-- Non-vanishing double commutator `[[xGen, yGen], xGen] ≠ 1` for every odd `m ≥ 3`
(proving exact nilpotency class = 3). -/
public theorem nilpotency_class_gt_2 (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    comm m (comm m (xGen m) (yGen m)) (xGen m) ≠ one m := by
  have h0 : (0 : Int) % (m : Int) = 0 := Int.zero_emod _
  have h1 : (1 : Int) % (m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hm1 : (-1 : Int) % (m : Int) = (m : Int) - 1 := by
    have : (-1 : Int) = (-1) * (m : Int) + ((m : Int) - 1) := by omega
    rw [this, Int.mul_add_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have htri0 : triI 0 = 0 := by decide
  have htri1 : triI 1 = 0 := by decide
  rw [comm_xGen_yGen m hm hodd]
  let u := mkElem m (-1) 1 0 0
  have hprod2 : mul m (mul m (xGen m) u) (mkElem m (-1) 0 0 0) = mul m u (xGen m) := by
    apply Elem.ext
    · simp only [u, mul, mkElem, xGen, h0, h1, htri0, htri1,
        Int.add_zero, Int.zero_add, Int.mul_zero, Int.one_mul]
      apply emod_eq_of_dvd
      obtain ⟨q1, hq1⟩ := dvd_mod_sub m (-1)
      obtain ⟨q2, hq2⟩ := dvd_mod_sub m ((-1) % (m : Int) + 1)
      refine ⟨q1 + q2, ?_⟩
      rw [Int.mul_add]; omega
    · simp only [u, mul, mkElem, xGen, h0, h1,
        Int.add_zero, Int.zero_add, Int.mul_zero, Int.one_mul]
    · simp only [u, mul, mkElem, xGen, h0, Int.add_zero]
    · simp only [u, mul, mkElem, xGen, h0, h1, Int.add_zero, Int.zero_add]
  have hinv_xu : mul m (mul m (inv m u) (inv m (xGen m))) (mul m (xGen m) u) = one m := by
    rw [mul_assoc m hodd (inv m u) (inv m (xGen m)),
        ← mul_assoc m hodd (inv m (xGen m)) (xGen m) u,
        mul_left_inv m hodd (xGen m), one_mul m,
        mul_left_inv m hodd u]
  have hcomm2 : comm m u (xGen m) = mkElem m (-1) 0 0 0 := by
    have h := congrArg (mul m (mul m (inv m u) (inv m (xGen m)))) hprod2
    rw [← mul_assoc m hodd _ (mul m (xGen m) u), hinv_xu, one_mul m] at h
    exact h.symm
  change comm m u (xGen m) ≠ one m
  rw [hcomm2]
  intro heq
  have ha := congrArg Elem.a heq
  change (-1 : Int) % (m : Int) = 0 at ha
  rw [hm1] at ha
  omega

/-- Auxiliary sum `∑_{j=0}^{k-1} triI (j * t)` for the closed-form power formula. -/
public def sumTri (t : Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumTri t k + triI ((k : Int) * t)

public theorem twelve_mul_sumTri (t : Int) (k : Nat) :
    12 * sumTri t k =
      t * t * ((k : Int) * ((k : Int) - 1) * (2 * (k : Int) - 1)) -
      3 * t * ((k : Int) * ((k : Int) - 1)) := by
  induction k with
  | zero => simp [sumTri]
  | succ k ih =>
    rw [sumTri, Int.mul_add, ih]
    have htri := two_mul_triI ((k : Int) * t)
    have h12 : 12 * triI ((k : Int) * t) = 6 * ((k : Int) * t * ((k : Int) * t - 1)) := by omega
    rw [h12]
    let K : Int := (k : Int)
    have hK1 : ((k + 1 : Nat) : Int) = K + 1 := by omega
    rw [hK1]
    have e1 : (K + 1) * (K + 1 - 1) * (2 * (K + 1) - 1) - K * (K - 1) * (2 * K - 1) = 6 * (K * K) := by
      have s1 : K + 1 - 1 = K := by omega
      have s2 : 2 * (K + 1) - 1 = 2 * K + 1 := by omega
      rw [s1, s2]
      have a1 : K * K * (2 * K) = 2 * (K * K * K) := by
        rw [Int.mul_comm (K * K) (2 * K), Int.mul_assoc, Int.mul_comm K (K * K)]
      have a2 : K * (2 * K) = 2 * (K * K) := by
        rw [Int.mul_comm K (2 * K), Int.mul_assoc]
      have p1 : (K + 1) * K * (2 * K + 1) = 2 * (K * K * K) + 3 * (K * K) + K := by
        rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one, a1, a2]
        omega
      have p2 : K * (K - 1) * (2 * K - 1) = 2 * (K * K * K) - 3 * (K * K) + K := by
        have hkm : K * (K - 1) = K * K - K := by rw [Int.mul_sub, Int.mul_one]
        rw [hkm, Int.mul_sub, Int.mul_one, Int.sub_mul, a1, a2]
        omega
      omega
    have e2 : (K + 1) * (K + 1 - 1) - K * (K - 1) = 2 * K := by
      have s1 : K + 1 - 1 = K := by omega
      rw [s1, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
      omega
    have e3 : 6 * (K * t * (K * t - 1)) = t * t * (6 * (K * K)) - 3 * t * (2 * K) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_sub]
      have q1 : 6 * (K * t * (K * t)) = t * t * (6 * (K * K)) := by ac_rfl
      have q2 : 6 * (K * t) = 3 * t * (2 * K) := by
        have a1 : 3 * t * (2 * K) = (3 * 2) * (K * t) := by ac_rfl
        exact a1.symm
      omega
    have f1 : t * t * ((K + 1) * (K + 1 - 1) * (2 * (K + 1) - 1)) -
        t * t * (K * (K - 1) * (2 * K - 1)) = t * t * (6 * (K * K)) := by
      rw [← Int.mul_sub, e1]
    have f2 : 3 * t * ((K + 1) * (K + 1 - 1)) - 3 * t * (K * (K - 1)) = 3 * t * (2 * K) := by
      rw [← Int.mul_sub, e2]
    change t * t * (K * (K - 1) * (2 * K - 1)) - 3 * t * (K * (K - 1)) + 6 * (K * t * (K * t - 1)) =
      t * t * ((K + 1) * (K + 1 - 1) * (2 * (K + 1) - 1)) - 3 * t * ((K + 1) * (K + 1 - 1))
    omega

/-- Exact closed-form coordinates of `g^k` modulo `m`. -/
public theorem gpow_coords (m : Nat) (hodd : m % 2 = 1) (g : Elem m) (k : Nat) :
    gpow m g k = mkElem m
      ((k : Int) * g.a + triI (k : Int) * g.t * g.b + sumTri g.t k * g.c)
      ((k : Int) * g.b + triI (k : Int) * g.t * g.c)
      ((k : Int) * g.c)
      ((k : Int) * g.t) := by
  induction k with
  | zero =>
    apply Elem.ext <;> (change (0 : Int) = _ % (m : Int); simp [triI, sumTri, Int.zero_emod])
  | succ k ih =>
    rw [gpow, ih]
    let K : Int := (k : Int)
    have hK1 : ((k + 1 : Nat) : Int) = K + 1 := by omega
    have htriK1 : triI (K + 1) = triI K + K := by
      have := triI_add K 1
      have h1 : triI 1 = 0 := by decide
      omega
    have hrefl : ∀ u : Int, (m : Int) ∣ (u - u) := fun u => ⟨0, by omega⟩
    apply Elem.ext
    · change ((K * g.a + triI K * g.t * g.b + sumTri g.t k * g.c) % (m : Int) + g.a +
        (K * g.t) % (m : Int) * g.b + triI ((K * g.t) % (m : Int)) * g.c) % (m : Int) =
        (((k + 1 : Nat) : Int) * g.a + triI ((k + 1 : Nat) : Int) * g.t * g.b +
        sumTri g.t (k + 1) * g.c) % (m : Int)
      apply emod_eq_of_dvd
      have hsum := dvd_add_congr
        (dvd_add_congr (dvd_add_congr (dvd_mod_sub m (K * g.a + triI K * g.t * g.b + sumTri g.t k * g.c)) (hrefl g.a))
          (dvd_mul_congr (dvd_mod_sub m (K * g.t)) (hrefl g.b)))
        (dvd_mul_congr (dvd_triI_mod m hodd (K * g.t)) (hrefl g.c))
      have heq : (K * g.a + triI K * g.t * g.b + sumTri g.t k * g.c) + g.a +
          (K * g.t) * g.b + triI (K * g.t) * g.c =
          (K + 1) * g.a + triI (K + 1) * g.t * g.b + (sumTri g.t k + triI (K * g.t)) * g.c := by
        rw [htriK1, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.add_mul]
        omega
      rw [sumTri, hK1]
      change (m : Int) ∣ (((K * g.a + triI K * g.t * g.b + sumTri g.t k * g.c) % (m : Int) + g.a +
        (K * g.t) % (m : Int) * g.b + triI ((K * g.t) % (m : Int)) * g.c) -
        ((K + 1) * g.a + triI (K + 1) * g.t * g.b + (sumTri g.t k + triI (K * g.t)) * g.c))
      obtain ⟨q, hq⟩ := hsum
      refine ⟨q, ?_⟩; omega
    · change ((K * g.b + triI K * g.t * g.c) % (m : Int) + g.b +
        (K * g.t) % (m : Int) * g.c) % (m : Int) =
        (((k + 1 : Nat) : Int) * g.b + triI ((k + 1 : Nat) : Int) * g.t * g.c) % (m : Int)
      apply emod_eq_of_dvd
      have hsum := dvd_add_congr (dvd_add_congr (dvd_mod_sub m (K * g.b + triI K * g.t * g.c)) (hrefl g.b))
        (dvd_mul_congr (dvd_mod_sub m (K * g.t)) (hrefl g.c))
      have heq : (K * g.b + triI K * g.t * g.c) + g.b + (K * g.t) * g.c =
          (K + 1) * g.b + triI (K + 1) * g.t * g.c := by
        rw [htriK1, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul]
        omega
      rw [hK1]
      obtain ⟨q, hq⟩ := hsum
      refine ⟨q, ?_⟩; omega
    · change ((K * g.c) % (m : Int) + g.c) % (m : Int) = (((k + 1 : Nat) : Int) * g.c) % (m : Int)
      apply emod_eq_of_dvd
      rw [hK1, Int.add_mul, Int.one_mul]
      exact dvd_add_congr (dvd_mod_sub m (K * g.c)) (hrefl g.c)
    · change ((K * g.t) % (m : Int) + g.t) % (m : Int) = (((k + 1 : Nat) : Int) * g.t) % (m : Int)
      apply emod_eq_of_dvd
      rw [hK1, Int.add_mul, Int.one_mul]
      exact dvd_add_congr (dvd_mod_sub m (K * g.t)) (hrefl g.t)

/-- Exact exponent `m`: for every odd `m` with `3 ∤ m` (in particular every `m ≥ 5` with
`gcd(m, 6) = 1`), every `g ∈ G(m)` satisfies `g^m = 1`. -/
public theorem gpow_exp (m : Nat) (hodd : m % 2 = 1) (h3 : m % 3 ≠ 0) (g : Elem m) :
    gpow m g m = one m := by
  rw [gpow_coords m hodd g m]
  have htri_m : (m : Int) ∣ triI (m : Int) := by
    apply dvd_of_dvd_two_mul m hodd
    rw [two_mul_triI]
    exact ⟨(m : Int) - 1, rfl⟩
  have hsum_m : (m : Int) ∣ sumTri g.t m := by
    have h12 := twelve_mul_sumTri g.t m
    let M : Int := (m : Int)
    let t : Int := g.t
    have hfac : t * t * (M * (M - 1) * (2 * M - 1)) - 3 * t * (M * (M - 1)) =
        M * ((M - 1) * (t * (t * (2 * M - 1) - 3))) := by
      have e1 : t * (t * (2 * M - 1) - 3) = t * t * (2 * M - 1) - 3 * t := by
        rw [Int.mul_sub, Int.mul_assoc, Int.mul_comm t 3]
      have p1 : M * ((M - 1) * (t * t * (2 * M - 1))) = t * t * (M * (M - 1) * (2 * M - 1)) := by ac_rfl
      have p2 : M * ((M - 1) * (3 * t)) = 3 * t * (M * (M - 1)) := by ac_rfl
      rw [e1, Int.mul_sub (M - 1), Int.mul_sub M ((M - 1) * (t * t * (2 * M - 1))), p1, p2]
    change 12 * sumTri g.t m = t * t * (M * (M - 1) * (2 * M - 1)) - 3 * t * (M * (M - 1)) at h12
    rw [hfac] at h12
    let W : Int := (M - 1) * (t * (t * (2 * M - 1) - 3))
    have hW4 : W % 4 = 0 := by
      have hM1_2 : (M - 1) % 2 = 0 := by omega
      have ht2 : (t * (t * (2 * M - 1) - 3)) % 2 = 0 := by
        rw [Int.mul_emod, Int.sub_emod]
        have htm : (t * (2 * M - 1)) % 2 = t % 2 := by
          rw [Int.mul_emod]
          have : (2 * M - 1) % 2 = 1 := by omega
          rw [this]; simp
        rw [htm]
        have hcase : t % 2 = 0 ∨ t % 2 = 1 := by omega
        rcases hcase with h | h <;> simp [h]
      have ha : 2 * ((M - 1) / 2) = M - 1 := by
        have := Int.mul_ediv_add_emod (M - 1) 2; omega
      have hb : 2 * ((t * (t * (2 * M - 1) - 3)) / 2) = t * (t * (2 * M - 1) - 3) := by
        have := Int.mul_ediv_add_emod (t * (t * (2 * M - 1) - 3)) 2; omega
      let a := (M - 1) / 2
      let b := (t * (t * (2 * M - 1) - 3)) / 2
      have hW_eq : W = 4 * (a * b) := by
        change (M - 1) * (t * (t * (2 * M - 1) - 3)) = 4 * (a * b)
        rw [← ha, ← hb]
        show (2 * a) * (2 * b) = 4 * (a * b)
        have : (2 * a) * (2 * b) = (2 * 2) * (a * b) := by ac_rfl
        exact this
      rw [hW_eq]; omega
    have hW3 : W % 3 = 0 := by
      have hM3 : M % 3 = 1 ∨ M % 3 = 2 := by omega
      rcases hM3 with h1 | h2
      · have : (M - 1) % 3 = 0 := by omega
        change ((M - 1) * (t * (t * (2 * M - 1) - 3))) % 3 = 0
        rw [Int.mul_emod, this]; simp
      · have h2m1 : (2 * M - 1) % 3 = 0 := by omega
        have hpart : (t * (2 * M - 1) - 3) % 3 = 0 := by
          rw [Int.sub_emod, Int.mul_emod, h2m1]; simp
        change ((M - 1) * (t * (t * (2 * M - 1) - 3))) % 3 = 0
        rw [Int.mul_emod, Int.mul_emod t, hpart]; simp
    have hW12 : W % 12 = 0 := by omega
    refine ⟨W / 12, ?_⟩
    have hWdiv : 12 * (W / 12) = W := by
      have := Int.mul_ediv_add_emod W 12; omega
    have h12' : 12 * sumTri g.t m = 12 * ((m : Int) * (W / 12)) := by
      change 12 * sumTri g.t m = (m : Int) * W at h12
      calc 12 * sumTri g.t m = (m : Int) * W := h12
        _ = (m : Int) * (12 * (W / 12)) := congrArg ((m : Int) * ·) hWdiv.symm
        _ = 12 * ((m : Int) * (W / 12)) := by ac_rfl
    omega
  apply Elem.ext
  · change ((m : Int) * g.a + triI (m : Int) * g.t * g.b + sumTri g.t m * g.c) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q1, hq1⟩ := htri_m
    obtain ⟨q2, hq2⟩ := hsum_m
    refine ⟨g.a + q1 * g.t * g.b + q2 * g.c, ?_⟩
    rw [hq1, hq2, Int.mul_add, Int.mul_add]
    have e1 : (m : Int) * q1 * g.t * g.b = (m : Int) * (q1 * g.t * g.b) := by ac_rfl
    have e2 : (m : Int) * q2 * g.c = (m : Int) * (q2 * g.c) := by ac_rfl
    omega
  · change ((m : Int) * g.b + triI (m : Int) * g.t * g.c) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    obtain ⟨q1, hq1⟩ := htri_m
    refine ⟨g.b + q1 * g.t * g.c, ?_⟩
    rw [hq1, Int.mul_add]
    have e1 : (m : Int) * q1 * g.t * g.c = (m : Int) * (q1 * g.t * g.c) := by ac_rfl
    omega
  · change ((m : Int) * g.c) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    exact ⟨g.c, by omega⟩
  · change ((m : Int) * g.t) % (m : Int) = 0
    rw [← Int.zero_emod (m : Int)]
    apply emod_eq_of_dvd
    exact ⟨g.t, by omega⟩

end Step3Baer
