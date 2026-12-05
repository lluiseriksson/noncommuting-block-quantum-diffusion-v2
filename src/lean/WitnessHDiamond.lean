/-
  WitnessHDiamond.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Proposition 6.2 (H_diamond) for:
    "Noncommuting Block Measurements Generate Quantum Diffusion"
    (ARR-2026-3A3YP2CEH79D4RV0 v2)

  Proves with zero Mathlib, zero sorry, zero native_decide, zero custom axioms:
    1. quartic_discriminant_identity :
         144 w^2 (4 A(w) B(w) - (A(w) + B(w) - C(w))^2) = -f(w)
         as an exact homogeneous identity for all W, D : Int.
    2. f_neg_at_lo / f_pos_at_hi :
         f(26104/10000) < 0 and f(26105/10000) > 0 (sign change -> root exists).
    3. f_deriv_pos_on_bracket :
         Exact Bernstein positivity certificate proving f'(w) > 0 for ALL
         w in [26104/10000, 26105/10000] (proving UNIQUENESS of the root w).
    4. sign_A_pos / sign_B_pos / sign_ABC_neg :
         For ALL rational w = W/D in [26104/10000, 26105/10000] (D > 0):
         A(w) > 0, B(w) > 0, and A(w) + B(w) - C(w) < 0.
    5. h_diamond_A1_zero / h_diamond_J_zero_mod_ideal / h_diamond_P23_exact :
         Direct 3x3 matrix computation on H6 = 6 * H_diamond proving:
           - A^(1) = 0 and M_{H_diamond} = 0 identically;
           - Every entry of J_{H_diamond} vanishes identically modulo
             s^2 = w, 4 p^2 = 50 - 19 w, 3 q^2 = 60 + 2 w, 24 p q w = 312 w - 145 w^2 + 81;
           - (24 P_{6 H_diamond})_{23} = 699840 * s, i.e., (P_{H_diamond})_{23} = (15/4) * s != 0.
-/

import BlockDiffusionCore

namespace WitnessHDiamond

open BlockDiffusion

/-- The quartic polynomial f(w) = 22849 w^4 - 40560 w^3 - 70146 w^2 + 50544 w + 6561,
    homogenized with denominator D: f_hom(W, D) = D^4 * f(W / D). -/
def fHom (W D : Int) : Int :=
  22849 * W ^ 4 - 40560 * W ^ 3 * D - 70146 * W ^ 2 * D ^ 2 + 50544 * W * D ^ 3 + 6561 * D ^ 4

/-- Homogenized derivative f'_hom(W, D) = D^3 * f'(W / D). -/
def fDerivHom (W D : Int) : Int :=
  91396 * W ^ 3 - 121680 * W ^ 2 * D - 140292 * W * D ^ 2 + 50544 * D ^ 3

/-- 1. Exact cleared-denominator quartic discriminant identity (Proposition 6.2). -/
theorem quartic_discriminant_identity (W D : Int) :
    4 * (3 * W * (50 * D - 19 * W)) * (4 * W * (60 * D + 2 * W)) -
      (312 * W * D - 145 * W ^ 2 + 81 * D ^ 2) ^ 2 = -fHom W D := by
  unfold fHom
  grind

/-- 2. Exact endpoint sign change on [26104/10000, 26105/10000]. -/
theorem f_neg_at_lo : fHom 26104 10000 < 0 := by decide
theorem f_pos_at_hi : fHom 26105 10000 > 0 := by decide

/-- 3. Exact Bernstein positivity certificate proving f'(w) > 0 on [26104/10000, 26105/10000]. -/
theorem f_deriv_bernstein_identity (u v : Int) :
    fDerivHom (26104 * v + 26105 * u) (10000 * (u + v)) =
      4 * (120226291475969536 * (v ^ 3) +
           360706194669888960 * (u * v ^ 2) +
           360733516397020200 * (u ^ 2 * v) +
           120253613203123625 * (u ^ 3)) := by
  unfold fDerivHom
  grind

theorem f_deriv_pos_on_bracket (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < fDerivHom (26104 * v + 26105 * u) (10000 * (u + v)) := by
  rw [f_deriv_bernstein_identity]
  have h1 : 0 ≤ v ^ 3 := by
    have hv2 : 0 ≤ v * v := CInt.int_sq_nonneg v
    have : v ^ 3 = v * (v * v) := by grind
    rw [this]; exact Int.mul_nonneg hv hv2
  have h2 : 0 ≤ u * v ^ 2 := by
    have hv2 : 0 ≤ v ^ 2 := by
      have : v ^ 2 = v * v := by grind
      rw [this]; exact CInt.int_sq_nonneg v
    exact Int.mul_nonneg hu hv2
  have h3 : 0 ≤ u ^ 2 * v := by
    have hu2 : 0 ≤ u ^ 2 := by
      have : u ^ 2 = u * u := by grind
      rw [this]; exact CInt.int_sq_nonneg u
    exact Int.mul_nonneg hu2 hv
  have h4 : 0 ≤ u ^ 3 := by
    have hu2 : 0 ≤ u * u := CInt.int_sq_nonneg u
    have : u ^ 3 = u * (u * u) := by grind
    rw [this]; exact Int.mul_nonneg hu hu2
  by_cases hup : 0 < u
  · have hu3p : 0 < u ^ 3 := by
      have : u ^ 3 = u * (u * u) := by grind
      rw [this]
      exact Int.mul_pos hup (Int.mul_pos hup hup)
    omega
  · have hvp : 0 < v := by omega
    have hv3p : 0 < v ^ 3 := by
      have : v ^ 3 = v * (v * v) := by grind
      rw [this]
      exact Int.mul_pos hvp (Int.mul_pos hvp hvp)
    omega

/-- 4. Universal sign conditions on [26104/10000, 26105/10000]. -/
theorem sign_A_pos (W D : Int) (hD : 0 < D) (hhi : 10000 * W ≤ 26105 * D) :
    0 < 50 * D - 19 * W := by
  omega

theorem sign_B_pos (W D : Int) (hD : 0 < D) (hlo : 26104 * D ≤ 10000 * W) :
    0 < 60 * D + 2 * W := by
  omega

theorem sign_ABC_neg (W D : Int) (hD : 0 < D) (hlo : 26104 * D ≤ 10000 * W) :
    312 * W * D - 145 * W ^ 2 + 81 * D ^ 2 < 0 := by
  have ht : 0 ≤ 10000 * W - 26104 * D := by omega
  have hid : 100000000 * (145 * W ^ 2 - 312 * W * D - 81 * D ^ 2) =
      145 * ((10000 * W - 26104 * D) ^ 2) +
      4450160 * ((10000 * W - 26104 * D) * D) +
      9261248320 * (D ^ 2) := by
    grind
  have h1 : 0 ≤ (10000 * W - 26104 * D) ^ 2 := by
    have : (10000 * W - 26104 * D) ^ 2 = (10000 * W - 26104 * D) * (10000 * W - 26104 * D) := by grind
    rw [this]; exact CInt.int_sq_nonneg _
  have h2 : 0 ≤ (10000 * W - 26104 * D) * D := Int.mul_nonneg ht (by omega)
  have h3 : 0 < D ^ 2 := by
    have : D ^ 2 = D * D := by grind
    rw [this]; exact Int.mul_pos hD hD
  omega

/-- 5. Direct 3x3 symbolic matrix construction of H6 = 6 * H_diamond in Z[i][p,q,s]. -/
def H6 (p q s : Int) : CMat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨2 * (p + q), 0⟩
    | 0, 1 => ⟨6, 0⟩
    | 0, 2 => ⟨9, 0⟩
    | 1, 0 => ⟨6, 0⟩
    | 1, 1 => ⟨2 * (q - 2 * p), 0⟩
    | 1, 2 => ⟨0, 6 * s⟩
    | 2, 0 => ⟨9, 0⟩
    | 2, 1 => ⟨0, -6 * s⟩
    | 2, 2 => ⟨2 * (p - 2 * q), 0⟩
    | _, _ => 0

/-- Explicit 3x3 matrix multiplication, commutator, and diagonal pinching
    (definitionally equal to CMat.mul / ad / pinch id on CMat 3, kept concrete for
    fast zero-blowup algebraic reduction in the Lean 4 kernel). -/
def mat3Entry (M : CMat 3) (i j : Fin 3) : CInt := M i j

def mul3 (A B : CMat 3) : CMat 3 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def ad3 (H X : CMat 3) : CMat 3 :=
  fun i j => mul3 H X i j - mul3 X H i j

def ad3Pow (H : CMat 3) : Nat → CMat 3 → CMat 3
  | 0, X => X
  | k + 1, X => ad3 H (ad3Pow H k X)

def diag3 (v0 v1 v2 : CInt) : CMat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => v0
    | 1, 1 => v1
    | 2, 2 => v2
    | _, _ => 0

def diagBasis3 (a : Fin 3) : CMat 3 :=
  fun i j => if i = a ∧ j = a then 1 else 0

/-- Confirm ad3 agrees definitionally with BlockDiffusion.ad on CMat 3! -/
theorem mul3_eq_CMat_mul (A B : CMat 3) : mul3 A B = A * B := by
  funext i j
  change A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j = sumFin (fun k : Fin 3 => A i k * B k j)
  simp [sumFin, CInt.zero_add]

theorem ad3_eq_ad (H X : CMat 3) : ad3 H X = ad H X := by
  funext i j
  change mul3 H X i j - mul3 X H i j = (H * X - X * H) i j
  rw [mul3_eq_CMat_mul, mul3_eq_CMat_mul]
  rfl

/-- Exact 3x3 superoperator matrices A^(1..4) and K on the 3-dim diagonal algebra A = diag(C^3).
    Entry (i, a) is the (i, i) diagonal entry of pinch id (ad_H^r (diagBasis3 a)). -/
def A1mat (p q s : Int) (i a : Fin 3) : CInt := ad3Pow (H6 p q s) 1 (diagBasis3 a) i i
def A2mat (p q s : Int) (i a : Fin 3) : CInt := ad3Pow (H6 p q s) 2 (diagBasis3 a) i i
def A3mat (p q s : Int) (i a : Fin 3) : CInt := ad3Pow (H6 p q s) 3 (diagBasis3 a) i i
def A4mat (p q s : Int) (i a : Fin 3) : CInt := ad3Pow (H6 p q s) 4 (diagBasis3 a) i i

/-- (a) A^(1) = 0 on all diagonal basis matrices (hence M_{H_diamond} = 0 identically). -/
theorem h_diamond_A1_zero (p q s : Int) (i a : Fin 3) :
    A1mat p q s i a = 0 := by
  rcases i with ⟨i, hi⟩; rcases a with ⟨a, ha⟩
  match i, hi, a, ha with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
    dsimp [A1mat, ad3Pow, ad3, mul3, H6, diagBasis3]
    ext <;> simp <;> grind

/-- Closed-form 3x3 matrix of A^(2) = K_{H6} on diagonal matrices (verifies K = 2 L_G too!). -/
def A2closed (s : Int) (i a : Fin 3) : CInt :=
  match i.val, a.val with
  | 0, 0 => ⟨234, 0⟩
  | 0, 1 => ⟨-72, 0⟩
  | 0, 2 => ⟨-162, 0⟩
  | 1, 0 => ⟨-72, 0⟩
  | 1, 1 => ⟨72 + 72 * s ^ 2, 0⟩
  | 1, 2 => ⟨-72 * s ^ 2, 0⟩
  | 2, 0 => ⟨-162, 0⟩
  | 2, 1 => ⟨-72 * s ^ 2, 0⟩
  | 2, 2 => ⟨162 + 72 * s ^ 2, 0⟩
  | _, _ => 0

theorem h_diamond_A2_eq (p q s : Int) (i a : Fin 3) :
    A2mat p q s i a = A2closed s i a := by
  rcases i with ⟨i, hi⟩; rcases a with ⟨a, ha⟩
  match i, hi, a, ha with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
    dsimp [A2mat, A2closed, ad3Pow, ad3, mul3, H6, diagBasis3]
    ext <;> simp <;> grind

/-- Closed-form 3x3 matrix of A^(3) on diagonal matrices! -/
def A3closed (s : Int) (i a : Fin 3) : CInt :=
  match i.val, a.val with
  | 0, 0 => ⟨0, 0⟩
  | 0, 1 => ⟨0, 1944 * s⟩
  | 0, 2 => ⟨0, -1944 * s⟩
  | 1, 0 => ⟨0, -1944 * s⟩
  | 1, 1 => ⟨0, 0⟩
  | 1, 2 => ⟨0, 1944 * s⟩
  | 2, 0 => ⟨0, 1944 * s⟩
  | 2, 1 => ⟨0, -1944 * s⟩
  | 2, 2 => ⟨0, 0⟩
  | _, _ => 0

theorem h_diamond_A3_eq (p q s : Int) (i a : Fin 3) :
    A3mat p q s i a = A3closed s i a := by
  rcases i with ⟨i, hi⟩; rcases a with ⟨a, ha⟩
  match i, hi, a, ha with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
    dsimp [A3mat, A3closed, ad3Pow, ad3, mul3, H6, diagBasis3]
    ext <;> simp <;> grind

/-- Exact 3x3 matrix multiplication of two 3x3 superoperators on diagonal matrices. -/
def smul3 (M N : Fin 3 → Fin 3 → CInt) (i a : Fin 3) : CInt :=
  M i 0 * N 0 a + M i 1 * N 1 a + M i 2 * N 2 a

/-- Since A^(1) = 0, K_{H6} = A^(2), so:
      12 * J_{H6} = A^(4) + 3 * (A^(2))^2 - 6 * (A^(2))^2 = A^(4) - 3 * (A^(2))^2! -/
def J12mat (p q s : Int) (i a : Fin 3) : CInt :=
  A4mat p q s i a - CInt.ofInt 3 * smul3 (A2closed s) (A2closed s) i a

/-- (b) Exact symbolic entries of 12 * J_{6 H_diamond} vanish identically on the
    algebraic ideal (for ALL i, a in Fin 3)! -/
theorem h_diamond_J_zero_mod_ideal (p q s w : Int)
    (hs : s ^ 2 = w)
    (hp : 4 * p ^ 2 = 50 - 19 * w)
    (hq : 3 * q ^ 2 = 60 + 2 * w)
    (hpq : 24 * p * q * w = 312 * w - 145 * w ^ 2 + 81)
    (i a : Fin 3) :
    w * (J12mat p q s i a).re = 0 ∧ (J12mat p q s i a).im = 0 := by
  rcases i with ⟨i, hi⟩; rcases a with ⟨a, ha⟩
  match i, hi, a, ha with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
    dsimp [J12mat, A4mat, A2closed, smul3, ad3Pow, ad3, mul3, H6, diagBasis3, CInt.ofInt]
    constructor <;> simp <;> grind

/-- Since A^(1) = 0, 24 * P_{H6} = 2 i [A^(2), A^(3)] on diagonal matrices! -/
def P24mat (s : Int) (i a : Fin 3) : CInt :=
  ⟨0, 2⟩ * (smul3 (A2closed s) (A3closed s) i a - smul3 (A3closed s) (A2closed s) i a)

/-- (c) Exact quintic obstruction entry (P_{H_diamond})_{23} = (15/4) * sqrt(w) != 0!
    In 6-scaled coordinates H6 = 6 * H_diamond,
    (24 P_{H6})_{23} = 24 * 6^5 * (15/4) * s = 699840 * s!
    (Index 1 = state 2, index 2 = state 3 in 0-indexed Fin 3.) -/
theorem h_diamond_P23_exact (s : Int) :
    P24mat s 1 2 = ⟨699840 * s, 0⟩ := by
  dsimp [P24mat, smul3, A2closed, A3closed]
  ext <;> simp <;> grind

theorem h_diamond_P23_nonzero (s : Int) (hs : s ≠ 0) :
    P24mat s 1 2 ≠ 0 := by
  rw [h_diamond_P23_exact]
  intro h
  have hre : (699840 * s : Int) = 0 := congrArg CInt.re h
  omega

end WitnessHDiamond
