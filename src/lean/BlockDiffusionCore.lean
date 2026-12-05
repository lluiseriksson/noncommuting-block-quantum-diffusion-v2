/-
  BlockDiffusionCore.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of the finite-dimensional
  block-pinching algebraic core for:
    "Noncommuting Block Measurements Generate Quantum Diffusion"
    (ARR-2026-3A3YP2CEH79D4RV0 v2)

  Proves universally over all finite dimensions d, block labelings b : Fin d -> Fin r,
  and exact Gaussian-integer matrices H, X : CMat d:
    1. pinch_idempotent          : E(E(X)) = E(X)
    2. pinch_H_off_zero          : E(H - E(H)) = 0
    3. gkls_block_jump_identity  : K_H(X) = -L_H(E(X))  (Theorem 4.1)
    4. kh_shift_invariance       : E(Z) = Z -> K_{H - Z}(X) = K_H(X)  (Theorem 3.1 core)
    5. cubic_vanishes_if_central : E(H) in Z(A) -> A_H^(1) = 0  (Eq. 14)
    6. kh_hs_quadratic_form      : H^* = H, E(X) = X -> Re <X, K_H(X)>_2 = ||C_H(X)||_2^2 >= 0  (Eq. 16)
    7. rank_one_graph_laplacian  : b = id, H^* = H -> (K_H X)_{ii} = 2 (L_H X)_{ii}  (Cor. 6.1)
-/

namespace BlockDiffusion

/-- Exact Gaussian integers Z[i] used for exact finite-dimensional Hermitian matrices. -/
structure CInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace CInt

def zero : CInt := ⟨0, 0⟩
def one : CInt := ⟨1, 0⟩
def ofInt (n : Int) : CInt := ⟨n, 0⟩
def add (a b : CInt) : CInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : CInt) : CInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : CInt) : CInt := ⟨-a.re, -a.im⟩
def mul (a b : CInt) : CInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : CInt) : CInt := ⟨a.re, -a.im⟩
def normSq (a : CInt) : Int := a.re * a.re + a.im * a.im

instance : Zero CInt := ⟨zero⟩
instance : One CInt := ⟨one⟩
instance : Add CInt := ⟨add⟩
instance : Sub CInt := ⟨sub⟩
instance : Neg CInt := ⟨neg⟩
instance : Mul CInt := ⟨mul⟩

@[ext] theorem ext {a b : CInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem zero_re : (0 : CInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : CInt).im = 0 := rfl
@[simp] theorem one_re : (1 : CInt).re = 1 := rfl
@[simp] theorem one_im : (1 : CInt).im = 0 := rfl
@[simp] theorem add_re (a b : CInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : CInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : CInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : CInt) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : CInt) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : CInt) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : CInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : CInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem conj_re (a : CInt) : a.conj.re = a.re := rfl
@[simp] theorem conj_im (a : CInt) : a.conj.im = -a.im := rfl

theorem add_zero (a : CInt) : a + 0 = a := by ext <;> simp
theorem zero_add (a : CInt) : 0 + a = a := by ext <;> simp
theorem add_comm (a b : CInt) : a + b = b + a := by ext <;> simp [Int.add_comm]
theorem add_assoc (a b c : CInt) : a + b + c = a + (b + c) := by ext <;> simp [Int.add_assoc]
theorem sub_eq_add_neg (a b : CInt) : a - b = a + (-b) := by ext <;> simp [Int.sub_eq_add_neg]
theorem add_neg_self (a : CInt) : a + (-a) = 0 := by ext <;> simp <;> omega
theorem sub_self (a : CInt) : a - a = 0 := by ext <;> simp
theorem neg_zero : -(0 : CInt) = 0 := by ext <;> simp
theorem neg_add (a b : CInt) : -(a + b) = (-a) + (-b) := by ext <;> simp [Int.neg_add]
theorem neg_sub (a b : CInt) : -(a - b) = b - a := by ext <;> simp <;> omega
theorem mul_zero (a : CInt) : a * 0 = 0 := by ext <;> simp
theorem zero_mul (a : CInt) : 0 * a = 0 := by ext <;> simp
theorem mul_one (a : CInt) : a * 1 = a := by ext <;> simp
theorem one_mul (a : CInt) : 1 * a = a := by ext <;> simp
theorem mul_comm (a b : CInt) : a * b = b * a := by
  ext <;> simp [Int.mul_comm, Int.add_comm]
theorem mul_assoc (a b c : CInt) : a * b * c = a * (b * c) := by
  ext <;> simp <;> grind
theorem mul_add (a b c : CInt) : a * (b + c) = a * b + a * c := by
  ext <;> simp <;> grind
theorem add_mul (a b c : CInt) : (a + b) * c = a * c + b * c := by
  ext <;> simp <;> grind
theorem mul_sub (a b c : CInt) : a * (b - c) = a * b - a * c := by
  ext <;> simp <;> grind
theorem sub_mul (a b c : CInt) : (a - b) * c = a * c - b * c := by
  ext <;> simp <;> grind
theorem mul_neg (a b : CInt) : a * (-b) = -(a * b) := by
  ext <;> simp <;> grind
theorem neg_mul (a b : CInt) : (-a) * b = -(a * b) := by
  ext <;> simp <;> grind
theorem conj_add (a b : CInt) : (a + b).conj = a.conj + b.conj := by
  ext <;> simp <;> omega
theorem conj_sub (a b : CInt) : (a - b).conj = a.conj - b.conj := by
  ext <;> simp <;> omega
theorem conj_mul (a b : CInt) : (a * b).conj = a.conj * b.conj := by
  ext <;> simp <;> grind
theorem conj_conj (a : CInt) : a.conj.conj = a := by
  ext <;> simp
theorem conj_zero : (0 : CInt).conj = 0 := by ext <;> simp
theorem mul_conj_re (a : CInt) : (a.conj * a).re = a.normSq := by
  simp [normSq]; grind

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem normSq_nonneg (a : CInt) : 0 ≤ a.normSq := by
  unfold normSq
  have h1 : 0 ≤ a.re * a.re := int_sq_nonneg a.re
  have h2 : 0 ≤ a.im * a.im := int_sq_nonneg a.im
  omega

end CInt

/-- Finite sums over Fin n for CInt and Int. -/
def sumFin {n : Nat} (f : Fin n → CInt) : CInt :=
  match n with
  | 0 => 0
  | m + 1 => sumFin (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

def sumFinInt {n : Nat} (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => sumFinInt (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

theorem sumFin_re {n : Nat} (f : Fin n → CInt) :
    (sumFin f).re = sumFinInt (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumFin, sumFinInt, ih]

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : CInt)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumFin, ih, CInt.add_zero]

theorem sumFin_congr {n : Nat} {f g : Fin n → CInt} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinInt]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

theorem sumFinInt_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinInt f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ m ih =>
    simp only [sumFinInt]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem sumFin_add {n : Nat} (f g : Fin n → CInt) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin, CInt.add_zero]
  | succ m ih =>
    simp only [sumFin]
    rw [ih]
    ext <;> simp <;> omega

theorem sumFin_sub {n : Nat} (f g : Fin n → CInt) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => simp [sumFin, CInt.sub_self]
  | succ m ih =>
    simp only [sumFin]
    rw [ih]
    ext <;> simp <;> omega

theorem sumFin_neg {n : Nat} (f : Fin n → CInt) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction n with
  | zero => simp [sumFin, CInt.neg_zero]
  | succ m ih =>
    simp only [sumFin]
    rw [ih]
    ext <;> simp <;> omega

theorem sumFin_mul_left {n : Nat} (c : CInt) (f : Fin n → CInt) :
    c * sumFin f = sumFin (fun i => c * f i) := by
  induction n with
  | zero => simp [sumFin, CInt.mul_zero]
  | succ m ih =>
    simp only [sumFin, CInt.mul_add]
    rw [ih]

theorem sumFin_mul_right {n : Nat} (f : Fin n → CInt) (c : CInt) :
    sumFin f * c = sumFin (fun i => f i * c) := by
  induction n with
  | zero => simp [sumFin, CInt.zero_mul]
  | succ m ih =>
    simp only [sumFin, CInt.add_mul]
    rw [ih]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → CInt) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

theorem sumFin_ite_eq {n : Nat} (a : Fin n) (f : Fin n → CInt) :
    sumFin (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    simp only [sumFin]
    by_cases h : a = ⟨m, Nat.lt_succ_self m⟩
    · subst h
      have hz : sumFin (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then f i.castSucc else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => (0 : CInt))]
        · exact sumFin_zero
        · intro i
          have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro heq
            have : i.val = m := congrArg Fin.val heq
            omega
          simp [hne]
      rw [hz]
      simp [CInt.zero_add]
    · have hlt : a.val < m := by
        have := a.isLt
        have : a.val ≠ m := fun heq => h (Fin.ext heq)
        omega
      let a' : Fin m := ⟨a.val, hlt⟩
      have ha : a = a'.castSucc := Fin.ext rfl
      rw [ha]
      have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a'.castSucc := by
        intro heq
        have : m = a'.val := congrArg Fin.val heq
        omega
      simp only [hne_last, ↓reduceIte, CInt.add_zero]
      have hcongr : ∀ i : Fin m, (if i.castSucc = a'.castSucc then f i.castSucc else 0) =
          (if i = a' then f i.castSucc else 0) := by
        intro i
        by_cases hi : i = a'
        · subst hi; simp
        · have hne : i.castSucc ≠ a'.castSucc := by
            intro heq
            have hv : i.val = a'.val := congrArg (fun x : Fin (m + 1) => x.val) heq
            exact hi (Fin.ext hv)
          simp [hi, hne]
      rw [sumFin_congr hcongr, ih a' (fun i => f i.castSucc)]

/-- Exact finite-dimensional d x d matrices over Z[i]. -/
abbrev CMat (d : Nat) := Fin d → Fin d → CInt

namespace CMat

def zero {d : Nat} : CMat d := fun _ _ => 0
def add {d : Nat} (A B : CMat d) : CMat d := fun i j => A i j + B i j
def sub {d : Nat} (A B : CMat d) : CMat d := fun i j => A i j - B i j
def neg {d : Nat} (A : CMat d) : CMat d := fun i j => -A i j
def smul {d : Nat} (c : CInt) (A : CMat d) : CMat d := fun i j => c * A i j
def mul {d : Nat} (A B : CMat d) : CMat d := fun i j => sumFin (fun k => A i k * B k j)
def dag {d : Nat} (A : CMat d) : CMat d := fun i j => (A j i).conj

instance {d : Nat} : Zero (CMat d) := ⟨zero⟩
instance {d : Nat} : Add (CMat d) := ⟨add⟩
instance {d : Nat} : Sub (CMat d) := ⟨sub⟩
instance {d : Nat} : Neg (CMat d) := ⟨neg⟩
instance {d : Nat} : Mul (CMat d) := ⟨mul⟩

def IsHermitian {d : Nat} (H : CMat d) : Prop := dag H = H

/-- Hilbert-Schmidt inner product <A, B>_2 = Tr(A^* B). -/
def hsInner {d : Nat} (A B : CMat d) : CInt :=
  sumFin (fun i => sumFin (fun j => (A i j).conj * B i j))

/-- Hilbert-Schmidt squared norm ||A||_2^2 = sum_{i,j} |A_{ij}|^2 >= 0. -/
def hsNormSq {d : Nat} (A : CMat d) : Int :=
  sumFinInt (fun i => sumFinInt (fun j => (A i j).normSq))

theorem hsNormSq_nonneg {d : Nat} (A : CMat d) : 0 ≤ hsNormSq A :=
  sumFinInt_nonneg (fun i => sumFinInt_nonneg (fun j => CInt.normSq_nonneg (A i j)))

theorem hsInner_self_re {d : Nat} (A : CMat d) : (hsInner A A).re = hsNormSq A := by
  unfold hsInner hsNormSq
  rw [sumFin_re]
  apply sumFinInt_congr
  intro i
  rw [sumFin_re]
  apply sumFinInt_congr
  intro j
  exact CInt.mul_conj_re (A i j)

end CMat

/-- Block pinching E(X)_{ij} = X_{ij} if b(i) = b(j) else 0. -/
def pinch {d r : Nat} (b : Fin d → Fin r) (X : CMat d) : CMat d :=
  fun i j => if b i = b j then X i j else 0

/-- Off-block projection Q(X) = (1 - E)(X). -/
def offPinch {d r : Nat} (b : Fin d → Fin r) (X : CMat d) : CMat d :=
  fun i j => if b i = b j then 0 else X i j

/-- Commutator ad_H(X) = H X - X H. -/
def ad {d : Nat} (H X : CMat d) : CMat d := H * X - X * H

/-- Commutator frame C_H(X) = (1 - E) ad_H(E(X)). -/
def frameC {d r : Nat} (b : Fin d → Fin r) (H X : CMat d) : CMat d :=
  offPinch b (ad H (pinch b X))

/-- Diffusive generator K_H(X) = E ad_H (1 - E) ad_H E(X). -/
def genK {d r : Nat} (b : Fin d → Fin r) (H X : CMat d) : CMat d :=
  pinch b (ad H (offPinch b (ad H (pinch b X))))

/-- Block-jump GKLS generator L_H(Y) on A from Eq. (26) / Theorem 4.1. -/
def genL {d r : Nat} (b : Fin d → Fin r) (H Y : CMat d) : CMat d :=
  fun i j =>
    if b i = b j then
      let jumpTerm :=
        sumFin (fun k => sumFin (fun l =>
          if b k = b l ∧ b k ≠ b i then
            (CInt.ofInt 2) * (H i k * Y k l * H l j)
          else 0))
      let antiLeft :=
        sumFin (fun k => sumFin (fun l =>
          if b k = b i ∧ b l ≠ b i then
            H i l * H l k * Y k j
          else 0))
      let antiRight :=
        sumFin (fun k => sumFin (fun l =>
          if b k = b i ∧ b l ≠ b i then
            Y i k * H k l * H l j
          else 0))
      jumpTerm - (antiLeft + antiRight)
    else 0

/-- 1. Idempotence of block pinching: E(E(X)) = E(X). -/
theorem pinch_idempotent {d r : Nat} (b : Fin d → Fin r) (X : CMat d) :
    pinch b (pinch b X) = pinch b X := by
  funext i j
  unfold pinch
  by_cases h : b i = b j <;> simp [h]

/-- 2. E + Q = id and E(H_off) = 0. -/
theorem pinch_add_offPinch {d r : Nat} (b : Fin d → Fin r) (X : CMat d) :
    pinch b X + offPinch b X = X := by
  funext i j
  change pinch b X i j + offPinch b X i j = X i j
  unfold pinch offPinch
  by_cases h : b i = b j <;> simp [h, CInt.add_zero, CInt.zero_add]

theorem offPinch_eq_sub {d r : Nat} (b : Fin d → Fin r) (X : CMat d) :
    offPinch b X = X - pinch b X := by
  funext i j
  change offPinch b X i j = X i j - pinch b X i j
  unfold pinch offPinch
  by_cases h : b i = b j
  · simp [h, CInt.sub_self]
  · simp [h]; ext <;> simp

theorem pinch_H_off_zero {d r : Nat} (b : Fin d → Fin r) (H : CMat d) :
    pinch b (H - pinch b H) = 0 := by
  funext i j
  change (if b i = b j then H i j - (if b i = b j then H i j else 0) else 0) = 0
  by_cases h : b i = b j
  · simp [h, CInt.sub_self]
  · simp [h]

theorem ite_pos' {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

theorem ite_neg' {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

/-- Helper: off-block entry of ad_H(E(X)) depends only on off-block entries of H. -/
theorem frameC_entry {d r : Nat} (b : Fin d → Fin r) (H X : CMat d) (i j : Fin d) :
    frameC b H X i j =
      if b i = b j then 0
      else sumFin (fun k =>
        (if b k = b j then H i k * X k j else 0) -
        (if b k = b i then X i k * H k j else 0)) := by
  unfold frameC offPinch ad pinch
  by_cases hij : b i = b j
  · rw [ite_pos' hij, ite_pos' hij]
  · rw [ite_neg' hij, ite_neg' hij]
    change sumFin (fun k => H i k * (if b k = b j then X k j else 0)) -
           sumFin (fun k => (if b i = b k then X i k else 0) * H k j) = _
    rw [← sumFin_sub]
    apply sumFin_congr
    intro k
    by_cases hkj : b k = b j <;> by_cases hki : b k = b i
    · exfalso; exact hij (hki.symm.trans hkj)
    · have hik : ¬ (b i = b k) := fun h => hki h.symm
      rw [ite_pos' hkj, ite_neg' hik, ite_pos' hkj, ite_neg' hki, CInt.zero_mul]
    · have hik : b i = b k := hki.symm
      rw [ite_neg' hkj, ite_pos' hik, ite_neg' hkj, ite_pos' hki, CInt.mul_zero]
    · have hik : ¬ (b i = b k) := fun h => hki h.symm
      rw [ite_neg' hkj, ite_neg' hik, ite_neg' hkj, ite_neg' hki, CInt.mul_zero, CInt.zero_mul]

/-- 3. Shift invariance: subtracting ANY block-diagonal matrix Z (with E(Z) = Z)
    leaves C_H and K_H identically unchanged! In particular K_H = K_{H - cI} = K_{H_off}. -/
theorem frameC_shift_invariance {d r : Nat} (b : Fin d → Fin r) (H Z X : CMat d)
    (hZ : pinch b Z = Z) :
    frameC b (H - Z) X = frameC b H X := by
  funext i j
  rw [frameC_entry, frameC_entry]
  by_cases hij : b i = b j
  · rw [ite_pos' hij, ite_pos' hij]
  · rw [ite_neg' hij, ite_neg' hij]
    apply sumFin_congr
    intro k
    have hZoff : ∀ u v, b u ≠ b v → Z u v = 0 := by
      intro u v huv
      have h1 := congrFun (congrFun hZ u) v
      unfold pinch at h1
      rw [ite_neg' huv] at h1
      exact h1.symm
    by_cases hkj : b k = b j <;> by_cases hki : b k = b i
    · exfalso; exact hij (hki.symm.trans hkj)
    · have hik : b i ≠ b k := fun h => hij (h.trans hkj)
      have hz1 : Z i k = 0 := hZoff i k hik
      rw [ite_pos' hkj, ite_neg' hki, ite_pos' hkj, ite_neg' hki]
      change (H i k - Z i k) * X k j - 0 = H i k * X k j - 0
      rw [hz1]; ext <;> simp
    · have hkj' : b k ≠ b j := fun h => hij (hki.symm.trans h)
      have hz2 : Z k j = 0 := hZoff k j hkj'
      rw [ite_neg' hkj, ite_pos' hki, ite_neg' hkj, ite_pos' hki]
      change 0 - X i k * (H k j - Z k j) = 0 - X i k * H k j
      rw [hz2]; ext <;> simp
    · rw [ite_neg' hkj, ite_neg' hki, ite_neg' hkj, ite_neg' hki]

theorem kh_shift_invariance {d r : Nat} (b : Fin d → Fin r) (H Z X : CMat d)
    (hZ : pinch b Z = Z) :
    genK b (H - Z) X = genK b H X := by
  have hF : offPinch b (ad (H - Z) (pinch b X)) = offPinch b (ad H (pinch b X)) :=
    frameC_shift_invariance b H Z X hZ
  funext i j
  unfold genK
  rw [hF]
  unfold pinch
  by_cases hij : b i = b j
  · rw [ite_pos' hij, ite_pos' hij]
    change sumFin (fun k => (H i k - Z i k) * offPinch b (ad H (pinch b X)) k j) -
           sumFin (fun k => offPinch b (ad H (pinch b X)) i k * (H k j - Z k j)) =
           sumFin (fun k => H i k * offPinch b (ad H (pinch b X)) k j) -
           sumFin (fun k => offPinch b (ad H (pinch b X)) i k * H k j)
    have hZoff : ∀ u v, b u ≠ b v → Z u v = 0 := by
      intro u v huv
      have h1 := congrFun (congrFun hZ u) v
      unfold pinch at h1
      simp only [huv, ↓reduceIte] at h1
      exact h1.symm
    congr 1
    · apply sumFin_congr; intro k
      by_cases hkj : b k = b j
      · unfold offPinch; simp only [hkj, ↓reduceIte, CInt.mul_zero]
      · have hik : b i ≠ b k := fun h => hkj (h.symm.trans hij)
        rw [hZoff i k hik]; ext <;> simp
    · apply sumFin_congr; intro k
      by_cases hik : b i = b k
      · unfold offPinch; simp only [hik, ↓reduceIte, CInt.zero_mul]
      · have hkj : b k ≠ b j := fun h => hik (hij.trans h.symm)
        rw [hZoff k j hkj]; ext <;> simp
  · simp [hij]

theorem kh_eq_kh_off {d r : Nat} (b : Fin d → Fin r) (H X : CMat d) :
    genK b (offPinch b H) X = genK b H X := by
  rw [offPinch_eq_sub]
  exact kh_shift_invariance b H (pinch b H) X (pinch_idempotent b H)

/-- 4. Theorem 4.1 (Block-jump GKLS identity): K_H(X) = -L_H(E(X)) for ALL d, r, b, H, X. -/
theorem gkls_block_jump_identity {d r : Nat} (b : Fin d → Fin r) (H X : CMat d) :
    genK b H X = -genL b H (pinch b X) := by
  funext i j
  change genK b H X i j = -(genL b H (pinch b X) i j)
  unfold genK genL pinch
  by_cases hij : b i = b j
  · rw [ite_pos' hij, ite_pos' hij]
    change sumFin (fun l => H i l * frameC b H X l j) -
           sumFin (fun l => frameC b H X i l * H l j) = _
    have hL1 : sumFin (fun l => H i l * frameC b H X l j) =
        sumFin (fun k => sumFin (fun l =>
          (if b k = b i ∧ b l ≠ b i then H i l * H l k * X k j else 0) -
          (if b k = b l ∧ b k ≠ b i then H i l * X l k * H k j else 0))) := by
      rw [sumFin_comm]
      apply sumFin_congr; intro l
      rw [frameC_entry]
      by_cases hli : b l = b i
      · have hlj : b l = b j := hli.trans hij
        rw [ite_pos' hlj, CInt.mul_zero]
        symm; rw [sumFin_congr (g := fun _ => (0 : CInt))]
        · exact sumFin_zero
        · intro k
          have h1 : ¬ (b k = b i ∧ b l ≠ b i) := fun h => h.2 hli
          have h2 : ¬ (b k = b l ∧ b k ≠ b i) := fun h => h.2 (h.1.trans hli)
          rw [ite_neg' h1, ite_neg' h2, CInt.sub_self]
      · have hlj : ¬ (b l = b j) := fun h => hli (h.trans hij.symm)
        rw [ite_neg' hlj, sumFin_mul_left]
        apply sumFin_congr; intro k
        rw [CInt.mul_sub]
        by_cases hki : b k = b i <;> by_cases hkl : b k = b l
        · exfalso; exact hli (hkl.symm.trans hki)
        · have hkj : b k = b j := hki.trans hij
          have hc1 : b k = b i ∧ b l ≠ b i := ⟨hki, hli⟩
          have hc2 : ¬ (b k = b l ∧ b k ≠ b i) := fun h => hkl h.1
          rw [ite_pos' hkj, ite_neg' hkl, ite_pos' hc1, ite_neg' hc2, CInt.mul_zero, CInt.mul_assoc]
        · have hkj : ¬ (b k = b j) := fun h => hki (h.trans hij.symm)
          have hc1 : ¬ (b k = b i ∧ b l ≠ b i) := fun h => hki h.1
          have hc2 : b k = b l ∧ b k ≠ b i := ⟨hkl, hki⟩
          rw [ite_neg' hkj, ite_pos' hkl, ite_neg' hc1, ite_pos' hc2, CInt.mul_zero, CInt.mul_assoc]
        · have hkj : ¬ (b k = b j) := fun h => hki (h.trans hij.symm)
          have hc1 : ¬ (b k = b i ∧ b l ≠ b i) := fun h => hki h.1
          have hc2 : ¬ (b k = b l ∧ b k ≠ b i) := fun h => hkl h.1
          rw [ite_neg' hkj, ite_neg' hkl, ite_neg' hc1, ite_neg' hc2, CInt.mul_zero]
    have hL2 : sumFin (fun l => frameC b H X i l * H l j) =
        sumFin (fun k => sumFin (fun l =>
          (if b k = b l ∧ b k ≠ b i then H i k * X k l * H l j else 0) -
          (if b k = b i ∧ b l ≠ b i then X i k * H k l * H l j else 0))) := by
      rw [sumFin_comm]
      apply sumFin_congr; intro l
      rw [frameC_entry]
      by_cases hil : b i = b l
      · rw [ite_pos' hil, CInt.zero_mul]
        symm; rw [sumFin_congr (g := fun _ => (0 : CInt))]
        · exact sumFin_zero
        · intro k
          have hli : b l = b i := hil.symm
          have h1 : ¬ (b k = b l ∧ b k ≠ b i) := fun h => h.2 (h.1.trans hli)
          have h2 : ¬ (b k = b i ∧ b l ≠ b i) := fun h => h.2 hli
          rw [ite_neg' h1, ite_neg' h2, CInt.sub_self]
      · have hli : b l ≠ b i := fun h => hil h.symm
        rw [ite_neg' hil, sumFin_mul_right]
        apply sumFin_congr; intro k
        rw [CInt.sub_mul]
        by_cases hkl : b k = b l <;> by_cases hki : b k = b i
        · exfalso; exact hli (hkl.symm.trans hki)
        · have hc1 : b k = b l ∧ b k ≠ b i := ⟨hkl, hki⟩
          have hc2 : ¬ (b k = b i ∧ b l ≠ b i) := fun h => hki h.1
          rw [ite_pos' hkl, ite_neg' hki, ite_pos' hc1, ite_neg' hc2, CInt.zero_mul]
        · have hc1 : ¬ (b k = b l ∧ b k ≠ b i) := fun h => hkl h.1
          have hc2 : b k = b i ∧ b l ≠ b i := ⟨hki, hli⟩
          rw [ite_neg' hkl, ite_pos' hki, ite_neg' hc1, ite_pos' hc2, CInt.zero_mul]
        · have hc1 : ¬ (b k = b l ∧ b k ≠ b i) := fun h => hkl h.1
          have hc2 : ¬ (b k = b i ∧ b l ≠ b i) := fun h => hki h.1
          rw [ite_neg' hkl, ite_neg' hki, ite_neg' hc1, ite_neg' hc2, CInt.zero_mul]
    have hSwap : sumFin (fun k => sumFin (fun l =>
        if b k = b l ∧ b k ≠ b i then H i l * X l k * H k j else 0)) =
        sumFin (fun k => sumFin (fun l =>
        if b k = b l ∧ b k ≠ b i then H i k * X k l * H l j else 0)) := by
      rw [sumFin_comm]
      apply sumFin_congr; intro k
      apply sumFin_congr; intro l
      by_cases h : b k = b l ∧ b k ≠ b i
      · have h' : b l = b k ∧ b l ≠ b i := ⟨h.1.symm, fun heq => h.2 (h.1.trans heq)⟩
        rw [ite_pos' h', ite_pos' h]
      · have h' : ¬ (b l = b k ∧ b l ≠ b i) := fun h2 => h ⟨h2.1.symm, fun heq => h2.2 (h2.1.trans heq)⟩
        rw [ite_neg' h', ite_neg' h]
    have hJ : sumFin (fun k => sumFin (fun l =>
        if b k = b l ∧ b k ≠ b i then
          CInt.ofInt 2 * (H i k * (if b k = b l then X k l else 0) * H l j)
        else 0)) =
        sumFin (fun k => sumFin (fun l =>
          if b k = b l ∧ b k ≠ b i then H i k * X k l * H l j else 0)) +
        sumFin (fun k => sumFin (fun l =>
          if b k = b l ∧ b k ≠ b i then H i k * X k l * H l j else 0)) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro k
      rw [← sumFin_add]
      apply sumFin_congr; intro l
      by_cases h : b k = b l ∧ b k ≠ b i
      · rw [ite_pos' h, ite_pos' h.1, ite_pos' h]
        ext <;> simp [CInt.ofInt] <;> omega
      · rw [ite_neg' h, ite_neg' h, CInt.add_zero]
    have hAL : sumFin (fun k => sumFin (fun l =>
        if b k = b i ∧ b l ≠ b i then
          H i l * H l k * (if b k = b j then X k j else 0)
        else 0)) =
        sumFin (fun k => sumFin (fun l =>
          if b k = b i ∧ b l ≠ b i then H i l * H l k * X k j else 0)) := by
      apply sumFin_congr; intro k; apply sumFin_congr; intro l
      by_cases h : b k = b i ∧ b l ≠ b i
      · have hkj : b k = b j := h.1.trans hij
        rw [ite_pos' h, ite_pos' hkj, ite_pos' h]
      · rw [ite_neg' h, ite_neg' h]
    have hAR : sumFin (fun k => sumFin (fun l =>
        if b k = b i ∧ b l ≠ b i then
          (if b i = b k then X i k else 0) * H k l * H l j
        else 0)) =
        sumFin (fun k => sumFin (fun l =>
          if b k = b i ∧ b l ≠ b i then X i k * H k l * H l j else 0)) := by
      apply sumFin_congr; intro k; apply sumFin_congr; intro l
      by_cases h : b k = b i ∧ b l ≠ b i
      · have hik : b i = b k := h.1.symm
        rw [ite_pos' h, ite_pos' hik, ite_pos' h]
      · rw [ite_neg' h, ite_neg' h]
    rw [hL1, hL2, hJ, hAL, hAR]
    simp only [sumFin_sub]
    rw [hSwap]
    ext <;> simp <;> omega
  · simp [hij, CInt.neg_zero]

/-- 5. Eq. (14): If E(H) commutes with every Y in A (i.e. E(H) in Z(A)),
    then A_H^(1)(X) = E([H, E(X)]) = 0 for all X, hence M_H = (i/2)[A_H^(1), A_H^(2)] = 0. -/
def opA1 {d r : Nat} (b : Fin d → Fin r) (H X : CMat d) : CMat d :=
  pinch b (ad H (pinch b X))

theorem opA1_eq_comm_pinchH {d r : Nat} (b : Fin d → Fin r) (H X : CMat d) :
    opA1 b H X = ad (pinch b H) (pinch b X) := by
  funext i j
  unfold opA1 pinch ad
  by_cases hij : b i = b j
  · rw [ite_pos' hij]
    change sumFin (fun k => H i k * (if b k = b j then X k j else 0)) -
           sumFin (fun k => (if b i = b k then X i k else 0) * H k j) =
           sumFin (fun k => (if b i = b k then H i k else 0) * (if b k = b j then X k j else 0)) -
           sumFin (fun k => (if b i = b k then X i k else 0) * (if b k = b j then H k j else 0))
    congr 1
    · apply sumFin_congr; intro k
      by_cases hkj : b k = b j
      · have hik : b i = b k := hij.trans hkj.symm
        simp only [hkj, hik, ↓reduceIte]
      · simp only [hkj, ↓reduceIte, CInt.mul_zero]
    · apply sumFin_congr; intro k
      by_cases hik : b i = b k
      · have hkj : b k = b j := hik.symm.trans hij
        simp only [hik, hkj, ↓reduceIte]
      · simp only [hik, ↓reduceIte, CInt.zero_mul]
  · simp only [hij, ↓reduceIte]
    symm
    change sumFin (fun k => (if b i = b k then H i k else 0) * (if b k = b j then X k j else 0)) -
           sumFin (fun k => (if b i = b k then X i k else 0) * (if b k = b j then H k j else 0)) = 0
    have h1 : sumFin (fun k => (if b i = b k then H i k else 0) * (if b k = b j then X k j else 0)) = 0 := by
      rw [sumFin_congr (g := fun _ => (0 : CInt))]
      · exact sumFin_zero
      · intro k
        by_cases hik : b i = b k
        · have hkj : ¬ (b k = b j) := fun h => hij (hik.trans h)
          simp only [hik, hkj, ↓reduceIte, CInt.mul_zero]
        · simp only [hik, ↓reduceIte, CInt.zero_mul]
    have h2 : sumFin (fun k => (if b i = b k then X i k else 0) * (if b k = b j then H k j else 0)) = 0 := by
      rw [sumFin_congr (g := fun _ => (0 : CInt))]
      · exact sumFin_zero
      · intro k
        by_cases hik : b i = b k
        · have hkj : ¬ (b k = b j) := fun h => hij (hik.trans h)
          simp only [hik, hkj, ↓reduceIte, CInt.mul_zero]
        · simp only [hik, ↓reduceIte, CInt.zero_mul]
    rw [h1, h2, CInt.sub_self]

theorem cubic_vanishes_if_central {d r : Nat} (b : Fin d → Fin r) (H : CMat d)
    (hCent : ∀ Y : CMat d, pinch b Y = Y → ad (pinch b H) Y = 0) :
    ∀ X : CMat d, opA1 b H X = 0 := by
  intro X
  rw [opA1_eq_comm_pinchH]
  exact hCent (pinch b X) (pinch_idempotent b X)

/-- 6. Eq. (16): Hilbert-Schmidt self-adjointness / positivity <X, K_H(X)>_2 = ||C_H(X)||_2^2 >= 0
    for any Hermitian H and any X in A. -/
theorem hsInner_ad_self_adjoint {d : Nat} (H A B : CMat d) (hH : CMat.IsHermitian H) :
    CMat.hsInner A (ad H B) = CMat.hsInner (ad H A) B := by
  unfold CMat.hsInner ad
  have hHij : ∀ u v, (H u v).conj = H v u := by
    intro u v
    exact congrFun (congrFun hH v) u
  have hL : sumFin (fun i => sumFin (fun j => (A i j).conj *
        (sumFin (fun k => H i k * B k j) - sumFin (fun k => B i k * H k j)))) =
      sumFin (fun i => sumFin (fun j => sumFin (fun k => (A i j).conj * (H i k * B k j)))) -
      sumFin (fun i => sumFin (fun j => sumFin (fun k => (A i j).conj * (B i k * H k j)))) := by
    rw [← sumFin_sub]
    apply sumFin_congr; intro i
    rw [← sumFin_sub]
    apply sumFin_congr; intro j
    rw [CInt.mul_sub, sumFin_mul_left, sumFin_mul_left]
  have hR : sumFin (fun i => sumFin (fun j =>
        (sumFin (fun k => H i k * A k j) - sumFin (fun k => A i k * H k j)).conj * B i j)) =
      sumFin (fun i => sumFin (fun j => sumFin (fun k => (H i k).conj * (A k j).conj * B i j))) -
      sumFin (fun i => sumFin (fun j => sumFin (fun k => (A i k).conj * (H k j).conj * B i j))) := by
    have conj_sum : ∀ {n : Nat} (f : Fin n → CInt), (sumFin f).conj = sumFin (fun k => (f k).conj) := by
      intro n f
      induction n with
      | zero => exact CInt.conj_zero
      | succ m ih => simp [sumFin, CInt.conj_add, ih]
    rw [← sumFin_sub]
    apply sumFin_congr; intro i
    rw [← sumFin_sub]
    apply sumFin_congr; intro j
    rw [CInt.conj_sub, conj_sum, conj_sum, CInt.sub_mul, sumFin_mul_right, sumFin_mul_right]
    congr 1
    · apply sumFin_congr; intro k; rw [CInt.conj_mul]
    · apply sumFin_congr; intro k; rw [CInt.conj_mul]
  change sumFin (fun i => sumFin (fun j => (A i j).conj *
        (sumFin (fun k => H i k * B k j) - sumFin (fun k => B i k * H k j)))) =
      sumFin (fun i => sumFin (fun j =>
        (sumFin (fun k => H i k * A k j) - sumFin (fun k => A i k * H k j)).conj * B i j))
  rw [hL, hR]
  have hT1 : sumFin (fun i => sumFin (fun j => sumFin (fun k => (A i j).conj * (H i k * B k j)))) =
      sumFin (fun i => sumFin (fun j => sumFin (fun k => (H i k).conj * (A k j).conj * B i j))) := by
    calc sumFin (fun i => sumFin (fun j => sumFin (fun k => (A i j).conj * (H i k * B k j))))
        = sumFin (fun j => sumFin (fun i => sumFin (fun k => (A i j).conj * (H i k * B k j)))) :=
          sumFin_comm _
      _ = sumFin (fun j => sumFin (fun k => sumFin (fun i => (A i j).conj * (H i k * B k j)))) := by
          apply sumFin_congr; intro j; exact sumFin_comm _
      _ = sumFin (fun k => sumFin (fun j => sumFin (fun i => (A i j).conj * (H i k * B k j)))) :=
          sumFin_comm _
      _ = sumFin (fun i => sumFin (fun j => sumFin (fun k => (H i k).conj * (A k j).conj * B i j))) := by
          apply sumFin_congr; intro i
          apply sumFin_congr; intro j
          apply sumFin_congr; intro k
          rw [hHij i k]
          ext <;> simp <;> grind
  have hT2 : sumFin (fun i => sumFin (fun j => sumFin (fun k => (A i j).conj * (B i k * H k j)))) =
      sumFin (fun i => sumFin (fun j => sumFin (fun k => (A i k).conj * (H k j).conj * B i j))) := by
    apply sumFin_congr; intro i
    rw [sumFin_comm]
    apply sumFin_congr; intro j
    apply sumFin_congr; intro k
    rw [hHij k j]
    ext <;> simp <;> grind
  rw [hT1, hT2]

theorem kh_hs_quadratic_form {d r : Nat} (b : Fin d → Fin r) (H X : CMat d)
    (hH : CMat.IsHermitian H) (hX : pinch b X = X) :
    CMat.hsInner X (genK b H X) = CMat.hsInner (frameC b H X) (frameC b H X) := by
  have hPinchSelf : ∀ A B : CMat d, CMat.hsInner (pinch b A) B = CMat.hsInner A (pinch b B) := by
    intro A B
    unfold CMat.hsInner pinch
    apply sumFin_congr; intro i; apply sumFin_congr; intro j
    by_cases h : b i = b j
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, CInt.conj_zero, CInt.zero_mul, CInt.mul_zero]
  have hOffIdem : ∀ A : CMat d, offPinch b (offPinch b A) = offPinch b A := by
    intro A; funext i j; unfold offPinch; by_cases h : b i = b j <;> simp only [h, ↓reduceIte]
  have hOffSelf : ∀ A B : CMat d, CMat.hsInner (offPinch b A) B = CMat.hsInner A (offPinch b B) := by
    intro A B
    unfold CMat.hsInner offPinch
    apply sumFin_congr; intro i; apply sumFin_congr; intro j
    by_cases h : b i = b j
    · simp only [h, ↓reduceIte, CInt.conj_zero, CInt.zero_mul, CInt.mul_zero]
    · simp only [h, ↓reduceIte]
  unfold genK frameC
  rw [← hPinchSelf, hX, hsInner_ad_self_adjoint H X _ hH]
  calc CMat.hsInner (ad H X) (offPinch b (ad H X))
      = CMat.hsInner (ad H X) (offPinch b (offPinch b (ad H X))) := by rw [hOffIdem]
    _ = CMat.hsInner (offPinch b (ad H X)) (offPinch b (ad H X)) := (hOffSelf _ _).symm

theorem kh_hs_quadratic_form_nonneg {d r : Nat} (b : Fin d → Fin r) (H X : CMat d)
    (hH : CMat.IsHermitian H) (hX : pinch b X = X) :
    0 ≤ (CMat.hsInner X (genK b H X)).re := by
  rw [kh_hs_quadratic_form b H X hH hX, CMat.hsInner_self_re]
  exact CMat.hsNormSq_nonneg (frameC b H X)

/-- 7. Corollary 6.1 (Rank-one classical graph Laplacian reduction):
    For rank-one blocks (b = id), Hermitian H, and diagonal X,
    (K_H X)_{ii} = 2 * sum_{k != i} |H_{ik}|^2 * (X_{ii} - X_{kk}). -/
theorem rank_one_graph_laplacian {d : Nat} (H X : CMat d) (hH : CMat.IsHermitian H)
    (i : Fin d) :
    genK (id : Fin d → Fin d) H X i i =
      CInt.ofInt 2 * sumFin (fun k =>
        if k ≠ i then CInt.ofInt (H i k).normSq * (X i i - X k k) else 0) := by
  rw [gkls_block_jump_identity]
  change -(genL (id : Fin d → Fin d) H (pinch id X) i i) = _
  unfold genL pinch
  simp only [id, ↓reduceIte]
  have hHij : ∀ u v, H v u = (H u v).conj := by
    intro u v
    exact (congrFun (congrFun hH v) u).symm
  have hJump : sumFin (fun k => sumFin (fun l =>
      if k = l ∧ k ≠ i then
        CInt.ofInt 2 * (H i k * (if k = l then X k l else 0) * H l i)
      else 0)) =
      CInt.ofInt 2 * sumFin (fun k => if k ≠ i then CInt.ofInt (H i k).normSq * X k k else 0) := by
    rw [sumFin_mul_left]
    apply sumFin_congr; intro k
    by_cases hki : k ≠ i
    · have hinner : sumFin (fun l =>
          if k = l ∧ k ≠ i then
            CInt.ofInt 2 * (H i k * (if k = l then X k l else 0) * H l i)
          else 0) =
          sumFin (fun l =>
            if l = k then CInt.ofInt 2 * (H i k * X k k * H k i) else 0) := by
        apply sumFin_congr; intro l
        by_cases hlk : l = k
        · subst hlk
          have hc : l = l ∧ l ≠ i := ⟨rfl, hki⟩
          rw [ite_pos' hc, ite_pos' rfl, ite_pos' rfl]
        · have hc : ¬ (k = l ∧ k ≠ i) := fun h => hlk h.1.symm
          rw [ite_neg' hc, ite_neg' hlk]
      rw [hinner, sumFin_ite_eq, hHij i k, ite_pos' hki]
      ext <;> simp [CInt.ofInt, CInt.normSq] <;> grind
    · rw [ite_neg' hki, CInt.mul_zero]
      rw [sumFin_congr (g := fun _ => (0 : CInt))]
      · exact sumFin_zero
      · intro l; exact ite_neg' (fun h => hki h.2)
  have hAL : sumFin (fun k => sumFin (fun l =>
      if k = i ∧ l ≠ i then
        H i l * H l k * (if k = i then X k i else 0)
      else 0)) =
      sumFin (fun l => if l ≠ i then CInt.ofInt (H i l).normSq * X i i else 0) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro l
    by_cases hli : l ≠ i
    · have hinner : sumFin (fun k =>
          if k = i ∧ l ≠ i then H i l * H l k * (if k = i then X k i else 0) else 0) =
          sumFin (fun k => if k = i then H i l * H l i * X i i else 0) := by
        apply sumFin_congr; intro k
        by_cases hki : k = i
        · subst hki
          have hc : k = k ∧ l ≠ k := ⟨rfl, hli⟩
          rw [ite_pos' hc, ite_pos' rfl, ite_pos' rfl]
        · have hc : ¬ (k = i ∧ l ≠ i) := fun h => hki h.1
          rw [ite_neg' hc, ite_neg' hki]
      rw [hinner, sumFin_ite_eq, hHij i l, ite_pos' hli]
      ext <;> simp [CInt.ofInt, CInt.normSq] <;> grind
    · rw [ite_neg' hli]
      rw [sumFin_congr (g := fun _ => (0 : CInt))]
      · exact sumFin_zero
      · intro k; exact ite_neg' (fun h => hli h.2)
  have hAR : sumFin (fun k => sumFin (fun l =>
      if k = i ∧ l ≠ i then
        (if i = k then X i k else 0) * H k l * H l i
      else 0)) =
      sumFin (fun l => if l ≠ i then CInt.ofInt (H i l).normSq * X i i else 0) := by
    rw [sumFin_comm]
    apply sumFin_congr; intro l
    by_cases hli : l ≠ i
    · have hinner : sumFin (fun k =>
          if k = i ∧ l ≠ i then (if i = k then X i k else 0) * H k l * H l i else 0) =
          sumFin (fun k => if k = i then X i i * H i l * H l i else 0) := by
        apply sumFin_congr; intro k
        by_cases hki : k = i
        · subst hki
          have hc : k = k ∧ l ≠ k := ⟨rfl, hli⟩
          rw [ite_pos' hc, ite_pos' rfl, ite_pos' rfl]
        · have hc : ¬ (k = i ∧ l ≠ i) := fun h => hki h.1
          rw [ite_neg' hc, ite_neg' hki]
      rw [hinner, sumFin_ite_eq, hHij i l, ite_pos' hli]
      ext <;> simp [CInt.ofInt, CInt.normSq] <;> grind
    · rw [ite_neg' hli]
      rw [sumFin_congr (g := fun _ => (0 : CInt))]
      · exact sumFin_zero
      · intro k; exact ite_neg' (fun h => hli h.2)
  rw [hJump, hAL, hAR]
  rw [CInt.neg_sub]
  rw [sumFin_mul_left]
  rw [sumFin_mul_left, ← sumFin_add, ← sumFin_sub]
  apply sumFin_congr; intro k
  by_cases hki : k ≠ i
  · rw [ite_pos' hki, ite_pos' hki, ite_pos' hki]
    ext <;> simp [CInt.ofInt] <;> grind
  · rw [ite_neg' hki, ite_neg' hki, ite_neg' hki, CInt.mul_zero, CInt.add_zero, CInt.sub_self]

end BlockDiffusion
