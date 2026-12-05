/-
  WitnessHStar.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Proposition 7.1 (H_*) for:
    "Noncommuting Block Measurements Generate Quantum Diffusion"
    (ARR-2026-3A3YP2CEH79D4RV0 v2)

  Proves with zero Mathlib, zero sorry, zero native_decide, zero custom axioms:
    1. K_star_matches_genK :
         The explicit 16x16 integer matrix K_star equals the exact superoperator
         K_{H_*} = E ad_{H_*} (1-E) ad_{H_*} E from BlockDiffusionCore on all 16
         matrix-unit basis elements of A = bigoplus_{a=1}^4 M_2(C).
    2. K_star_block_diagonalization :
         Explicit invertible integer basis change (Q16 * P16 = 2 * I_16)
         block-diagonalizes K_star into B8 (+) Bp (+) Bm.
    3. H_star_irreducible :
         For ALL v : Fin 16 -> Int, K_star * v = 0 <-> exists c, v = c * v_I.
         (Proves F_{H_*} = C * I_8 and rank(K_{H_*}) = 15.)
    4. charpoly_Bp_exact / charpoly_Bm_exact / faddeev_leverrier_B8_exact :
         Exact Leibniz 4x4 characteristic polynomials det(xI - Bp) = q2(x) and
         det(xI - Bm) = q1(x), plus exact 8x8 Faddeev-LeVerrier recurrence for B8
         certifying chi_{B8}(x) = x(x - 8) q3(x).
    5. gamma_star_exact_isolation :
         Sign change q2(909/2000) > 0, q2(4547/10000) < 0, PLUS universal
         Bernstein positivity certificates proving q2(x) > 0 on [0, 909/2000],
         q2'(x) < 0 on [909/2000, 4547/10000], and q1(x) > 0, q3(x) > 0 on
         [0, 4547/10000].
-/

import BlockDiffusionCore

namespace WitnessHStar

open BlockDiffusion

/-- Block labeling for H = C^2 (+) C^2 (+) C^2 (+) C^2 (d = 8, r = 4). -/
def blk4 (i : Fin 8) : Fin 4 := ⟨i.val / 2, by omega⟩

/-- Exact 8x8 integer block Hamiltonian H_* of Eq. (35). -/
def H_star_int (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 2 => 1 | 1, 3 => 1 | 0, 4 => 1 | 1, 5 => 2 | 0, 6 => 1 | 1, 7 => 1
  | 2, 0 => 1 | 3, 1 => 1 | 2, 4 => 1 | 3, 5 => 1 | 2, 7 => 1 | 3, 6 => 1
  | 4, 0 => 1 | 5, 1 => 2 | 4, 2 => 1 | 5, 3 => 1
  | 6, 0 => 1 | 7, 1 => 1 | 6, 3 => 1 | 7, 2 => 1
  | _, _ => 0

def H_star : CMat 8 := fun i j => CInt.ofInt (H_star_int i j)

theorem H_star_hermitian : CMat.IsHermitian H_star := by
  funext i j; revert i j; decide

/-- The 16 matrix-unit basis elements of A = bigoplus_{a=0}^3 M_2(C). -/
def basisRow (k : Fin 16) : Fin 8 := ⟨2 * (k.val / 4) + (k.val % 4) / 2, by omega⟩
def basisCol (k : Fin 16) : Fin 8 := ⟨2 * (k.val / 4) + (k.val % 4) % 2, by omega⟩

def basis16 (k : Fin 16) : CMat 8 :=
  fun i j => if i = basisRow k ∧ j = basisCol k then 1 else 0

theorem basis16_in_A (k : Fin 16) : pinch blk4 (basis16 k) = basis16 k := by
  funext i j
  unfold pinch basis16
  by_cases hc : i = basisRow k ∧ j = basisCol k
  · have hb : blk4 i = blk4 j := by
      rcases hc with ⟨rfl, rfl⟩
      unfold blk4 basisRow basisCol
      apply Fin.ext; dsimp; omega
    rw [ite_pos' hb, ite_pos' hc]
  · rw [ite_neg' hc]
    by_cases hb : blk4 i = blk4 j
    · rw [ite_pos' hb]
    · rw [ite_neg' hb]

/-- Explicit sparse 16x16 integer matrix K_star of K_{H_*}|_A. -/
def K_star (i j : Fin 16) : Int :=
  match i.val, j.val with
  |  0,  0 =>  6 |  0,  4 => -2 |  0,  8 => -2 |  0, 12 => -2
  |  1,  1 =>  9 |  1,  5 => -2 |  1,  9 => -4 |  1, 13 => -2
  |  2,  2 =>  9 |  2,  6 => -2 |  2, 10 => -4 |  2, 14 => -2
  |  3,  3 => 12 |  3,  7 => -2 |  3, 11 => -8 |  3, 15 => -2
  |  4,  0 => -2 |  4,  4 =>  6 |  4,  8 => -2 |  4, 15 => -2
  |  5,  1 => -2 |  5,  5 =>  6 |  5,  9 => -2 |  5, 14 => -2
  |  6,  2 => -2 |  6,  6 =>  6 |  6, 10 => -2 |  6, 13 => -2
  |  7,  3 => -2 |  7,  7 =>  6 |  7, 11 => -2 |  7, 12 => -2
  |  8,  0 => -2 |  8,  4 => -2 |  8,  8 =>  4
  |  9,  1 => -4 |  9,  5 => -2 |  9,  9 =>  7
  | 10,  2 => -4 | 10,  6 => -2 | 10, 10 =>  7
  | 11,  3 => -8 | 11,  7 => -2 | 11, 11 => 10
  | 12,  0 => -2 | 12,  7 => -2 | 12, 12 =>  4
  | 13,  1 => -2 | 13,  6 => -2 | 13, 13 =>  4
  | 14,  2 => -2 | 14,  5 => -2 | 14, 14 =>  4
  | 15,  3 => -2 | 15,  4 => -2 | 15, 15 =>  4
  |  _,  _ =>  0

theorem hsInner_basis16 (k : Fin 16) (M : CMat 8) :
    CMat.hsInner (basis16 k) M = M (basisRow k) (basisCol k) := by
  unfold CMat.hsInner basis16
  have h1 : ∀ i : Fin 8,
      sumFin (fun j : Fin 8 => (if i = basisRow k ∧ j = basisCol k then (1 : CInt) else 0).conj * M i j) =
      if i = basisRow k then M i (basisCol k) else 0 := by
    intro i
    by_cases hi : i = basisRow k
    · rw [ite_pos' hi]
      have hcongr : ∀ j : Fin 8,
          (if i = basisRow k ∧ j = basisCol k then (1 : CInt) else 0).conj * M i j =
          if j = basisCol k then M i j else 0 := by
        intro j
        by_cases hj : j = basisCol k
        · rw [ite_pos' ⟨hi, hj⟩, ite_pos' hj]; ext <;> simp
        · rw [ite_neg' (fun h => hj h.2), ite_neg' hj, CInt.conj_zero, CInt.zero_mul]
      rw [sumFin_congr hcongr, sumFin_ite_eq]
    · rw [ite_neg' hi]
      rw [sumFin_congr (g := fun _ => (0 : CInt))]
      · exact sumFin_zero
      · intro j; rw [ite_neg' (fun h => hi h.1), CInt.conj_zero, CInt.zero_mul]
  rw [sumFin_congr h1, sumFin_ite_eq]

/-- Fast collapsed evaluation of genK blk4 H (basis16 c) at (basisRow r, basisCol r)
    derived directly from Theorem 4.1 (gkls_block_jump_identity)! -/
def genK_basis_fast (r c : Fin 16) : Int :=
  let i := basisRow r; let j := basisCol r
  let u := basisRow c; let v := basisCol c
  let antiLeft :=
    if blk4 u = blk4 i ∧ v = j then
      sumFinInt (fun l : Fin 8 => if blk4 l ≠ blk4 i then H_star_int i l * H_star_int l u else 0)
    else 0
  let antiRight :=
    if blk4 v = blk4 i ∧ u = i then
      sumFinInt (fun l : Fin 8 => if blk4 l ≠ blk4 i then H_star_int v l * H_star_int l j else 0)
    else 0
  let jumpTerm :=
    if blk4 u ≠ blk4 i then 2 * (H_star_int i u * H_star_int v j) else 0
  antiLeft + antiRight - jumpTerm

theorem genK_basis16_eq_fast (r c : Fin 16) :
    CMat.hsInner (basis16 r) (genK blk4 H_star (basis16 c)) = CInt.ofInt (genK_basis_fast r c) := by
  rw [hsInner_basis16, gkls_block_jump_identity, basis16_in_A]
  change -(genL blk4 H_star (basis16 c) (basisRow r) (basisCol r)) = CInt.ofInt (genK_basis_fast r c)
  unfold genL basis16 genK_basis_fast
  have hbij : blk4 (basisRow r) = blk4 (basisCol r) := by
    unfold blk4 basisRow basisCol; apply Fin.ext; dsimp; omega
  have hbuv : blk4 (basisRow c) = blk4 (basisCol c) := by
    unfold blk4 basisRow basisCol; apply Fin.ext; dsimp; omega
  rw [ite_pos' hbij]
  have hJump : sumFin (fun k : Fin 8 => sumFin (fun l : Fin 8 =>
      if blk4 k = blk4 l ∧ blk4 k ≠ blk4 (basisRow r) then
        CInt.ofInt 2 * (H_star (basisRow r) k * (if k = basisRow c ∧ l = basisCol c then 1 else 0) * H_star l (basisCol r))
      else 0)) =
      CInt.ofInt (if blk4 (basisRow c) ≠ blk4 (basisRow r) then 2 * (H_star_int (basisRow r) (basisRow c) * H_star_int (basisCol c) (basisCol r)) else 0) := by
    let i := basisRow r; let j := basisCol r; let u := basisRow c; let v := basisCol c
    change sumFin (fun k : Fin 8 => sumFin (fun l : Fin 8 =>
        if blk4 k = blk4 l ∧ blk4 k ≠ blk4 i then
          CInt.ofInt 2 * (H_star i k * (if k = u ∧ l = v then 1 else 0) * H_star l j)
        else 0)) =
        CInt.ofInt (if blk4 u ≠ blk4 i then 2 * (H_star_int i u * H_star_int v j) else 0)
    have h1 : ∀ k : Fin 8, sumFin (fun l : Fin 8 =>
        if blk4 k = blk4 l ∧ blk4 k ≠ blk4 i then
          CInt.ofInt 2 * (H_star i k * (if k = u ∧ l = v then 1 else 0) * H_star l j)
        else 0) =
        if k = u then
          (if blk4 u ≠ blk4 i then CInt.ofInt (2 * (H_star_int i u * H_star_int v j)) else 0)
        else 0 := by
      intro k
      by_cases hku : k = u
      · rw [ite_pos' hku, hku]
        have hinner : ∀ l : Fin 8,
            (if blk4 u = blk4 l ∧ blk4 u ≠ blk4 i then
              CInt.ofInt 2 * (H_star i u * (if u = u ∧ l = v then 1 else 0) * H_star l j)
            else 0) =
            if l = v then (if blk4 u ≠ blk4 i then CInt.ofInt (2 * (H_star_int i u * H_star_int v j)) else 0) else 0 := by
          intro l
          by_cases hlv : l = v
          · rw [ite_pos' hlv, hlv]
            by_cases hki : blk4 u ≠ blk4 i
            · rw [ite_pos' ⟨hbuv, hki⟩, ite_pos' ⟨rfl, rfl⟩, ite_pos' hki]
              ext <;> simp [H_star, CInt.ofInt] <;> grind
            · rw [ite_neg' (fun h => hki h.2), ite_neg' hki]
          · rw [ite_neg' hlv]
            by_cases hc : blk4 u = blk4 l ∧ blk4 u ≠ blk4 i
            · rw [ite_pos' hc, ite_neg' (fun h => hlv h.2), CInt.mul_zero, CInt.zero_mul, CInt.mul_zero]
            · rw [ite_neg' hc]
        rw [sumFin_congr hinner, sumFin_ite_eq]
      · rw [ite_neg' hku]
        rw [sumFin_congr (g := fun _ => (0 : CInt))]
        · exact sumFin_zero
        · intro l
          by_cases hc : blk4 k = blk4 l ∧ blk4 k ≠ blk4 i
          · rw [ite_pos' hc, ite_neg' (fun h => hku h.1), CInt.mul_zero, CInt.zero_mul, CInt.mul_zero]
          · rw [ite_neg' hc]
    rw [sumFin_congr h1, sumFin_ite_eq]
    by_cases h : blk4 u ≠ blk4 i
    · rw [ite_pos' h, ite_pos' h]
    · rw [ite_neg' h, ite_neg' h]; rfl
  have hAL : sumFin (fun k : Fin 8 => sumFin (fun l : Fin 8 =>
      if blk4 k = blk4 (basisRow r) ∧ blk4 l ≠ blk4 (basisRow r) then
        H_star (basisRow r) l * H_star l k * (if k = basisRow c ∧ basisCol r = basisCol c then 1 else 0)
      else 0)) =
      CInt.ofInt (if blk4 (basisRow c) = blk4 (basisRow r) ∧ basisCol c = basisCol r then
        sumFinInt (fun l : Fin 8 => if blk4 l ≠ blk4 (basisRow r) then H_star_int (basisRow r) l * H_star_int l (basisRow c) else 0)
      else 0) := by
    let i := basisRow r; let j := basisCol r; let u := basisRow c; let v := basisCol c
    change sumFin (fun k : Fin 8 => sumFin (fun l : Fin 8 =>
        if blk4 k = blk4 i ∧ blk4 l ≠ blk4 i then
          H_star i l * H_star l k * (if k = u ∧ j = v then 1 else 0)
        else 0)) =
        CInt.ofInt (if blk4 u = blk4 i ∧ v = j then
          sumFinInt (fun l : Fin 8 => if blk4 l ≠ blk4 i then H_star_int i l * H_star_int l u else 0)
        else 0)
    have h1 : ∀ k : Fin 8, sumFin (fun l : Fin 8 =>
        if blk4 k = blk4 i ∧ blk4 l ≠ blk4 i then
          H_star i l * H_star l k * (if k = u ∧ j = v then 1 else 0)
        else 0) =
        if k = u then
          (if blk4 u = blk4 i ∧ v = j then
            sumFin (fun l : Fin 8 => if blk4 l ≠ blk4 i then CInt.ofInt (H_star_int i l * H_star_int l u) else 0)
          else 0)
        else 0 := by
      intro k
      by_cases hku : k = u
      · rw [ite_pos' hku, hku]
        by_cases hcond : blk4 u = blk4 i ∧ v = j
        · rw [ite_pos' hcond]
          apply sumFin_congr; intro l
          by_cases hli : blk4 l ≠ blk4 i
          · rw [ite_pos' ⟨hcond.1, hli⟩, ite_pos' ⟨rfl, hcond.2.symm⟩, ite_pos' hli]
            ext <;> simp [H_star, CInt.ofInt] <;> grind
          · rw [ite_neg' (fun h => hli h.2), ite_neg' hli]
        · rw [ite_neg' hcond]
          rw [sumFin_congr (g := fun _ => (0 : CInt))]
          · exact sumFin_zero
          · intro l
            by_cases hc : blk4 u = blk4 i ∧ blk4 l ≠ blk4 i
            · have hvj : ¬ (u = u ∧ j = v) := fun h => hcond ⟨hc.1, h.2.symm⟩
              rw [ite_pos' hc, ite_neg' hvj, CInt.mul_zero]
            · rw [ite_neg' hc]
      · rw [ite_neg' hku]
        rw [sumFin_congr (g := fun _ => (0 : CInt))]
        · exact sumFin_zero
        · intro l
          by_cases hc : blk4 k = blk4 i ∧ blk4 l ≠ blk4 i
          · rw [ite_pos' hc, ite_neg' (fun h => hku h.1), CInt.mul_zero]
          · rw [ite_neg' hc]
    rw [sumFin_congr h1, sumFin_ite_eq]
    by_cases hcond : blk4 u = blk4 i ∧ v = j
    · rw [ite_pos' hcond, ite_pos' hcond]
      ext
      · rw [sumFin_re]; simp [CInt.ofInt]
        apply sumFinInt_congr; intro l
        by_cases hli : blk4 l = blk4 i <;> simp [hli]
      · simp [CInt.ofInt]
        have him : ∀ {n : Nat} (f : Fin n → CInt), (∀ t, (f t).im = 0) → (sumFin f).im = 0 := by
          intro n f hf; induction n with
          | zero => rfl
          | succ m ih => simp [sumFin, ih (fun t => f t.castSucc) (fun t => hf t.castSucc), hf ⟨m, Nat.lt_succ_self m⟩]
        apply him; intro l
        by_cases hli : blk4 l = blk4 i <;> simp [hli]
    · rw [ite_neg' hcond, ite_neg' hcond]; rfl
  have hAR : sumFin (fun k : Fin 8 => sumFin (fun l : Fin 8 =>
      if blk4 k = blk4 (basisRow r) ∧ blk4 l ≠ blk4 (basisRow r) then
        (if basisRow r = basisRow c ∧ k = basisCol c then 1 else 0) * H_star k l * H_star l (basisCol r)
      else 0)) =
      CInt.ofInt (if blk4 (basisCol c) = blk4 (basisRow r) ∧ basisRow c = basisRow r then
        sumFinInt (fun l : Fin 8 => if blk4 l ≠ blk4 (basisRow r) then H_star_int (basisCol c) l * H_star_int l (basisCol r) else 0)
      else 0) := by
    let i := basisRow r; let j := basisCol r; let u := basisRow c; let v := basisCol c
    change sumFin (fun k : Fin 8 => sumFin (fun l : Fin 8 =>
        if blk4 k = blk4 i ∧ blk4 l ≠ blk4 i then
          (if i = u ∧ k = v then 1 else 0) * H_star k l * H_star l j
        else 0)) =
        CInt.ofInt (if blk4 v = blk4 i ∧ u = i then
          sumFinInt (fun l : Fin 8 => if blk4 l ≠ blk4 i then H_star_int v l * H_star_int l j else 0)
        else 0)
    have h1 : ∀ k : Fin 8, sumFin (fun l : Fin 8 =>
        if blk4 k = blk4 i ∧ blk4 l ≠ blk4 i then
          (if i = u ∧ k = v then 1 else 0) * H_star k l * H_star l j
        else 0) =
        if k = v then
          (if blk4 v = blk4 i ∧ u = i then
            sumFin (fun l : Fin 8 => if blk4 l ≠ blk4 i then CInt.ofInt (H_star_int v l * H_star_int l j) else 0)
          else 0)
        else 0 := by
      intro k
      by_cases hkv : k = v
      · rw [ite_pos' hkv, hkv]
        by_cases hcond : blk4 v = blk4 i ∧ u = i
        · rw [ite_pos' hcond]
          apply sumFin_congr; intro l
          by_cases hli : blk4 l ≠ blk4 i
          · rw [ite_pos' ⟨hcond.1, hli⟩, ite_pos' ⟨hcond.2.symm, rfl⟩, ite_pos' hli]
            ext <;> simp [H_star, CInt.ofInt] <;> grind
          · rw [ite_neg' (fun h => hli h.2), ite_neg' hli]
        · rw [ite_neg' hcond]
          rw [sumFin_congr (g := fun _ => (0 : CInt))]
          · exact sumFin_zero
          · intro l
            by_cases hc : blk4 v = blk4 i ∧ blk4 l ≠ blk4 i
            · have hui : ¬ (i = u ∧ v = v) := fun h => hcond ⟨hc.1, h.1.symm⟩
              rw [ite_pos' hc, ite_neg' hui, CInt.zero_mul, CInt.zero_mul]
            · rw [ite_neg' hc]
      · rw [ite_neg' hkv]
        rw [sumFin_congr (g := fun _ => (0 : CInt))]
        · exact sumFin_zero
        · intro l
          by_cases hc : blk4 k = blk4 i ∧ blk4 l ≠ blk4 i
          · rw [ite_pos' hc, ite_neg' (fun h => hkv h.2), CInt.zero_mul, CInt.zero_mul]
          · rw [ite_neg' hc]
    rw [sumFin_congr h1, sumFin_ite_eq]
    by_cases hcond : blk4 v = blk4 i ∧ u = i
    · rw [ite_pos' hcond, ite_pos' hcond]
      ext
      · rw [sumFin_re]; simp [CInt.ofInt]
        apply sumFinInt_congr; intro l
        by_cases hli : blk4 l = blk4 i <;> simp [hli]
      · simp [CInt.ofInt]
        have him : ∀ {n : Nat} (f : Fin n → CInt), (∀ t, (f t).im = 0) → (sumFin f).im = 0 := by
          intro n f hf; induction n with
          | zero => rfl
          | succ m ih => simp [sumFin, ih (fun t => f t.castSucc) (fun t => hf t.castSucc), hf ⟨m, Nat.lt_succ_self m⟩]
        apply him; intro l
        by_cases hli : blk4 l = blk4 i <;> simp [hli]
    · rw [ite_neg' hcond, ite_neg' hcond]; rfl
  dsimp only
  rw [hJump, hAL, hAR]
  ext <;> simp [CInt.ofInt] <;> omega

/-- 1. Exact verification in the Lean kernel (zero native_decide!) that K_star
    matches the exact block-pinching generator genK blk4 H_star on every basis pair. -/
theorem K_star_matches_genK (r c : Fin 16) :
    CMat.hsInner (basis16 r) (genK blk4 H_star (basis16 c)) = CInt.ofInt (K_star r c) := by
  rw [genK_basis16_eq_fast]
  have h : genK_basis_fast r c = K_star r c := by revert r c; decide
  rw [h]

theorem K_star_symmetric (i j : Fin 16) : K_star i j = K_star j i := by
  revert i j; decide

/-- Exact integer matrix-vector and matrix-matrix helpers. -/
def matVec {m n : Nat} (A : Fin m → Fin n → Int) (v : Fin n → Int) : Fin m → Int :=
  fun i => sumFinInt (fun k => A i k * v k)

def matMul {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int) : Fin m → Fin n → Int :=
  fun i j => sumFinInt (fun t => A i t * B t j)

/-- Exact invariant blocks of K_star (pure match lookup, zero Array overhead). -/
def B8 (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 0 =>  6 | 0, 2 => -2 | 0, 4 => -2 | 0, 6 => -2
  | 1, 1 => 12 | 1, 3 => -2 | 1, 5 => -8 | 1, 7 => -2
  | 2, 0 => -2 | 2, 2 =>  6 | 2, 4 => -2 | 2, 7 => -2
  | 3, 1 => -2 | 3, 3 =>  6 | 3, 5 => -2 | 3, 6 => -2
  | 4, 0 => -2 | 4, 2 => -2 | 4, 4 =>  4
  | 5, 1 => -8 | 5, 3 => -2 | 5, 5 => 10
  | 6, 0 => -2 | 6, 3 => -2 | 6, 6 =>  4
  | 7, 1 => -2 | 7, 2 => -2 | 7, 7 =>  4
  | _, _ =>  0

def Bp (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 =>  9 | 0, 1 => -2 | 0, 2 => -4 | 0, 3 => -2
  | 1, 0 => -2 | 1, 1 =>  6 | 1, 2 => -2 | 1, 3 => -2
  | 2, 0 => -4 | 2, 1 => -2 | 2, 2 =>  7 | 2, 3 =>  0
  | 3, 0 => -2 | 3, 1 => -2 | 3, 2 =>  0 | 3, 3 =>  4
  | _, _ =>  0

def Bm (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 =>  9 | 0, 1 => -2 | 0, 2 => -4 | 0, 3 => -2
  | 1, 0 => -2 | 1, 1 =>  6 | 1, 2 => -2 | 1, 3 =>  2
  | 2, 0 => -4 | 2, 1 => -2 | 2, 2 =>  7 | 2, 3 =>  0
  | 3, 0 => -2 | 3, 1 =>  2 | 3, 2 =>  0 | 3, 3 =>  4
  | _, _ =>  0

def K_block (i j : Fin 16) : Int :=
  if hi : i.val < 8 then
    if hj : j.val < 8 then B8 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else if hi2 : i.val < 12 then
    if hj2 : 8 ≤ j.val ∧ j.val < 12 then Bp ⟨i.val - 8, by omega⟩ ⟨j.val - 8, by omega⟩ else 0
  else
    if hj3 : 12 ≤ j.val then Bm ⟨i.val - 12, by omega⟩ ⟨j.val - 12, by omega⟩ else 0

def diagIdx : Nat → Nat
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 7
  | 4 => 8 | 5 => 11 | 6 => 12 | _ => 15

def P16 (i j : Fin 16) : Int :=
  if j.val < 8 then
    if i.val = diagIdx j.val then 1 else 0
  else if j.val < 12 then
    let k := j.val - 8
    if i.val = 4 * k + 1 ∨ i.val = 4 * k + 2 then 1 else 0
  else
    let k := j.val - 12
    if i.val = 4 * k + 1 then 1 else if i.val = 4 * k + 2 then -1 else 0

def Q16 (i j : Fin 16) : Int :=
  if i.val < 8 then
    if j.val = diagIdx i.val then 2 else 0
  else if i.val < 12 then
    let k := i.val - 8
    if j.val = 4 * k + 1 ∨ j.val = 4 * k + 2 then 1 else 0
  else
    let k := i.val - 12
    if j.val = 4 * k + 1 then 1 else if j.val = 4 * k + 2 then -1 else 0

/-- 2. Exact invertible block-diagonalization K_star * P16 = P16 * (B8 (+) Bp (+) Bm). -/
theorem Q16_mul_P16 (i j : Fin 16) : matMul Q16 P16 i j = if i = j then 2 else 0 := by
  revert i j; decide

theorem P16_mul_Q16 (i j : Fin 16) : matMul P16 Q16 i j = if i = j then 2 else 0 := by
  revert i j; decide

theorem K_star_block_diagonalization (i j : Fin 16) :
    matMul K_star P16 i j = matMul P16 K_block i j := by
  revert i j; decide

/-- Exact integer left-inverse certificates (pure match tables). -/
def R8 (i j : Fin 7) : Int :=
  match i.val, j.val with
  | 0, 0 => 184 | 0, 1 =>  46 | 0, 2 => 144 | 0, 3 =>  23 | 0, 4 => 176 | 0, 5 =>  72 | 0, 6 => 115
  | 1, 0 =>  46 | 1, 1 =>  82 | 1, 2 =>  36 | 1, 3 =>  41 | 1, 4 =>  44 | 1, 5 =>  18 | 1, 6 =>  64
  | 2, 0 => 144 | 2, 1 =>  36 | 2, 2 => 174 | 2, 3 =>  18 | 2, 4 => 150 | 2, 5 =>  87 | 2, 6 =>  90
  | 3, 0 =>  23 | 3, 1 =>  41 | 3, 2 =>  18 | 3, 3 =>  91 | 3, 4 =>  22 | 3, 5 =>   9 | 3, 6 =>  32
  | 4, 0 => 176 | 4, 1 =>  44 | 4, 2 => 150 | 4, 3 =>  22 | 4, 4 => 199 | 4, 5 =>  75 | 4, 6 => 110
  | 5, 0 =>  72 | 5, 1 =>  18 | 5, 2 =>  87 | 5, 3 =>   9 | 5, 4 =>  75 | 5, 5 => 114 | 5, 6 =>  45
  | 6, 0 => 115 | 6, 1 =>  64 | 6, 2 =>  90 | 6, 3 =>  32 | 6, 4 => 110 | 6, 5 =>  45 | 6, 6 => 160
  | _, _ => 0

def B8_red (i j : Fin 7) : Int := B8 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩

def Rp (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => 62 | 0, 1 => 58 | 0, 2 => 52 | 0, 3 => 60
  | 1, 0 => 58 | 1, 1 => 80 | 1, 2 => 56 | 1, 3 => 69
  | 2, 0 => 52 | 2, 1 => 56 | 2, 2 => 62 | 2, 3 => 54
  | 3, 0 => 60 | 3, 1 => 69 | 3, 2 => 54 | 3, 3 => 93
  | _, _ => 0

def Rm (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => 62 | 0, 1 =>  30 | 0, 2 => 44 | 0, 3 =>  16
  | 1, 0 => 30 | 1, 1 =>  80 | 1, 2 => 40 | 1, 3 => -25
  | 2, 0 => 44 | 2, 1 =>  40 | 2, 2 => 78 | 2, 3 =>   2
  | 3, 0 => 16 | 3, 1 => -25 | 3, 2 =>  2 | 3, 3 =>  93
  | _, _ => 0

theorem R8_left_inv (i j : Fin 7) : matMul R8 B8_red i j = if i = j then 282 else 0 := by
  revert i j; decide

theorem Rp_left_inv (i j : Fin 4) : matMul Rp Bp i j = if i = j then 114 else 0 := by
  revert i j; decide

theorem Rm_left_inv (i j : Fin 4) : matMul Rm Bm i j = if i = j then 290 else 0 := by
  revert i j; decide

/-- Helper lemmas for integer finite sums and matrix-vector associativity. -/
theorem sumFinInt_zero {n : Nat} : sumFinInt (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumFinInt, ih]

theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction n with
  | zero => simp [sumFinInt]
  | succ m ih => simp [sumFinInt, ih]; omega

theorem sumFinInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    c * sumFinInt f = sumFinInt (fun i => c * f i) := by
  induction n with
  | zero => simp [sumFinInt]
  | succ m ih => simp [sumFinInt, Int.mul_add, ih]

theorem sumFinInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFinInt f * c = sumFinInt (fun i => f i * c) := by
  induction n with
  | zero => simp [sumFinInt]
  | succ m ih => simp [sumFinInt, Int.add_mul, ih]

theorem sumFinInt_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
    sumFinInt (fun j => sumFinInt (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFinInt, sumFinInt_zero]
  | succ k ih => simp [sumFinInt, ih, ← sumFinInt_add]

theorem sumFinInt_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFinInt (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    simp only [sumFinInt]
    by_cases h : a = ⟨m, Nat.lt_succ_self m⟩
    · subst h
      have hz : sumFinInt (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then f i.castSucc else 0) = 0 := by
        rw [sumFinInt_congr (g := fun _ => (0 : Int))]
        · exact sumFinInt_zero
        · intro i
          have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro heq
            have hv : i.val = m := congrArg (fun x : Fin (m + 1) => x.val) heq
            omega
          exact ite_neg' hne
      rw [hz, ite_pos' rfl, Int.zero_add]
    · have hlt : a.val < m := by
        have := a.isLt
        have : a.val ≠ m := fun heq => h (Fin.ext heq)
        omega
      let a' : Fin m := ⟨a.val, hlt⟩
      have ha : a = a'.castSucc := Fin.ext rfl
      rw [ha]
      have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a'.castSucc := by
        intro heq
        have hv : m = a'.val := congrArg (fun x : Fin (m + 1) => x.val) heq
        omega
      rw [ite_neg' hne_last, Int.add_zero]
      have hcongr : ∀ i : Fin m, (if i.castSucc = a'.castSucc then f i.castSucc else 0) =
          (if i = a' then f i.castSucc else 0) := by
        intro i
        by_cases hi : i = a'
        · subst hi; rw [ite_pos' rfl, ite_pos' rfl]
        · have hne : i.castSucc ≠ a'.castSucc := by
            intro heq
            have hv : i.val = a'.val := congrArg (fun x : Fin (m + 1) => x.val) heq
            exact hi (Fin.ext hv)
          rw [ite_neg' hne, ite_neg' hi]
      rw [sumFinInt_congr hcongr, ih a' (fun i => f i.castSucc)]

theorem matVec_assoc {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int)
    (v : Fin n → Int) (i : Fin m) :
    matVec A (matVec B v) i = matVec (matMul A B) v i := by
  unfold matVec matMul
  calc sumFinInt (fun t => A i t * sumFinInt (fun j => B t j * v j))
      = sumFinInt (fun t => sumFinInt (fun j => A i t * (B t j * v j))) := by
        apply sumFinInt_congr; intro t; exact sumFinInt_mul_left _ _
    _ = sumFinInt (fun j => sumFinInt (fun t => A i t * (B t j * v j))) := sumFinInt_comm _
    _ = sumFinInt (fun j => sumFinInt (fun t => A i t * B t j) * v j) := by
        apply sumFinInt_congr; intro j
        rw [sumFinInt_mul_right]
        apply sumFinInt_congr; intro t; exact (Int.mul_assoc _ _ _).symm

theorem matVec_zero_vec {m n : Nat} (A : Fin m → Fin n → Int) (v : Fin n → Int)
    (hv : ∀ k, v k = 0) (i : Fin m) : matVec A v i = 0 := by
  change sumFinInt (fun k => A i k * v k) = 0
  rw [sumFinInt_congr (g := fun _ => (0 : Int))]
  · exact sumFinInt_zero
  · intro k; rw [hv k, Int.mul_zero]

theorem ker_zero_of_left_inv {n : Nat} (R M : Fin n → Fin n → Int) (d : Int) (hd : 0 < d)
    (hinv : ∀ i j, matMul R M i j = if i = j then d else 0)
    (v : Fin n → Int) (hv : ∀ i, matVec M v i = 0) :
    ∀ i, v i = 0 := by
  intro i
  have h1 : matVec R (matVec M v) i = 0 := matVec_zero_vec R (matVec M v) hv i
  rw [matVec_assoc] at h1
  change sumFinInt (fun j => matMul R M i j * v j) = 0 at h1
  have h2 : sumFinInt (fun j => matMul R M i j * v j) = d * v i := by
    have hcongr : ∀ j, matMul R M i j * v j = if j = i then d * v j else 0 := by
      intro j; rw [hinv i j]
      by_cases hij : i = j
      · subst hij; rw [ite_pos' rfl, ite_pos' rfl]
      · have hji : j ≠ i := fun h => hij h.symm
        rw [ite_neg' hij, ite_neg' hji, Int.zero_mul]
    rw [sumFinInt_congr hcongr, sumFinInt_ite_eq]
  rw [h2] at h1
  have hne : d ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp h1 with hdz | hv0
  · exact absurd hdz hne
  · exact hv0

def v_I (i : Fin 16) : Int := if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1 else 0

theorem B8_row_sum_zero (i : Fin 8) : sumFinInt (fun j => B8 i j) = 0 := by
  revert i; decide

theorem K_star_annihilates_vI (i : Fin 16) : matVec K_star v_I i = 0 := by
  revert i; decide

theorem sumFinInt_split {a b : Nat} (f : Fin (a + b) → Int) :
    sumFinInt f =
      sumFinInt (fun i : Fin a => f ⟨i.val, by omega⟩) +
      sumFinInt (fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [sumFinInt, Int.add_zero]
    apply sumFinInt_congr; intro i; rfl
  | succ m ih =>
    change sumFinInt (fun i : Fin (a + m) => f i.castSucc) + f ⟨a + m, Nat.lt_succ_self (a + m)⟩ =
           sumFinInt (fun i : Fin a => f ⟨i.val, by omega⟩) +
           (sumFinInt (fun j : Fin m => f ⟨a + j.val, by omega⟩) + f ⟨a + m, by omega⟩)
    rw [ih (fun i : Fin (a + m) => f i.castSucc), Int.add_assoc]
    rfl

theorem K_block_row_B8 (w : Fin 16 → Int) (k : Fin 8) :
    matVec K_block w ⟨k.val, by omega⟩ = matVec B8 (fun j : Fin 8 => w ⟨j.val, by omega⟩) k := by
  change sumFinInt (fun j : Fin (8 + 8) => K_block ⟨k.val, by omega⟩ j * w j) =
         sumFinInt (fun j : Fin 8 => B8 k j * w ⟨j.val, by omega⟩)
  rw [sumFinInt_split]
  have h1 : sumFinInt (fun i : Fin 8 => K_block ⟨k.val, by omega⟩ ⟨i.val, by omega⟩ * w ⟨i.val, by omega⟩) =
      sumFinInt (fun j : Fin 8 => B8 k j * w ⟨j.val, by omega⟩) := by
    apply sumFinInt_congr; intro j
    unfold K_block
    simp [k.isLt, j.isLt]
  have h2 : sumFinInt (fun j : Fin 8 => K_block ⟨k.val, by omega⟩ ⟨8 + j.val, by omega⟩ * w ⟨8 + j.val, by omega⟩) = 0 := by
    rw [sumFinInt_congr (g := fun _ => (0 : Int))]
    · exact sumFinInt_zero
    · intro j
      unfold K_block
      have hge : ¬ (8 + j.val < 8) := by omega
      simp [k.isLt, hge]
  rw [h1, h2, Int.add_zero]

theorem K_block_row_Bp (w : Fin 16 → Int) (k : Fin 4) :
    matVec K_block w ⟨k.val + 8, by omega⟩ = matVec Bp (fun j : Fin 4 => w ⟨j.val + 8, by omega⟩) k := by
  change sumFinInt (fun j : Fin (8 + 8) => K_block ⟨k.val + 8, by omega⟩ j * w j) =
         sumFinInt (fun j : Fin 4 => Bp k j * w ⟨j.val + 8, by omega⟩)
  rw [sumFinInt_split]
  have h1 : sumFinInt (fun i : Fin 8 => K_block ⟨k.val + 8, by omega⟩ ⟨i.val, by omega⟩ * w ⟨i.val, by omega⟩) = 0 := by
    rw [sumFinInt_congr (g := fun _ => (0 : Int))]
    · exact sumFinInt_zero
    · intro i
      unfold K_block
      have h1 : ¬ (k.val + 8 < 8) := by omega
      have h2 : k.val + 8 < 12 := by omega
      have h3 : ¬ (8 ≤ i.val ∧ i.val < 12) := by omega
      simp [h1, h2, h3]
  have h2 : sumFinInt (fun j : Fin (4 + 4) => K_block ⟨k.val + 8, by omega⟩ ⟨8 + j.val, by omega⟩ * w ⟨8 + j.val, by omega⟩) =
      sumFinInt (fun j : Fin 4 => Bp k j * w ⟨j.val + 8, by omega⟩) := by
    rw [sumFinInt_split]
    have ha : sumFinInt (fun j : Fin 4 => K_block ⟨k.val + 8, by omega⟩ ⟨8 + j.val, by omega⟩ * w ⟨8 + j.val, by omega⟩) =
        sumFinInt (fun j : Fin 4 => Bp k j * w ⟨j.val + 8, by omega⟩) := by
      apply sumFinInt_congr; intro j
      unfold K_block
      have h1 : ¬ (k.val + 8 < 8) := by omega
      have h2 : k.val + 8 < 12 := by omega
      have h3 : 8 + j.val < 12 := by omega
      simp [h1, h2, h3]
      have hw' : (⟨8 + j.val, by omega⟩ : Fin 16) = ⟨j.val + 8, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hw']
    have hb : sumFinInt (fun j : Fin 4 => K_block ⟨k.val + 8, by omega⟩ ⟨8 + (4 + j.val), by omega⟩ * w ⟨8 + (4 + j.val), by omega⟩) = 0 := by
      rw [sumFinInt_congr (g := fun _ => (0 : Int))]
      · exact sumFinInt_zero
      · intro j
        unfold K_block
        have h1 : ¬ (k.val + 8 < 8) := by omega
        have h2 : k.val + 8 < 12 := by omega
        have h3 : ¬ (8 + (4 + j.val) < 12) := by omega
        simp [h1, h2, h3]
    rw [ha, hb, Int.add_zero]
  rw [h1, h2, Int.zero_add]

theorem K_block_row_Bm (w : Fin 16 → Int) (k : Fin 4) :
    matVec K_block w ⟨k.val + 12, by omega⟩ = matVec Bm (fun j : Fin 4 => w ⟨j.val + 12, by omega⟩) k := by
  change sumFinInt (fun j : Fin (12 + 4) => K_block ⟨k.val + 12, by omega⟩ j * w j) =
         sumFinInt (fun j : Fin 4 => Bm k j * w ⟨j.val + 12, by omega⟩)
  rw [sumFinInt_split]
  have h1 : sumFinInt (fun i : Fin 12 => K_block ⟨k.val + 12, by omega⟩ ⟨i.val, by omega⟩ * w ⟨i.val, by omega⟩) = 0 := by
    rw [sumFinInt_congr (g := fun _ => (0 : Int))]
    · exact sumFinInt_zero
    · intro i
      unfold K_block
      have h1 : ¬ (k.val + 12 < 8) := by omega
      have h2 : ¬ (k.val + 12 < 12) := by omega
      have h3 : ¬ (12 ≤ i.val) := by omega
      simp [h1, h2, h3]
  have h2 : sumFinInt (fun j : Fin 4 => K_block ⟨k.val + 12, by omega⟩ ⟨12 + j.val, by omega⟩ * w ⟨12 + j.val, by omega⟩) =
      sumFinInt (fun j : Fin 4 => Bm k j * w ⟨j.val + 12, by omega⟩) := by
    apply sumFinInt_congr; intro j
    unfold K_block
    have h1 : ¬ (k.val + 12 < 8) := by omega
    have h2 : ¬ (k.val + 12 < 12) := by omega
    have h3 : 12 ≤ 12 + j.val := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
    have hk' : (⟨k.val + 12 - 12, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp; omega)
    have hj' : (⟨12 + j.val - 12, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
    have hw' : (⟨12 + j.val, by omega⟩ : Fin 16) = ⟨j.val + 12, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk', hj', hw']
  rw [h1, h2, Int.zero_add]

def w_I (j : Fin 16) : Int := if j.val < 8 then 1 else 0

theorem P16_mul_wI (i : Fin 16) : matVec P16 w_I i = v_I i := by
  revert i; decide

theorem Q16_row0_mul (v : Fin 16 → Int) : matVec Q16 v 0 = 2 * v 0 := by
  change sumFinInt (fun j : Fin 16 => Q16 0 j * v j) = 2 * v 0
  have hc : ∀ j : Fin 16, Q16 0 j * v j = if j = 0 then 2 * v j else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; rw [ite_pos' rfl]; rfl
    · rw [ite_neg' hj]
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      unfold Q16 diagIdx
      simp [hne]
  rw [sumFinInt_congr hc, sumFinInt_ite_eq]

theorem B8_red_sub_const (w8 : Fin 8 → Int) (k : Fin 7) :
    matVec B8_red (fun j : Fin 7 => w8 ⟨j.val + 1, by omega⟩ - w8 0) k =
      matVec B8 w8 ⟨k.val + 1, by omega⟩ - w8 0 * sumFinInt (fun j : Fin 8 => B8 ⟨k.val + 1, by omega⟩ j) := by
  change sumFinInt (fun j : Fin 7 => B8 ⟨k.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ * (w8 ⟨j.val + 1, by omega⟩ - w8 0)) =
         sumFinInt (fun j : Fin (1 + 7) => B8 ⟨k.val + 1, by omega⟩ j * w8 j) -
         w8 0 * sumFinInt (fun j : Fin (1 + 7) => B8 ⟨k.val + 1, by omega⟩ j)
  rw [sumFinInt_split (a := 1) (b := 7), sumFinInt_split (a := 1) (b := 7)]
  have h1 : sumFinInt (fun i : Fin 1 => B8 ⟨k.val + 1, by omega⟩ ⟨i.val, by omega⟩ * w8 ⟨i.val, by omega⟩) =
      B8 ⟨k.val + 1, by omega⟩ 0 * w8 0 := by
    simp [sumFinInt]
  have h2 : sumFinInt (fun i : Fin 1 => B8 ⟨k.val + 1, by omega⟩ ⟨i.val, by omega⟩) =
      B8 ⟨k.val + 1, by omega⟩ 0 := by
    simp [sumFinInt]
  rw [h1, h2, Int.mul_add, sumFinInt_mul_left]
  have hsub : ∀ {n : Nat} (f g : Fin n → Int),
      sumFinInt (fun j => f j - g j) = sumFinInt f - sumFinInt g := by
    intro n f g; induction n with
    | zero => simp [sumFinInt]
    | succ m ih => simp [sumFinInt, ih]; omega
  have hl : sumFinInt (fun j : Fin 7 => B8 ⟨k.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ * (w8 ⟨j.val + 1, by omega⟩ - w8 0)) =
      sumFinInt (fun j : Fin 7 => B8 ⟨k.val + 1, by omega⟩ ⟨1 + j.val, by omega⟩ * w8 ⟨1 + j.val, by omega⟩) -
      sumFinInt (fun j : Fin 7 => w8 0 * B8 ⟨k.val + 1, by omega⟩ ⟨1 + j.val, by omega⟩) := by
    rw [← hsub]
    apply sumFinInt_congr; intro j
    have hj : (⟨j.val + 1, by omega⟩ : Fin 8) = ⟨1 + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj]; grind
  rw [hl]; grind

/-- 3. Exact universal irreducibility theorem (Proposition 7.1):
    ker(K_{H_*}) = Z * v_I (equivalently F_{H_*} = C * I_8 and rank(K_{H_*}) = 15)! -/
theorem H_star_irreducible (v : Fin 16 → Int) :
    (∀ i, matVec K_star v i = 0) ↔ ∃ c : Int, ∀ i, v i = c * v_I i := by
  constructor
  · intro hv
    let w : Fin 16 → Int := matVec Q16 v
    have hPQ : ∀ a : Fin 16, matVec P16 w a = 2 * v a := by
      intro a
      change matVec P16 (matVec Q16 v) a = 2 * v a
      rw [matVec_assoc]
      change sumFinInt (fun j => matMul P16 Q16 a j * v j) = 2 * v a
      have hc : ∀ j, matMul P16 Q16 a j * v j = if j = a then 2 * v j else 0 := by
        intro j; rw [P16_mul_Q16 a j]
        by_cases haj : a = j
        · subst haj; rw [ite_pos' rfl, ite_pos' rfl]
        · have hja : j ≠ a := fun h => haj h.symm
          rw [ite_neg' haj, ite_neg' hja, Int.zero_mul]
      rw [sumFinInt_congr hc, sumFinInt_ite_eq]
    have hKw : ∀ i : Fin 16, matVec K_block w i = 0 := by
      intro i
      have hKPw : ∀ a : Fin 16, matVec K_star (matVec P16 w) a = 0 := by
        intro a
        change sumFinInt (fun j => K_star a j * matVec P16 w j) = 0
        have hc : ∀ j, K_star a j * matVec P16 w j = 2 * (K_star a j * v j) := by
          intro j; rw [hPQ j]; grind
        rw [sumFinInt_congr hc, ← sumFinInt_mul_left]
        change 2 * matVec K_star v a = 0
        rw [hv a, Int.mul_zero]
      have hPKw : ∀ a : Fin 16, matVec P16 (matVec K_block w) a = 0 := by
        intro a
        rw [matVec_assoc]
        have h1 : matVec (matMul P16 K_block) w a = matVec (matMul K_star P16) w a := by
          change sumFinInt (fun j => matMul P16 K_block a j * w j) =
                 sumFinInt (fun j => matMul K_star P16 a j * w j)
          apply sumFinInt_congr; intro j; rw [K_star_block_diagonalization a j]
        rw [h1, ← matVec_assoc]
        exact hKPw a
      have h2Kw : matVec Q16 (matVec P16 (matVec K_block w)) i = 0 :=
        matVec_zero_vec Q16 (matVec P16 (matVec K_block w)) hPKw i
      rw [matVec_assoc] at h2Kw
      change sumFinInt (fun j => matMul Q16 P16 i j * matVec K_block w j) = 0 at h2Kw
      have hc2 : ∀ j, matMul Q16 P16 i j * matVec K_block w j =
          if j = i then 2 * matVec K_block w j else 0 := by
        intro j; rw [Q16_mul_P16 i j]
        by_cases hij : i = j
        · subst hij; rw [ite_pos' rfl, ite_pos' rfl]
        · have hji : j ≠ i := fun h => hij h.symm
          rw [ite_neg' hij, ite_neg' hji, Int.zero_mul]
      rw [sumFinInt_congr hc2, sumFinInt_ite_eq] at h2Kw
      omega
    let w8 : Fin 8 → Int := fun k => w ⟨k.val, by omega⟩
    let wp : Fin 4 → Int := fun k => w ⟨k.val + 8, by omega⟩
    let wm : Fin 4 → Int := fun k => w ⟨k.val + 12, by omega⟩
    have hwp0 : ∀ k : Fin 4, wp k = 0 := by
      apply ker_zero_of_left_inv Rp Bp 114 (by omega) Rp_left_inv wp
      intro k; rw [← K_block_row_Bp w k]; exact hKw ⟨k.val + 8, by omega⟩
    have hwm0 : ∀ k : Fin 4, wm k = 0 := by
      apply ker_zero_of_left_inv Rm Bm 290 (by omega) Rm_left_inv wm
      intro k; rw [← K_block_row_Bm w k]; exact hKw ⟨k.val + 12, by omega⟩
    let u7 : Fin 7 → Int := fun k => w8 ⟨k.val + 1, by omega⟩ - w8 0
    have hu70 : ∀ k : Fin 7, u7 k = 0 := by
      apply ker_zero_of_left_inv R8 B8_red 282 (by omega) R8_left_inv u7
      intro k
      have hB8row : matVec B8 w8 ⟨k.val + 1, by omega⟩ = 0 := by
        rw [← K_block_row_B8 w ⟨k.val + 1, by omega⟩]
        exact hKw ⟨k.val + 1, by omega⟩
      have hred := B8_red_sub_const w8 k
      rw [hred, hB8row, B8_row_sum_zero, Int.mul_zero, Int.sub_zero]
    have hw0 : w 0 = 2 * v 0 := Q16_row0_mul v
    have hweq : ∀ j : Fin 16, w j = (2 * v 0) * w_I j := by
      intro j
      unfold w_I
      by_cases hj8 : j.val < 8
      · rw [ite_pos' hj8, Int.mul_one]
        by_cases hj0 : j.val = 0
        · have hjz : j = 0 := Fin.ext hj0
          rw [hjz]; exact hw0
        · have h := hu70 ⟨j.val - 1, by omega⟩
          dsimp [u7, w8] at h
          have hjj : (⟨j.val - 1 + 1, by omega⟩ : Fin 16) = j := Fin.ext (by dsimp; omega)
          rw [hjj] at h
          omega
      · rw [ite_neg' hj8, Int.mul_zero]
        by_cases hj12 : j.val < 12
        · have h := hwp0 ⟨j.val - 8, by omega⟩
          dsimp [wp] at h
          have hjj : (⟨j.val - 8 + 8, by omega⟩ : Fin 16) = j := Fin.ext (by dsimp; omega)
          rw [hjj] at h; exact h
        · have h := hwm0 ⟨j.val - 12, by omega⟩
          dsimp [wm] at h
          have hjj : (⟨j.val - 12 + 12, by omega⟩ : Fin 16) = j := Fin.ext (by dsimp; omega)
          rw [hjj] at h; exact h
    refine ⟨v 0, ?_⟩
    intro i
    have hPQi := hPQ i
    have hPmul : matVec P16 w i = (2 * v 0) * matVec P16 w_I i := by
      change sumFinInt (fun j => P16 i j * w j) = (2 * v 0) * sumFinInt (fun j => P16 i j * w_I j)
      rw [sumFinInt_mul_left]
      apply sumFinInt_congr; intro j; rw [hweq j]; grind
    rw [hPmul, P16_mul_wI i] at hPQi
    have : 2 * v i = 2 * (v 0 * v_I i) := by grind
    omega
  · rintro ⟨c, hc⟩ i
    change sumFinInt (fun j => K_star i j * v j) = 0
    have hmul : ∀ j, K_star i j * v j = c * (K_star i j * v_I j) := by
      intro j; rw [hc j]; grind
    rw [sumFinInt_congr hmul, ← sumFinInt_mul_left]
    change c * matVec K_star v_I i = 0
    rw [K_star_annihilates_vI i, Int.mul_zero]

/-- 4. Exact characteristic polynomial Z-factorization (Eq. (36)). -/
def q1 (x : Int) : Int := x ^ 4 - 26 * x ^ 3 + 215 * x ^ 2 - 626 * x + 580
def q2 (x : Int) : Int := x ^ 4 - 26 * x ^ 3 + 215 * x ^ 2 - 594 * x + 228
def q3 (x : Int) : Int :=
  x ^ 6 - 44 * x ^ 5 + 700 * x ^ 4 - 5200 * x ^ 3 + 18880 * x ^ 2 - 31296 * x + 18048

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

def det4 (M : Fin 4 → Fin 4 → Int) : Int :=
  M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
  M 0 1 * det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) +
  M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) -
  M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)

def charMat4 (M : Fin 4 → Fin 4 → Int) (x : Int) (i j : Fin 4) : Int :=
  (if i = j then x else 0) - M i j

theorem charpoly_Bp_exact (x : Int) : det4 (charMat4 Bp x) = q2 x := by
  dsimp [det4, det3, charMat4, Bp, q2]; grind

theorem charpoly_Bm_exact (x : Int) : det4 (charMat4 Bm x) = q1 x := by
  dsimp [det4, det3, charMat4, Bm, q1]; grind

theorem chi_B8_expansion (x : Int) :
    x * (x - 8) * q3 x =
      x ^ 8 - 52 * x ^ 7 + 1052 * x ^ 6 - 10800 * x ^ 5 +
      60480 * x ^ 4 - 182336 * x ^ 3 + 268416 * x ^ 2 - 144384 * x := by
  unfold q3; grind

/-- Explicit 8x8 Faddeev-LeVerrier intermediate matrices M_1..M_7 (pure match lookup,
    avoiding exponential nesting during kernel reduction!). -/
def tr8 (A : Fin 8 → Fin 8 → Int) : Int := sumFinInt (fun i => A i i)
def id8 (i j : Fin 8) : Int := if i = j then 1 else 0
def addScal8 (A : Fin 8 → Fin 8 → Int) (c : Int) (i j : Fin 8) : Int :=
  A i j + if i = j then c else 0

def FL1 (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 0 => -46 | 0, 2 => -2 | 0, 4 => -2 | 0, 6 => -2
  | 1, 1 => -40 | 1, 3 => -2 | 1, 5 => -8 | 1, 7 => -2
  | 2, 0 => -2 | 2, 2 => -46 | 2, 4 => -2 | 2, 7 => -2
  | 3, 1 => -2 | 3, 3 => -46 | 3, 5 => -2 | 3, 6 => -2
  | 4, 0 => -2 | 4, 2 => -2 | 4, 4 => -48
  | 5, 1 => -8 | 5, 3 => -2 | 5, 5 => -42
  | 6, 0 => -2 | 6, 3 => -2 | 6, 6 => -48
  | 7, 1 => -2 | 7, 2 => -2 | 7, 7 => -48
  | _, _ => 0

def FL2 (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 0 => 788 | 0, 1 => 0 | 0, 2 => 84 | 0, 3 => 4 | 0, 4 => 88 | 0, 5 => 0 | 0, 6 => 84 | 0, 7 => 4
  | 1, 0 => 0 | 1, 1 => 644 | 1, 2 => 4 | 1, 3 => 84 | 1, 4 => 0 | 1, 5 => 244 | 1, 6 => 4 | 1, 7 => 72
  | 2, 0 => 84 | 2, 1 => 4 | 2, 2 => 788 | 2, 3 => 0 | 2, 4 => 88 | 2, 5 => 0 | 2, 6 => 4 | 2, 7 => 84
  | 3, 0 => 4 | 3, 1 => 84 | 3, 2 => 0 | 3, 3 => 788 | 3, 4 => 0 | 3, 5 => 88 | 3, 6 => 84 | 3, 7 => 4
  | 4, 0 => 88 | 4, 1 => 0 | 4, 2 => 88 | 4, 3 => 0 | 4, 4 => 868 | 4, 5 => 0 | 4, 6 => 4 | 4, 7 => 4
  | 5, 0 => 0 | 5, 1 => 244 | 5, 2 => 0 | 5, 3 => 88 | 5, 4 => 0 | 5, 5 => 700 | 5, 6 => 4 | 5, 7 => 16
  | 6, 0 => 84 | 6, 1 => 4 | 6, 2 => 4 | 6, 3 => 84 | 6, 4 => 4 | 6, 5 => 4 | 6, 6 => 868 | 6, 7 => 0
  | 7, 0 => 4 | 7, 1 => 72 | 7, 2 => 84 | 7, 3 => 4 | 7, 4 => 4 | 7, 5 => 16 | 7, 6 => 0 | 7, 7 => 868
  | _, _ => 0

def FL3 (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 0 => -6584 | 0, 1 => -16 | 0, 2 => -1256 | 0, 3 => -144 | 0, 4 => -1392 | 0, 5 => -8 | 0, 6 => -1248 | 0, 7 => -152
  | 1, 0 => -16 | 1, 1 => -5336 | 1, 2 => -120 | 1, 3 => -1280 | 1, 4 => -8 | 1, 5 => -2880 | 1, 6 => -152 | 1, 7 => -1008
  | 2, 0 => -1256 | 2, 1 => -120 | 2, 2 => -6584 | 2, 3 => -16 | 2, 4 => -1392 | 2, 5 => -32 | 2, 6 => -152 | 2, 7 => -1248
  | 3, 0 => -144 | 3, 1 => -1280 | 3, 2 => -16 | 3, 3 => -6584 | 3, 4 => -8 | 3, 5 => -1368 | 3, 6 => -1248 | 3, 7 => -152
  | 4, 0 => -1392 | 4, 1 => -8 | 4, 2 => -1392 | 4, 3 => -8 | 4, 4 => -7680 | 4, 5 => 0 | 4, 6 => -160 | 4, 7 => -160
  | 5, 0 => -8 | 5, 1 => -2880 | 5, 2 => -32 | 5, 3 => -1368 | 5, 4 => 0 | 5, 5 => -5928 | 5, 6 => -160 | 5, 7 => -424
  | 6, 0 => -1248 | 6, 1 => -152 | 6, 2 => -152 | 6, 3 => -1248 | 6, 4 => -160 | 6, 5 => -160 | 6, 6 => -7664 | 6, 7 => -16
  | 7, 0 => -152 | 7, 1 => -1008 | 7, 2 => -1248 | 7, 3 => -152 | 7, 4 => -160 | 7, 5 => -424 | 7, 6 => -16 | 7, 7 => -7640
  | _, _ => 0

def FL4 (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 0 => 28768 | 0, 1 => 464 | 0, 2 => 8720 | 0, 3 => 1680 | 0, 4 => 10112 | 0, 5 => 336 | 0, 6 => 8464 | 0, 7 => 1936
  | 1, 0 => 464 | 1, 1 => 24064 | 1, 2 => 1344 | 1, 3 => 9056 | 1, 4 => 240 | 1, 5 => 16448 | 1, 6 => 1984 | 1, 7 => 6880
  | 2, 0 => 8720 | 2, 1 => 1344 | 2, 2 => 28768 | 2, 3 => 512 | 2, 4 => 10112 | 2, 5 => 672 | 2, 6 => 1936 | 2, 7 => 8416
  | 3, 0 => 1680 | 3, 1 => 9056 | 3, 2 => 512 | 3, 3 => 28768 | 3, 4 => 288 | 3, 5 => 9728 | 3, 6 => 8464 | 3, 7 => 1984
  | 4, 0 => 10112 | 4, 1 => 240 | 4, 2 => 10112 | 4, 3 => 288 | 4, 4 => 35328 | 4, 5 => 80 | 4, 6 => 2160 | 4, 7 => 2160
  | 5, 0 => 336 | 5, 1 => 16448 | 5, 2 => 672 | 5, 3 => 9728 | 5, 4 => 80 | 5, 5 => 26976 | 5, 6 => 2112 | 5, 7 => 4128
  | 6, 0 => 8464 | 6, 1 => 1984 | 6, 2 => 1936 | 6, 3 => 8464 | 6, 4 => 2160 | 6, 5 => 2112 | 6, 6 => 34816 | 6, 7 => 544
  | 7, 0 => 1936 | 7, 1 => 6880 | 7, 2 => 8416 | 7, 3 => 1984 | 7, 4 => 2160 | 7, 5 => 4128 | 7, 6 => 544 | 7, 7 => 34432
  | _, _ => 0

def FL5 (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 0 => -64320 | 0, 1 => -4352 | 0, 2 => -29312 | 0, 3 => -8448 | 0, 4 => -34528 | 0, 5 => -3712 | 0, 6 => -27040 | 0, 7 => -10624
  | 1, 0 => -4352 | 1, 1 => -57024 | 1, 2 => -7104 | 1, 3 => -30656 | 1, 4 => -2656 | 1, 5 => -46144 | 1, 6 => -11104 | 1, 7 => -23296
  | 2, 0 => -29312 | 2, 1 => -7104 | 2, 2 => -64224 | 2, 3 => -4832 | 2, 4 => -34528 | 2, 5 => -5056 | 2, 6 => -10720 | 2, 7 => -26560
  | 3, 0 => -8448 | 3, 1 => -30656 | 3, 2 => -4832 | 3, 3 => -64224 | 3, 4 => -3232 | 3, 5 => -32704 | 3, 6 => -27040 | 3, 7 => -11200
  | 4, 0 => -34528 | 4, 1 => -2656 | 4, 2 => -34528 | 4, 3 => -3232 | 4, 4 => -81472 | 4, 5 => -1696 | 4, 6 => -12160 | 4, 7 => -12064
  | 5, 0 => -3712 | 5, 1 => -46144 | 5, 2 => -5056 | 5, 3 => -32704 | 5, 4 => -1696 | 5, 5 => -63616 | 5, 6 => -11680 | 5, 7 => -17728
  | 6, 0 => -27040 | 6, 1 => -11104 | 6, 2 => -10720 | 6, 3 => -27040 | 6, 4 => -12160 | 6, 5 => -11680 | 6, 6 => -76928 | 6, 7 => -5664
  | 7, 0 => -10624 | 7, 1 => -23296 | 7, 2 => -26560 | 7, 3 => -11200 | 7, 4 => -12064 | 7, 5 => -17728 | 7, 6 => -5664 | 7, 7 => -75200
  | _, _ => 0

def FL6 (i j : Fin 8) : Int :=
  match i.val, j.val with
  | 0, 0 => 64256 | 0, 1 => 15616 | 0, 2 => 43072 | 0, 3 => 19520 | 0, 4 => 49152 | 0, 5 => 14592 | 0, 6 => 37376 | 0, 7 => 24832
  | 1, 0 => 15616 | 1, 1 => 61184 | 1, 2 => 17984 | 1, 3 => 44608 | 1, 4 => 12288 | 1, 5 => 56064 | 1, 6 => 25600 | 1, 7 => 35072
  | 2, 0 => 43072 | 2, 1 => 17984 | 2, 2 => 63872 | 2, 3 => 16768 | 2, 4 => 48960 | 2, 5 => 15936 | 2, 6 => 25408 | 2, 7 => 36416
  | 3, 0 => 19520 | 3, 1 => 44608 | 3, 2 => 16768 | 3, 3 => 63872 | 3, 4 => 13632 | 3, 5 => 46656 | 3, 6 => 37184 | 3, 7 => 26176
  | 4, 0 => 49152 | 4, 1 => 12288 | 4, 2 => 48960 | 4, 3 => 13632 | 4, 4 => 80640 | 4, 5 => 10752 | 4, 6 => 26880 | 4, 7 => 26112
  | 5, 0 => 14592 | 5, 1 => 56064 | 5, 2 => 15936 | 5, 3 => 46656 | 5, 4 => 10752 | 5, 5 => 66816 | 5, 6 => 26112 | 5, 7 => 31488
  | 6, 0 => 37376 | 6, 1 => 25600 | 6, 2 => 25408 | 6, 3 => 37184 | 6, 4 => 26880 | 6, 5 => 26112 | 6, 6 => 68864 | 6, 7 => 20992
  | 7, 0 => 24832 | 7, 1 => 35072 | 7, 2 => 36416 | 7, 3 => 26176 | 7, 4 => 26112 | 7, 5 => 31488 | 7, 6 => 20992 | 7, 7 => 67328
  | _, _ => 0

def FL7 (_ _ : Fin 8) : Int := -18048

/-- Exact Faddeev-LeVerrier recurrence steps M_k = B8 * M_{k-1} + c_k I (k=1..7),
    exact traces Tr(B8 * M_{k-1}) = -k c_k (k=1..8), and Cayley-Hamilton B8 * FL7 = 0! -/
theorem faddeev_leverrier_B8_steps :
    (∀ i j, addScal8 (matMul B8 id8) (-52) i j = FL1 i j) ∧
    (∀ i j, addScal8 (matMul B8 FL1) 1052 i j = FL2 i j) ∧
    (∀ i j, addScal8 (matMul B8 FL2) (-10800) i j = FL3 i j) ∧
    (∀ i j, addScal8 (matMul B8 FL3) 60480 i j = FL4 i j) ∧
    (∀ i j, addScal8 (matMul B8 FL4) (-182336) i j = FL5 i j) ∧
    (∀ i j, addScal8 (matMul B8 FL5) 268416 i j = FL6 i j) ∧
    (∀ i j, addScal8 (matMul B8 FL6) (-144384) i j = FL7 i j) := by
  decide

theorem faddeev_leverrier_B8_traces :
    tr8 (matMul B8 id8) = 52 ∧
    tr8 (matMul B8 FL1) = -2 * 1052 ∧
    tr8 (matMul B8 FL2) = 3 * 10800 ∧
    tr8 (matMul B8 FL3) = -4 * 60480 ∧
    tr8 (matMul B8 FL4) = 5 * 182336 ∧
    tr8 (matMul B8 FL5) = -6 * 268416 ∧
    tr8 (matMul B8 FL6) = 7 * 144384 ∧
    tr8 (matMul B8 FL7) = 0 := by
  decide

theorem cayley_hamilton_B8 (i j : Fin 8) : matMul B8 FL7 i j = 0 := by
  revert i j; decide

/-- 5. Exact eigenvalue gap isolation for gamma_* in (909/2000, 4547/10000). -/
def q1Hom (X D : Int) : Int :=
  X ^ 4 - 26 * X ^ 3 * D + 215 * X ^ 2 * D ^ 2 - 626 * X * D ^ 3 + 580 * D ^ 4

def q2Hom (X D : Int) : Int :=
  X ^ 4 - 26 * X ^ 3 * D + 215 * X ^ 2 * D ^ 2 - 594 * X * D ^ 3 + 228 * D ^ 4

def q2DerivHom (X D : Int) : Int :=
  4 * X ^ 3 - 78 * X ^ 2 * D + 430 * X * D ^ 2 - 594 * D ^ 3

def q3Hom (X D : Int) : Int :=
  X ^ 6 - 44 * X ^ 5 * D + 700 * X ^ 4 * D ^ 2 - 5200 * X ^ 3 * D ^ 3 +
  18880 * X ^ 2 * D ^ 4 - 31296 * X * D ^ 5 + 18048 * D ^ 6

theorem q2_pos_at_lo : q2Hom 909 2000 > 0 := by decide
theorem q2_neg_at_hi : q2Hom 4547 10000 < 0 := by decide

theorem pow_nonneg_int (x : Int) (hx : 0 ≤ x) : ∀ k : Nat, 0 ≤ x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pow_nonneg_int x hx k
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hx

theorem pow_pos_int (x : Int) (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pow_pos_int x hx k
    rw [Int.pow_succ]
    exact Int.mul_pos ih hx

theorem q2_bernstein_0_lo (u v : Int) :
    q2Hom (909 * u) (2000 * (u + v)) =
      3648000000000000 * (v ^ 4) +
      4 * 2568108000000000 * (u * v ^ 3) +
      6 * 1606649610000000 * (u ^ 2 * v ^ 2) +
      4 * 753860667423000 * (u ^ 3 * v) +
      659749982961 * (u ^ 4) := by
  unfold q2Hom; grind

theorem q2_pos_on_0_glo (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < q2Hom (909 * u) (2000 * (u + v)) := by
  rw [q2_bernstein_0_lo]
  have h0 : 0 ≤ v ^ 4 := pow_nonneg_int v hv 4
  have h1 : 0 ≤ u * v ^ 3 := Int.mul_nonneg hu (pow_nonneg_int v hv 3)
  have h2 : 0 ≤ u ^ 2 * v ^ 2 := Int.mul_nonneg (pow_nonneg_int u hu 2) (pow_nonneg_int v hv 2)
  have h3 : 0 ≤ u ^ 3 * v := Int.mul_nonneg (pow_nonneg_int u hu 3) hv
  have h4 : 0 ≤ u ^ 4 := pow_nonneg_int u hu 4
  by_cases hup : 0 < u
  · have := pow_pos_int u hup 4; omega
  · have hvp : 0 < v := by omega
    have := pow_pos_int v hvp 4; omega

theorem neg_q2_deriv_bernstein (u v : Int) :
    -3 * q2DerivHom (4545 * v + 4547 * u) (10000 * (u + v)) =
      4 * (310726451089125 * (v ^ 3) +
           3 * 310708372246975 * (u * v ^ 2) +
           3 * 310690294130285 * (u ^ 2 * v) +
           310672216739031 * (u ^ 3)) := by
  unfold q2DerivHom; grind

theorem q2_strictly_decreasing_on_bracket (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    q2DerivHom (4545 * v + 4547 * u) (10000 * (u + v)) < 0 := by
  have hid := neg_q2_deriv_bernstein u v
  have h0 : 0 ≤ v ^ 3 := pow_nonneg_int v hv 3
  have h1 : 0 ≤ u * v ^ 2 := Int.mul_nonneg hu (pow_nonneg_int v hv 2)
  have h2 : 0 ≤ u ^ 2 * v := Int.mul_nonneg (pow_nonneg_int u hu 2) hv
  have h3 : 0 ≤ u ^ 3 := pow_nonneg_int u hu 3
  by_cases hup : 0 < u
  · have := pow_pos_int u hup 3; omega
  · have hvp : 0 < v := by omega
    have := pow_pos_int v hvp 3; omega

theorem q1_bernstein_0_hi (u v : Int) :
    3 * q1Hom (4547 * u) (10000 * (u + v)) =
      17400000000000000000 * (v ^ 4) +
      4 * 15265183500000000000 * (u * v ^ 3) +
      6 * 13352625496750000000 * (u ^ 2 * v ^ 2) +
      4 * 11643994006062015000 * (u ^ 3 * v) +
      10122239436549641043 * (u ^ 4) := by
  unfold q1Hom; grind

theorem q1_pos_on_0_ghi (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < q1Hom (4547 * u) (10000 * (u + v)) := by
  have hid := q1_bernstein_0_hi u v
  have h0 : 0 ≤ v ^ 4 := pow_nonneg_int v hv 4
  have h1 : 0 ≤ u * v ^ 3 := Int.mul_nonneg hu (pow_nonneg_int v hv 3)
  have h2 : 0 ≤ u ^ 2 * v ^ 2 := Int.mul_nonneg (pow_nonneg_int u hu 2) (pow_nonneg_int v hv 2)
  have h3 : 0 ≤ u ^ 3 * v := Int.mul_nonneg (pow_nonneg_int u hu 3) hv
  have h4 : 0 ≤ u ^ 4 := pow_nonneg_int u hu 4
  by_cases hup : 0 < u
  · have := pow_pos_int u hup 4; omega
  · have hvp : 0 < v := by omega
    have := pow_pos_int v hvp 4; omega

theorem q3_bernstein_0_hi (u v : Int) :
    3 * q3Hom (4547 * u) (10000 * (u + v)) =
      54144000000000000000000000000 * (v ^ 6) +
      6 * 47028854400000000000000000000 * (u * v ^ 5) +
      15 * 40694404691840000000000000000 * (u ^ 2 * v ^ 4) +
      20 * 35067322938768060000000000000 * (u ^ 3 * v ^ 3) +
      15 * 30080265703772951534000000000 * (u ^ 4 * v ^ 2) +
      6 * 25671446439979113143148460000 * (u ^ 5 * v) +
      21784234394780798632485222987 * (u ^ 6) := by
  unfold q3Hom; grind

theorem q3_pos_on_0_ghi (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < q3Hom (4547 * u) (10000 * (u + v)) := by
  have hid := q3_bernstein_0_hi u v
  have h0 : 0 ≤ v ^ 6 := pow_nonneg_int v hv 6
  have h1 : 0 ≤ u * v ^ 5 := Int.mul_nonneg hu (pow_nonneg_int v hv 5)
  have h2 : 0 ≤ u ^ 2 * v ^ 4 := Int.mul_nonneg (pow_nonneg_int u hu 2) (pow_nonneg_int v hv 4)
  have h3 : 0 ≤ u ^ 3 * v ^ 3 := Int.mul_nonneg (pow_nonneg_int u hu 3) (pow_nonneg_int v hv 3)
  have h4 : 0 ≤ u ^ 4 * v ^ 2 := Int.mul_nonneg (pow_nonneg_int u hu 4) (pow_nonneg_int v hv 2)
  have h5 : 0 ≤ u ^ 5 * v := Int.mul_nonneg (pow_nonneg_int u hu 5) hv
  have h6 : 0 ≤ u ^ 6 := pow_nonneg_int u hu 6
  by_cases hup : 0 < u
  · have := pow_pos_int u hup 6; omega
  · have hvp : 0 < v := by omega
    have := pow_pos_int v hvp 6; omega

end WitnessHStar
