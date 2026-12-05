/-
  AuditAxioms.lean
  Prints the complete axiom dependency list for every theorem in:
    - BlockDiffusionCore
    - WitnessHDiamond
    - WitnessHStar
  All theorems must depend exclusively on standard Lean core axioms
  (propext, Quot.sound, Classical.choice) — zero sorryAx, zero native_decide
  (Lean.ofReduceBool / Lean.trustCompiler), and zero custom axioms.
-/

import BlockDiffusionCore
import WitnessHDiamond
import WitnessHStar

#print axioms BlockDiffusion.pinch_idempotent
#print axioms BlockDiffusion.pinch_H_off_zero
#print axioms BlockDiffusion.frameC_shift_invariance
#print axioms BlockDiffusion.kh_shift_invariance
#print axioms BlockDiffusion.kh_eq_kh_off
#print axioms BlockDiffusion.gkls_block_jump_identity
#print axioms BlockDiffusion.cubic_vanishes_if_central
#print axioms BlockDiffusion.kh_hs_quadratic_form
#print axioms BlockDiffusion.kh_hs_quadratic_form_nonneg
#print axioms BlockDiffusion.rank_one_graph_laplacian

#print axioms WitnessHDiamond.quartic_discriminant_identity
#print axioms WitnessHDiamond.f_neg_at_lo
#print axioms WitnessHDiamond.f_pos_at_hi
#print axioms WitnessHDiamond.f_deriv_pos_on_bracket
#print axioms WitnessHDiamond.sign_A_pos
#print axioms WitnessHDiamond.sign_B_pos
#print axioms WitnessHDiamond.sign_ABC_neg
#print axioms WitnessHDiamond.h_diamond_A1_zero
#print axioms WitnessHDiamond.h_diamond_A2_eq
#print axioms WitnessHDiamond.h_diamond_A3_eq
#print axioms WitnessHDiamond.h_diamond_J_zero_mod_ideal
#print axioms WitnessHDiamond.h_diamond_P23_exact
#print axioms WitnessHDiamond.h_diamond_P23_nonzero

#print axioms WitnessHStar.H_star_hermitian
#print axioms WitnessHStar.K_star_matches_genK
#print axioms WitnessHStar.K_star_symmetric
#print axioms WitnessHStar.K_star_block_diagonalization
#print axioms WitnessHStar.H_star_irreducible
#print axioms WitnessHStar.charpoly_Bp_exact
#print axioms WitnessHStar.charpoly_Bm_exact
#print axioms WitnessHStar.chi_B8_expansion
#print axioms WitnessHStar.faddeev_leverrier_B8_steps
#print axioms WitnessHStar.faddeev_leverrier_B8_traces
#print axioms WitnessHStar.cayley_hamilton_B8
#print axioms WitnessHStar.q2_pos_at_lo
#print axioms WitnessHStar.q2_neg_at_hi
#print axioms WitnessHStar.q2_pos_on_0_glo
#print axioms WitnessHStar.q2_strictly_decreasing_on_bracket
#print axioms WitnessHStar.q1_pos_on_0_ghi
#print axioms WitnessHStar.q3_pos_on_0_ghi
