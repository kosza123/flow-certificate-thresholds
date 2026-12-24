module

public import RitCRTCharacter
public import RitCharacterProduct
public import RitExamples
public import RitExamplesDensityOnly

/-! Axiom report for every main theorem (expected: only `propext`, `Classical.choice`,
`Quot.sound`). -/

@[expose] public section

open Rit Rit.Examples

-- F1
#print axioms Rit.gcd_rootDegree_dvd
#print axioms Rit.exists_pow_eq_of_pow_eq_one
#print axioms Rit.exists_root_of_card_sq
#print axioms Rit.exists_root_galoisField
#print axioms Rit.exists_root_intCast
#print axioms Rit.explicit_root_formula
#print axioms Rit.common_root_neg_one
#print axioms Rit.two_mul_dvd_sq_sub_one
#print axioms Rit.odd_half_of_mod_four
#print axioms Rit.coprime_rootDegree_half
#print axioms Rit.exists_inverse_mod
#print axioms Rit.exists_w
#print axioms Rit.algorithm_root_correct
-- F2
#print axioms Rit.Circuit.eval_map
#print axioms Rit.Pres.T_pow
#print axioms Rit.Pres.lift_T
#print axioms Rit.Pres.exists_lift
#print axioms Rit.Pres.hom_ext
#print axioms Rit.Pres.lift_circuitClass
#print axioms Rit.Pres.span_redMon
-- F3
#print axioms Rit.besicovitchInjective_of_independent
#print axioms Rit.zero_side
#print axioms Rit.class_ne_zero_of_real_ne_zero
#print axioms Rit.coherent_input_real
#print axioms Rit.realValue_eq_original
#print axioms Rit.gcd_factorization_eq_one
#print axioms Rit.eq_of_modEq_of_gcd_eq_one
#print axioms Rit.realRoot_base_eq
#print axioms Rit.beta_monomial_eq
#print axioms Rit.redPrime_injective
#print axioms Rit.besicovitchIndependent_of_primes
#print axioms Rit.besicovitchInjective_of_primes
-- F4
#print axioms Rit.dvd_norm_of_map_eq_zero
#print axioms Rit.norm_ne_zero_of_domain
#print axioms Rit.card_primeFactors_le_log
#print axioms Rit.mem_primeFactors_of_map_eq_zero
#print axioms Rit.finrank_pres
#print axioms Rit.pres_free
#print axioms Rit.pres_norm_ne_zero
#print axioms Rit.pres_dvd_norm
#print axioms Rit.redMon_linearIndependent
#print axioms Rit.pres_free_unconditional
#print axioms Rit.finrank_pres_unconditional
#print axioms Rit.pres_dvd_norm_unconditional
#print axioms Rit.Circuit.eval_mem
#print axioms Rit.circuitClass_mem_inputOrder
#print axioms Rit.order_free
#print axioms Rit.order_norm_ne_zero
#print axioms Rit.order_dvd_norm
-- F5
#print axioms Rit.count_wrong_zero_le
#print axioms Rit.count_detect_ge
#print axioms Rit.fraction_wrong_zero_le
#print axioms Rit.fraction_detect_ge
-- top level
#print axioms Rit.exists_root_family
#print axioms Rit.rit_nonzero_side
#print axioms Rit.rit_nonzero_side_anyField
#print axioms Rit.rit_main
#print axioms Rit.rit_main_fraction
#print axioms Rit.rit_main_original
#print axioms Rit.rit_main_order
#print axioms Rit.rit_main_primes
-- instances
#print axioms Rit.Examples.f1_instance_7
#print axioms Rit.Examples.f1_instance_11
#print axioms Rit.Examples.f1b_instance
#print axioms Rit.Examples.f1c_instance_w
#print axioms Rit.Examples.f1c_instance
#print axioms Rit.Examples.f2_instance
#print axioms Rit.Examples.f2_rank_instance
#print axioms Rit.Examples.besicovitchIndependent_two
#print axioms Rit.Examples.besicovitchInjective_two
#print axioms Rit.Examples.f3_instance_real_zero
#print axioms Rit.Examples.f3_instance
#print axioms Rit.Examples.reduction_instance
#print axioms Rit.Examples.f4_rank
#print axioms Rit.Examples.f4_instance
#print axioms Rit.Examples.f4_count_instance
#print axioms Rit.Examples.density_instance
#print axioms Rit.Examples.f5_instance
#print axioms Rit.Examples.top_instance_zero
#print axioms Rit.Examples.top_instance_nonzero
#print axioms Rit.Examples.top_instance_roots
#print axioms Rit.Examples.admissible_two
#print axioms Rit.Examples.top_instance_order_nonzero

-- Besicovitch's theorem for primes (proved)
#print axioms Rit.real_radical_minpoly
#print axioms Rit.radical_trace_zero
#print axioms Rit.radical_independent_in
#print axioms Rit.radical_independent
#print axioms Rit.prime_word_valuation
#print axioms Rit.prime_radical_monomials
#print axioms Rit.besicovitchPrimes
-- Height bound, presentation ring
#print axioms Rit.coordSize_add
#print axioms Rit.coordSize_mul
#print axioms Rit.coordSize_eval_le
#print axioms Rit.abs_det_le
#print axioms Rit.natAbs_norm_le
#print axioms Rit.natAbs_norm_circuitClass_le
#print axioms Rit.normSizeBound_circuitClass
#print axioms Rit.input_size_le_radicand
#print axioms Rit.normSizeBound_of_presentation
-- Height bound, input order
#print axioms Rit.int_norm_eq_rat_norm
#print axioms Rit.span_range_eq_top
#print axioms Rit.order_norm_eq_field_norm
#print axioms Rit.norm_pres_eq_pow_norm_order
#print axioms Rit.natAbs_norm_orderElem_le
#print axioms Rit.coherentInput_pow
#print axioms Rit.finrank_inputOrder_le
#print axioms Rit.normSizeBound_order
#print axioms Rit.normSizeBound_order_size
-- Circuits with shared gates
#print axioms Rit.unfold_eval
#print axioms Rit.unfold_size_lt
#print axioms Rit.unfold_maxConst_le
#print axioms Rit.unfold_size_hyps
-- Assembled theorems with the density hypothesis only
#print axioms Rit.rit_main_density_only
#print axioms Rit.rit_main_order_density_only
#print axioms Rit.rit_main_density_only_size
-- Instances
#print axioms Rit.Examples.besicovitch_instance
#print axioms Rit.Examples.reduction_instance_unconditional
#print axioms Rit.Examples.pres_instance
#print axioms Rit.Examples.height_pres_instance
#print axioms Rit.Examples.height_order_instance
#print axioms Rit.Examples.densityOnly_instance_zero
#print axioms Rit.Examples.densityOnly_instance_nonzero
#print axioms Rit.Examples.densityOnly_order_instance_nonzero
#print axioms Rit.Examples.densityOnly_size_instance_nonzero
#print axioms Rit.Examples.densityOnly_instance_roots
#print axioms Rit.Examples.slp_instance
#print axioms Rit.Examples.slp_size_instance

-- Version 1.6
set_option pp.width 240
#print axioms RitPrimeDensity.primeDensity_of_absoluteClassEstimate
#print axioms RitPrimeDensity.smallConductor_gap
#print axioms RitPrimeDensity.sum_character_product_le
#print axioms RitPrimeDensity.admissiblePrimeDensity_of_progressions
#print axioms RitPrimeDensity.publishedDensityHypothesis_of_primeCount
#print axioms RitPrimeDensity.sampler_cutoff
#print axioms RitPrimeDensity.admissibleClasses_card
#print axioms RitPrimeDensity.admissibleClasses_fraction
#print axioms RitPrimeDensity.primeFactorCount_le_size
#print axioms RitPrimeDensity.square_lift_from_eight
#print axioms RitPrimeDensity.quadratic_conductor_dvd_eight_mul
#print axioms RitPrimeDensity.conductor_dvd_twentyFour_of_no_large_prime
#print axioms RitPrimeDensity.sampling_budget
#print axioms RitPrimeDensity.sampler_densityHypothesis
#print axioms RitPrimeDensity.sampler_good_count
#print axioms RitPrimeDensity.sampler_amplification
#print axioms RitPrimeDensity.basicSampler_density
#print axioms RitPrimeDensity.basicSampler_error_of_detection_count
#print axioms RitPrimeDensity.admissibleCharacterDichotomy_of_largeConductorMean
#print axioms RitPrimeDensity.basicSampler_density_of_largeConductorMean
#print axioms RitPrimeDensity.admissible_character_sum_norm_le
#print axioms RitPrimeDensity.largeConductorMean
#print axioms RitPrimeDensity.admissibleCharacterDichotomy
#print axioms RitPrimeDensity.admissiblePrimeDensity_from_progressions
#print axioms RitPrimeDensity.basicSampler_density_from_progressions
