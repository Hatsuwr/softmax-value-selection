module

public import P15F.Gap
public import P15F.Greedy

public import P15H.Transfer
public import P15Q.Promise
public import P15G.Reduction
public import P15X.Partition
public import P15X.Certificate
public import P15S.Splitting

/- Statements of the selected declarations, followed by their axiom reports. -/
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.proofs true
#check P15G.Clauses.assign_sign
#check P15G.Clauses.clause_sum
#check P15G.Clauses.complete
#check P15G.Clauses.count_eq
#check P15G.Clauses.false_lit
#check P15G.Clauses.key_denominator
#check P15G.Clauses.keys_bounded
#check P15G.Clauses.length_eq
#check P15G.Clauses.no
#check P15G.Clauses.sat_iff_sol
#check P15G.Clauses.sat_to_sol
#check P15G.Clauses.sol_to_sat
#check P15G.Clauses.supports_size
#check P15G.Clauses.value_denominator
#check P15G.Clauses.var_sum
#check P15G.Clauses.yes
#check P15G.anchor_rem
#check P15G.axis_delta
#check P15G.axis_den
#check P15G.axis_dot
#check P15G.axis_size
#check P15G.axis_slack
#check P15G.axis_witness
#check P15G.cell_le
#check P15G.cell_mul
#check P15G.exp_le_two
#check P15G.full_mask_gap
#check P15G.incidence_bounded
#check P15G.incidence_lower
#check P15G.incidence_no
#check P15G.incidence_yes
#check P15G.item_rem
#check P15G.item_upper
#check P15G.restrict_sum
#check P15G.scale_spec
#check P15G.score_lower
#check P15G.score_rem
#check P15G.separation
#check P15G.slack_le_sq
#check P15G.slope_lower
#check P15G.solvable_iff
#check P15G.total_abs
#check P15H.bounded
#check P15H.column_sum
#check P15H.count_le
#check P15H.delta_le
#check P15H.failed_delta_sq
#check P15H.no_error
#check P15H.represent_signs
#check P15H.restrict_column
#check P15H.split_delta
#check P15H.unsplit_sq
#check P15H.upper_scale
#check P15H.yes_error
#check P15L.bank_energy
#check P15L.excess_lower
#check P15L.item_energy
#check P15L.item_logit
#check P15L.linear_term
#check P15L.logits_small
#check P15L.lower
#check P15L.signed_witness
#check P15L.vector_den
#check P15L.vector_query
#check P15L.vector_remainder
#check P15Q.compact_queries
#check P15Q.continuous_output
#check P15Q.delta_attained
#check P15Q.delta_nonneg
#check P15Q.minimizer_exists
#check P15Q.optimum_attained
#check P15Q.promise_test
#check P15Q.quantitative
#check P15Q.worst_attained
#check P15S.Z_expand
#check P15S.Z_shift
#check P15S.align_hit
#check P15S.align_mass
#check P15S.aligned
#check P15S.anchor_size
#check P15S.assignment_test
#check P15S.binary_code
#check P15S.budget_Z
#check P15S.budget_ball
#check P15S.cap_lower
#check P15S.cap_upper
#check P15S.coeff_bound
#check P15S.col_bound
#check P15S.compare_above
#check P15S.compare_below
#check P15S.cosh_nondec
#check P15S.dc
#check P15S.den_lower
#check P15S.dir_abs
#check P15S.dir_mul
#check P15S.ds
#check P15S.en_nonneg
#check P15S.encode
#check P15S.factor_le
#check P15S.factor_nn
#check P15S.first_order
#check P15S.gap_witness
#check P15S.groupZ
#check P15S.grouped
#check P15S.half_sinh
#check P15S.linear_abs
#check P15S.linear_size
#check P15S.loss_eq
#check P15S.match_cost
#check P15S.match_expansion
#check P15S.match_major
#check P15S.match_value
#check P15S.matching_units
#check P15S.mirror_lower
#check P15S.odd_rem
#check P15S.phi_budget
#check P15S.phi_global
#check P15S.phi_items
#check P15S.phi_sinh
#check P15S.phi_small
#check P15S.point_abs
#check P15S.positiveZ
#check P15S.prod_sinh
#check P15S.pulse_Z
#check P15S.pulse_ratio
#check P15S.pulse_small
#check P15S.ratio_abs
#check P15S.ratio_le_K
#check P15S.ratio_lower
#check P15S.ratio_upper
#check P15S.reflected
#check P15S.replace_den
#check P15S.replace_score
#check P15S.residual_identity
#check P15S.self_sinh
#check P15S.shift_base
#check P15S.sinh_bound
#check P15S.sinh_rem
#check P15S.sinh_scale
#check P15S.small_neg
#check P15S.small_zero
#check P15S.splitting_no
#check P15S.splitting_yes
#check P15S.test_nonempty
#check P15S.total_bad
#check P15S.total_ball
#check P15S.total_global
#check P15S.yes_bound
#check P15U.accepted_upper
#check P15U.column_rounding
#check P15U.cosh_quadratic
#check P15U.den_lower
#check P15U.error_eq
#check P15U.excess_upper
#check P15U.gridScale_bound
#check P15U.grouped_eq
#check P15U.max_coordinate
#check P15U.rounded_complete
#check P15U.rounding_transfer
#check P15U.slack_lower
#check P15U.upper
#check P15U.witness_score_bound
#check P15U.witness_score_linear
#check P15U.witness_upper
#check P15X.acceptable_iff
#check P15X.allowed_words
#check P15X.axis_squared
#check P15X.balance_of_axis
#check P15X.balance_of_ball
#check P15X.bits_cast
#check P15X.cut_iff
#check P15X.den_pos
#check P15X.dot_axis
#check P15X.expanded_binary
#check P15X.feasible_iff
#check P15X.fits_iff
#check P15X.grouped_binary
#check P15X.grouped_expanded
#check P15X.key_squared
#check P15X.num_eq
#check P15X.num_half
#check P15X.output_minus
#check P15X.output_original
#check P15X.output_plus
#check P15X.partition_iff
#check P15X.phi_dot
#check P15X.phi_nonneg
#check P15X.phi_sum
#check P15X.rational_iff
#check P15X.row_count
#check P15X.row_feasible_iff
#check P15X.scalarKeys_bounded
#check P15X.scalarKeys_rat
#check P15X.score_deriv
#check P15X.score_forced
#check P15X.slack_axis
#check P15X.slack_deriv
#check P15X.sum_rows
#check P15X.sum_weights
#check P15X.weighted_original
#check P15X.weighted_score
#check P15X.witness_binary
#check P15X.witness_fits
#check P15X.witness_score
#check P15X.words_allowed
#check P15F.assignment_bound
#check P15F.block_bound
#check P15F.block_gap
#check P15F.block_range
#check P15F.block_zero
#check P15F.charge_energy
#check P15F.charge_one
#check P15F.charge_total
#check P15F.count_bounds
#check P15F.decode
#check P15F.exp_range
#check P15F.extract_sign
#check P15F.four_assignment
#check P15F.four_gradient
#check P15F.four_no
#check P15F.four_yes
#check P15F.gap_witness
#check P15F.gradient_self
#check P15F.incidence_bound
#check P15F.incidence_exchange
#check P15F.linear_formula
#check P15F.long_assignment
#check P15F.long_gap
#check P15F.long_no
#check P15F.long_nonneg
#check P15F.long_offset
#check P15F.long_realize
#check P15F.long_valid
#check P15F.long_yes
#check P15F.loss_div
#check P15F.mass_bounds
#check P15F.no_bound
#check P15F.path_constant
#check P15F.path_nonneg
#check P15F.path_repeat
#check P15F.projection_energy
#check P15F.realize
#check P15F.residual_bound
#check P15F.scaled_gradient
#check P15F.scores_bound
#check P15F.scores_nonneg
#check P15F.separation
#check P15F.signed_sum
#check P15F.small_block
#check P15F.small_scale
#check P15F.small_scores
#check P15F.taylor_bound
#check P15F.witness
#check P15F.yes_bound
#check P15F.difference_eq
#check P15F.evaluation_eq
#check P15F.greedy_energy
#check P15F.greedy_length
#check P15F.greedy_query
#check P15F.greedy_step
#check P15F.greedy_variance
#check P15F.increment
#check P15F.integral_down
#check P15F.variance_bound

#print axioms P15G.Clauses.assign_sign
#print axioms P15G.Clauses.clause_sum
#print axioms P15G.Clauses.complete
#print axioms P15G.Clauses.count_eq
#print axioms P15G.Clauses.false_lit
#print axioms P15G.Clauses.key_denominator
#print axioms P15G.Clauses.keys_bounded
#print axioms P15G.Clauses.length_eq
#print axioms P15G.Clauses.no
#print axioms P15G.Clauses.sat_iff_sol
#print axioms P15G.Clauses.sat_to_sol
#print axioms P15G.Clauses.sol_to_sat
#print axioms P15G.Clauses.supports_size
#print axioms P15G.Clauses.value_denominator
#print axioms P15G.Clauses.var_sum
#print axioms P15G.Clauses.yes
#print axioms P15G.anchor_rem
#print axioms P15G.axis_delta
#print axioms P15G.axis_den
#print axioms P15G.axis_dot
#print axioms P15G.axis_size
#print axioms P15G.axis_slack
#print axioms P15G.axis_witness
#print axioms P15G.cell_le
#print axioms P15G.cell_mul
#print axioms P15G.exp_le_two
#print axioms P15G.full_mask_gap
#print axioms P15G.incidence_bounded
#print axioms P15G.incidence_lower
#print axioms P15G.incidence_no
#print axioms P15G.incidence_yes
#print axioms P15G.item_rem
#print axioms P15G.item_upper
#print axioms P15G.restrict_sum
#print axioms P15G.scale_spec
#print axioms P15G.score_lower
#print axioms P15G.score_rem
#print axioms P15G.separation
#print axioms P15G.slack_le_sq
#print axioms P15G.slope_lower
#print axioms P15G.solvable_iff
#print axioms P15G.total_abs
#print axioms P15H.bounded
#print axioms P15H.column_sum
#print axioms P15H.count_le
#print axioms P15H.delta_le
#print axioms P15H.failed_delta_sq
#print axioms P15H.no_error
#print axioms P15H.represent_signs
#print axioms P15H.restrict_column
#print axioms P15H.split_delta
#print axioms P15H.unsplit_sq
#print axioms P15H.upper_scale
#print axioms P15H.yes_error
#print axioms P15L.bank_energy
#print axioms P15L.excess_lower
#print axioms P15L.item_energy
#print axioms P15L.item_logit
#print axioms P15L.linear_term
#print axioms P15L.logits_small
#print axioms P15L.lower
#print axioms P15L.signed_witness
#print axioms P15L.vector_den
#print axioms P15L.vector_query
#print axioms P15L.vector_remainder
#print axioms P15Q.compact_queries
#print axioms P15Q.continuous_output
#print axioms P15Q.delta_attained
#print axioms P15Q.delta_nonneg
#print axioms P15Q.minimizer_exists
#print axioms P15Q.optimum_attained
#print axioms P15Q.promise_test
#print axioms P15Q.quantitative
#print axioms P15Q.worst_attained
#print axioms P15S.Z_expand
#print axioms P15S.Z_shift
#print axioms P15S.align_hit
#print axioms P15S.align_mass
#print axioms P15S.aligned
#print axioms P15S.anchor_size
#print axioms P15S.assignment_test
#print axioms P15S.binary_code
#print axioms P15S.budget_Z
#print axioms P15S.budget_ball
#print axioms P15S.cap_lower
#print axioms P15S.cap_upper
#print axioms P15S.coeff_bound
#print axioms P15S.col_bound
#print axioms P15S.compare_above
#print axioms P15S.compare_below
#print axioms P15S.cosh_nondec
#print axioms P15S.dc
#print axioms P15S.den_lower
#print axioms P15S.dir_abs
#print axioms P15S.dir_mul
#print axioms P15S.ds
#print axioms P15S.en_nonneg
#print axioms P15S.encode
#print axioms P15S.factor_le
#print axioms P15S.factor_nn
#print axioms P15S.first_order
#print axioms P15S.gap_witness
#print axioms P15S.groupZ
#print axioms P15S.grouped
#print axioms P15S.half_sinh
#print axioms P15S.linear_abs
#print axioms P15S.linear_size
#print axioms P15S.loss_eq
#print axioms P15S.match_cost
#print axioms P15S.match_expansion
#print axioms P15S.match_major
#print axioms P15S.match_value
#print axioms P15S.matching_units
#print axioms P15S.mirror_lower
#print axioms P15S.odd_rem
#print axioms P15S.phi_budget
#print axioms P15S.phi_global
#print axioms P15S.phi_items
#print axioms P15S.phi_sinh
#print axioms P15S.phi_small
#print axioms P15S.point_abs
#print axioms P15S.positiveZ
#print axioms P15S.prod_sinh
#print axioms P15S.pulse_Z
#print axioms P15S.pulse_ratio
#print axioms P15S.pulse_small
#print axioms P15S.ratio_abs
#print axioms P15S.ratio_le_K
#print axioms P15S.ratio_lower
#print axioms P15S.ratio_upper
#print axioms P15S.reflected
#print axioms P15S.replace_den
#print axioms P15S.replace_score
#print axioms P15S.residual_identity
#print axioms P15S.self_sinh
#print axioms P15S.shift_base
#print axioms P15S.sinh_bound
#print axioms P15S.sinh_rem
#print axioms P15S.sinh_scale
#print axioms P15S.small_neg
#print axioms P15S.small_zero
#print axioms P15S.splitting_no
#print axioms P15S.splitting_yes
#print axioms P15S.test_nonempty
#print axioms P15S.total_bad
#print axioms P15S.total_ball
#print axioms P15S.total_global
#print axioms P15S.yes_bound
#print axioms P15U.accepted_upper
#print axioms P15U.column_rounding
#print axioms P15U.cosh_quadratic
#print axioms P15U.den_lower
#print axioms P15U.error_eq
#print axioms P15U.excess_upper
#print axioms P15U.gridScale_bound
#print axioms P15U.grouped_eq
#print axioms P15U.max_coordinate
#print axioms P15U.rounded_complete
#print axioms P15U.rounding_transfer
#print axioms P15U.slack_lower
#print axioms P15U.upper
#print axioms P15U.witness_score_bound
#print axioms P15U.witness_score_linear
#print axioms P15U.witness_upper
#print axioms P15X.acceptable_iff
#print axioms P15X.allowed_words
#print axioms P15X.axis_squared
#print axioms P15X.balance_of_axis
#print axioms P15X.balance_of_ball
#print axioms P15X.bits_cast
#print axioms P15X.cut_iff
#print axioms P15X.den_pos
#print axioms P15X.dot_axis
#print axioms P15X.expanded_binary
#print axioms P15X.feasible_iff
#print axioms P15X.fits_iff
#print axioms P15X.grouped_binary
#print axioms P15X.grouped_expanded
#print axioms P15X.key_squared
#print axioms P15X.num_eq
#print axioms P15X.num_half
#print axioms P15X.output_minus
#print axioms P15X.output_original
#print axioms P15X.output_plus
#print axioms P15X.partition_iff
#print axioms P15X.phi_dot
#print axioms P15X.phi_nonneg
#print axioms P15X.phi_sum
#print axioms P15X.rational_iff
#print axioms P15X.row_count
#print axioms P15X.row_feasible_iff
#print axioms P15X.scalarKeys_bounded
#print axioms P15X.scalarKeys_rat
#print axioms P15X.score_deriv
#print axioms P15X.score_forced
#print axioms P15X.slack_axis
#print axioms P15X.slack_deriv
#print axioms P15X.sum_rows
#print axioms P15X.sum_weights
#print axioms P15X.weighted_original
#print axioms P15X.weighted_score
#print axioms P15X.witness_binary
#print axioms P15X.witness_fits
#print axioms P15X.witness_score
#print axioms P15X.words_allowed
#print axioms P15F.assignment_bound
#print axioms P15F.block_bound
#print axioms P15F.block_gap
#print axioms P15F.block_range
#print axioms P15F.block_zero
#print axioms P15F.charge_energy
#print axioms P15F.charge_one
#print axioms P15F.charge_total
#print axioms P15F.count_bounds
#print axioms P15F.decode
#print axioms P15F.exp_range
#print axioms P15F.extract_sign
#print axioms P15F.four_assignment
#print axioms P15F.four_gradient
#print axioms P15F.four_no
#print axioms P15F.four_yes
#print axioms P15F.gap_witness
#print axioms P15F.gradient_self
#print axioms P15F.incidence_bound
#print axioms P15F.incidence_exchange
#print axioms P15F.linear_formula
#print axioms P15F.long_assignment
#print axioms P15F.long_gap
#print axioms P15F.long_no
#print axioms P15F.long_nonneg
#print axioms P15F.long_offset
#print axioms P15F.long_realize
#print axioms P15F.long_valid
#print axioms P15F.long_yes
#print axioms P15F.loss_div
#print axioms P15F.mass_bounds
#print axioms P15F.no_bound
#print axioms P15F.path_constant
#print axioms P15F.path_nonneg
#print axioms P15F.path_repeat
#print axioms P15F.projection_energy
#print axioms P15F.realize
#print axioms P15F.residual_bound
#print axioms P15F.scaled_gradient
#print axioms P15F.scores_bound
#print axioms P15F.scores_nonneg
#print axioms P15F.separation
#print axioms P15F.signed_sum
#print axioms P15F.small_block
#print axioms P15F.small_scale
#print axioms P15F.small_scores
#print axioms P15F.taylor_bound
#print axioms P15F.witness
#print axioms P15F.yes_bound
#print axioms P15F.difference_eq
#print axioms P15F.evaluation_eq
#print axioms P15F.greedy_energy
#print axioms P15F.greedy_length
#print axioms P15F.greedy_query
#print axioms P15F.greedy_step
#print axioms P15F.greedy_variance
#print axioms P15F.increment
#print axioms P15F.integral_down
#print axioms P15F.variance_bound
