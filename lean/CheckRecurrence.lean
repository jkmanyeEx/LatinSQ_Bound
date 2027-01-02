import LatinSquareBound

/- Run with lake env lean CheckRecurrence.lean after lake build.
   Premises and kernel dependencies answer separate questions. -/
open LatinSquareBound LatinSquareBound.Recurrence

#check Cut.contraction_sq
#check component_profile
#check bootstrap_strict
#check residual_profile
#check target_attained
#check rectangle_values
#check rectangle_attained
#check cut_saving
#check global_bound
#check exact_maximum
#check maximum_step
#print InitialCases
#print GraphInputs
#print CutData
#print MatchingEstimates
#print axioms Cut.contraction_sq
#print axioms component_profile
#print axioms residual_profile
#print axioms bootstrap_strict
#print axioms joined
#print axioms target_attained
#print axioms rectangle_values
#print axioms rectangle_attained
#print axioms double_counts
#print axioms five_doubles
#print axioms star_exceptions
#print axioms local_bounds
#print axioms cut_saving
#print axioms global_bound
#print axioms exact_maximum
#print axioms maximum_step

-- The following declarations both construct and consume the earlier hypotheses.
#print Bregman
#print Ivanov
#print McKayWanless
#print mwTable
#print target
#print maximum
#check cubic
#check rows
#check four
#check ordered_count
#check seeds
#check Glue.factor_data
#check Glue.factor_cut
#check Glue.matching_cut
#check doubles_of_matching
#check connected_strict
#check cut_data_of_matching
#check star_bound
#check forced_mass
#check one_weight
#check matching_estimates
#check graph_inputs
#check Certified.appended_count
#check Certified.completion_count
#check Main.earlier
#check Main.inputs
#check Main.connected_rate
#check Main.weighted_maximum
#check Main.weighted_step
#check Main.exact_maximum
#check Main.maximum_step
#check Main.extremal_unique
#check Main.rectangle_maximum
#check Main.prefix_bound
#check Main.square_bound
#print axioms rows
#print axioms four
#print axioms cubic
#print axioms ordered_count
#print axioms seeds
#print axioms Glue.factor_data
#print axioms Glue.factor_cut
#print axioms Glue.matching_cut
#print axioms doubles_of_matching
#print axioms connected_strict
#print axioms cut_data_of_matching
#print axioms star_bound
#print axioms forced_mass
#print axioms one_weight
#print axioms matching_estimates
#print axioms graph_inputs
#print axioms Certified.appended_count
#print axioms Certified.completion_count
#print axioms Main.earlier
#print axioms Main.inputs
#print axioms Main.connected_rate
#print axioms Main.weighted_maximum
#print axioms Main.weighted_step
#print axioms Main.exact_maximum
#print axioms Main.maximum_step
#print axioms Main.extremal_unique
#print axioms Main.rectangle_maximum
#print axioms Main.prefix_bound
#print axioms Main.square_bound
