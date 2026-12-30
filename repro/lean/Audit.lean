import HypercubeAltitude.ExactQ8
import HypercubeAltitude.OrderedFlower
import HypercubeAltitude.LastEdge
import HypercubeAltitude

/-!
# 100% Axiom Audit for `HypercubeAltitude` (`192` Public Theorems: `152` Inherited + `11` `ExactCert.FarkasResolution` + `29` New)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib, zero `sorry`/`axiom`/`native_decide`/`bv_decide`/`by decide`/`unsafe`).
-/

-- Graph.lean
#print axioms HypercubeAltitude.sumFin_congr
#print axioms HypercubeAltitude.sumFin_const
#print axioms HypercubeAltitude.sumFin_add
#print axioms HypercubeAltitude.sumFin_le
#print axioms HypercubeAltitude.sumFin_mul_left
#print axioms HypercubeAltitude.sumFin_swap
#print axioms HypercubeAltitude.sumFin_ite_eq
#print axioms HypercubeAltitude.sumFin_le_of_eq_all
#print axioms HypercubeAltitude.exists_ge_of_sumFin_gt
#print axioms HypercubeAltitude.sumFin_add_split
#print axioms HypercubeAltitude.countFin_congr
#print axioms HypercubeAltitude.countFin_le_n
#print axioms HypercubeAltitude.sumFin_reindex
#print axioms HypercubeAltitude.SimpleGraph.sum_deg_eq_two_edgeCount
#print axioms HypercubeAltitude.SimpleGraph.sum_induced_eq_two_inducedEdges
#print axioms HypercubeAltitude.SimpleGraph.two_edgeCount_of_regular
#print axioms HypercubeAltitude.SimpleGraph.isK23Free_of_two_common_nbrs
#print axioms HypercubeAltitude.isIncTrail_tail
#print axioms HypercubeAltitude.isIncTrail_head_adj
#print axioms HypercubeAltitude.isIncTrail_take
#print axioms HypercubeAltitude.isIncPath_drop
#print axioms HypercubeAltitude.hasIncPath_mono
#print axioms HypercubeAltitude.altitude_ge_mono_k
#print axioms HypercubeAltitude.altitude_le_mono_k
#print axioms HypercubeAltitude.altitude_ge_subgraph
#print axioms HypercubeAltitude.altitude_ge_of_iso
#print axioms HypercubeAltitude.altitude_le_of_iso
#print axioms HypercubeAltitude.altitude_le_of_proper_weak_ordering

-- Hypercube.lean
#print axioms HypercubeAltitude.popcount_zero
#print axioms HypercubeAltitude.popcount_eq_rec
#print axioms HypercubeAltitude.popcount_two_mul
#print axioms HypercubeAltitude.popcount_two_mul_add_one
#print axioms HypercubeAltitude.popcount_pos
#print axioms HypercubeAltitude.pow2_pos
#print axioms HypercubeAltitude.bitAt_true_iff
#print axioms HypercubeAltitude.bitAt_false_iff
#print axioms HypercubeAltitude.bitAt_true_le
#print axioms HypercubeAltitude.bitAt_flipBit_self
#print axioms HypercubeAltitude.flipBit_flipBit
#print axioms HypercubeAltitude.flipBit_ne
#print axioms HypercubeAltitude.bitAt_flipBit_ne
#print axioms HypercubeAltitude.flipBit_lt
#print axioms HypercubeAltitude.flipBit_inj
#print axioms HypercubeAltitude.eq_of_all_bitAt_eq
#print axioms HypercubeAltitude.flipBit_comm
#print axioms HypercubeAltitude.popcount_flipBit_parity
#print axioms HypercubeAltitude.cubeGraph_adj_iff
#print axioms HypercubeAltitude.cubeGraph_adj_cubeNbr
#print axioms HypercubeAltitude.cubeGraph_regular
#print axioms HypercubeAltitude.cubeGraph_bipartite
#print axioms HypercubeAltitude.cubeGraph_unique_4cycle
#print axioms HypercubeAltitude.cubeGraph_k23free
#print axioms HypercubeAltitude.altitude_cube_mono_succ
#print axioms HypercubeAltitude.altitude_cube_mono
#print axioms HypercubeAltitude.flipBit_low
#print axioms HypercubeAltitude.flipBit_high

-- Harper.lean
#print axioms HypercubeAltitude.harperZeta_zero
#print axioms HypercubeAltitude.harperZeta_two_mul
#print axioms HypercubeAltitude.harperZeta_two_mul_add_one
#print axioms HypercubeAltitude.hart_superadd
#print axioms HypercubeAltitude.two_harperZeta_sub_mono
#print axioms HypercubeAltitude.two_harperZeta_ge_pred
#print axioms HypercubeAltitude.harper_edge_isoperimetric

-- Pedestrian.lean
#print axioms HypercubeAltitude.upd1_eq
#print axioms HypercubeAltitude.upd1_ne
#print axioms HypercubeAltitude.upd2_eq1
#print axioms HypercubeAltitude.upd2_eq2
#print axioms HypercubeAltitude.upd2_ne
#print axioms HypercubeAltitude.isRevIncTrail_cons_of_rankLt
#print axioms HypercubeAltitude.revTrailRankLt_cons
#print axioms HypercubeAltitude.isIncTrail_reverse_of_isRevIncTrail
#print axioms HypercubeAltitude.mem_finList
#print axioms HypercubeAltitude.finList_nodup
#print axioms HypercubeAltitude.sumFin_eq_finList_sum
#print axioms HypercubeAltitude.countFin_eq_filter_length
#print axioms HypercubeAltitude.mem_allUndirEdges
#print axioms HypercubeAltitude.allUndirEdges_nodup
#print axioms HypercubeAltitude.allUndirEdges_length
#print axioms HypercubeAltitude.length_le_inducedEdges_of_nodup
#print axioms HypercubeAltitude.sortedEdges_length
#print axioms HypercubeAltitude.mem_sortedEdges
#print axioms HypercubeAltitude.sortedEdges_isSortedByRank
#print axioms HypercubeAltitude.gkInit_inv
#print axioms HypercubeAltitude.gkStep_inv
#print axioms HypercubeAltitude.gkRun_inv
#print axioms HypercubeAltitude.gkRun_foldl_suffix
#print axioms HypercubeAltitude.pedInit_inv
#print axioms HypercubeAltitude.pedStep_inv
#print axioms HypercubeAltitude.pedRun_inv
#print axioms HypercubeAltitude.pedStep_doubleBlk_mono
#print axioms HypercubeAltitude.pedRun_foldl_doubleBlk_mono
#print axioms HypercubeAltitude.countFin_visited_eq_revPath_length
#print axioms HypercubeAltitude.pedestrian_double_blocked_ineq
#print axioms HypercubeAltitude.pedRun_visited_bounds_of_no_incPath
#print axioms HypercubeAltitude.pedRun_eq_gkRun_of_nodup
#print axioms HypercubeAltitude.double_blocked_at_mutual_first_repeat
#print axioms HypercubeAltitude.altitude_qd_harper_lb
#print axioms HypercubeAltitude.zero_slack_double_blocked_contradiction

-- ExactQ6.lean
#print axioms HypercubeAltitude.inducedEdges_eq_bipartite_cross
#print axioms HypercubeAltitude.bipartite_k23free_inducedEdges_le5
#print axioms HypercubeAltitude.bipartite_trail5_repeat
#print axioms HypercubeAltitude.bipartite_k23free_trail6_rigid
#print axioms HypercubeAltitude.bipartite_k23free_trail_len_le6
#print axioms HypercubeAltitude.exists_first_non_nodup_split
#print axioms HypercubeAltitude.isRevIncTrail_next_after_step
#print axioms HypercubeAltitude.partner_must_also_repeat_q6
#print axioms HypercubeAltitude.bipartite_k23free_6reg_altitude_ge_5
#print axioms HypercubeAltitude.altitude_q6_ge_5
#print axioms HypercubeAltitude.altitude_qd_ge_5_of_ge_6

-- ZeroSlackQ9.lean
#print axioms HypercubeAltitude.evalMask_zero
#print axioms HypercubeAltitude.evalMask_lt
#print axioms HypercubeAltitude.evalMask_flipBit_outside
#print axioms HypercubeAltitude.evalMask_take_of_lt
#print axioms HypercubeAltitude.evalMask_append_of_lt
#print axioms HypercubeAltitude.evalMask_flipBit_in
#print axioms HypercubeAltitude.evalMask_flipBit_fresh
#print axioms HypercubeAltitude.bitAt_evalMask_not_mem
#print axioms HypercubeAltitude.evalMask_inj
#print axioms HypercubeAltitude.q9Cert_valid
#print axioms HypercubeAltitude.checkKill_sound
#print axioms HypercubeAltitude.checkFutCert_sound
#print axioms HypercubeAltitude.cube_trail_q9_properties
#print axioms HypercubeAltitude.partner_must_also_repeat_q9
#print axioms HypercubeAltitude.altitude_q9_ge_6
#print axioms HypercubeAltitude.altitude_qd_ge_6_of_ge_9

-- UpperBounds.lean
#print axioms HypercubeAltitude.isIncTrail_of_getElem
#print axioms HypercubeAltitude.altitude_cartesian_subadd
#print axioms HypercubeAltitude.altitude_cube_subadd
#print axioms HypercubeAltitude.findDiffBit_eq
#print axioms HypercubeAltitude.altitude_cube_le_d
#print axioms HypercubeAltitude.checkQ4SymmProp_valid
#print axioms HypercubeAltitude.checkQ4NoPath4_valid
#print axioms HypercubeAltitude.altitude_q4_le_3
#print axioms HypercubeAltitude.altitude_qd_le_three_quarters
#print axioms HypercubeAltitude.bipartite_5reg_altitude_ge_4
#print axioms HypercubeAltitude.altitude_q0_exact
#print axioms HypercubeAltitude.altitude_q1_exact
#print axioms HypercubeAltitude.altitude_q2_exact
#print axioms HypercubeAltitude.altitude_q3_exact
#print axioms HypercubeAltitude.altitude_q4_exact
#print axioms HypercubeAltitude.altitude_q5_exact
#print axioms HypercubeAltitude.altitude_q6_exact
#print axioms HypercubeAltitude.altitude_q7_bracket
#print axioms HypercubeAltitude.altitude_q8_bracket
#print axioms HypercubeAltitude.altitude_q9_bracket
#print axioms HypercubeAltitude.altitude_q13_ge_7
#print axioms HypercubeAltitude.altitude_q18_ge_8
#print axioms HypercubeAltitude.altitude_q19_ge_9
#print axioms HypercubeAltitude.altitude_q22_ge_10

-- Barriers.lean
#print axioms HypercubeAltitude.flower_no_simple_7path
#print axioms HypercubeAltitude.single_trail_wall_k7
#print axioms HypercubeAltitude.class_ordering_linear_barrier
#print axioms HypercubeAltitude.altitude_qd_harper_last_edge
#print axioms HypercubeAltitude.harperZeta_jump_four_mul_add_three
#print axioms HypercubeAltitude.altitude_qd_harper_last_edge_infinite
#print axioms HypercubeAltitude.altitude_q12_ge_7
#print axioms HypercubeAltitude.altitude_q17_ge_8
#print axioms HypercubeAltitude.altitude_q21_ge_10
#print axioms HypercubeAltitude.extend_edge_list
#print axioms HypercubeAltitude.flower_stepKeys_nodup
#print axioms HypercubeAltitude.ordered_flower
#print axioms HypercubeAltitude.gk_charge
#print axioms HypercubeAltitude.gk_cube_trail_cap
#print axioms HypercubeAltitude.q8_no_trail_cap_six
#print axioms ExactCert.FarkasResolution.checks
#print axioms ExactCert.FarkasResolution.signs
#print axioms ExactCert.FarkasResolution.appendRes
#print axioms ExactCert.FarkasResolution.chain
#print axioms ExactCert.FarkasResolution.emptyClause
#print axioms ExactCert.FarkasResolution.linear
#print axioms ExactCert.FarkasResolution.dotZero
#print axioms ExactCert.FarkasResolution.transpose
#print axioms ExactCert.FarkasResolution.mono
#print axioms ExactCert.FarkasResolution.farkas
#print axioms ExactCert.FarkasResolution.concrete
#print axioms HypercubeAltitude.Fork.charge_bridge
#print axioms HypercubeAltitude.Fork.length_eq_of_sig_eq
#print axioms HypercubeAltitude.Fork.sig_take_eq_of_sig_eq
#print axioms HypercubeAltitude.Fork.sig_drop_eq_of_sig_eq
#print axioms HypercubeAltitude.Fork.left_eq_of_sig_eq
#print axioms HypercubeAltitude.Fork.right_eq_of_sig_eq
#print axioms HypercubeAltitude.Fork.budget_of_table
#print axioms HypercubeAltitude.Fork.verify_sound
#print axioms HypercubeAltitude.Fork.checked8
#print axioms HypercubeAltitude.Fork.matrix8
#print axioms HypercubeAltitude.Fork.ps8_eq
#print axioms HypercubeAltitude.Fork.sums8
#print axioms HypercubeAltitude.fork_degree_bound
#print axioms HypercubeAltitude.eliminate_degree
#print axioms HypercubeAltitude.altitude_qd_ge_6_of_ge_8
#print axioms HypercubeAltitude.altitude_q8_ge_6
#print axioms HypercubeAltitude.altitude_q8_exact
