import Target
import CLBridge
import CLCompare
import CLAFinal

-- Callan and Mansour, Integers 23 (2023), A78, Conjecture 1, Class 207.
-- Ma, Mansour and Zhang, arXiv 2611.21657, Theorem 1, give the equality.
-- We use finite polynomial identities over truncated rings. The direct
-- active-site weights on A avoid a separate bijection. On B the finite
-- recurrence in CLBCert replaces the infinite product summation.
theorem wishpool_solution : wishpool_target_prop := by
  apply C207.bridge
  apply C207.compare_counts
  intro R _ _ N q z r hq hz0 hz hr
  exact C207.a_final hq hz0 hz hr
