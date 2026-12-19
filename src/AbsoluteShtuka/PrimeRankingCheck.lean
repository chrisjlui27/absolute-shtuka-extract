import AbsoluteShtuka.PrimeRanking

/-! Axiom report for the prime-ranking file (output: reports/prime-ranking/check-output.txt). -/

open AbsoluteShtuka.PrimeRanking

#check @PrimeRankingDegree
#print axioms PrimeRankingDegree.budget
#print axioms PrimeRankingDegree.card_bad_mul_le
#print axioms PrimeRankingDegree.exists_good_prime
#print axioms ofArakelovDegree
#print axioms release_budget
#print axioms syl_det
#print axioms classicalDefect_ne_zero_iff
#print axioms bad_prime_is_ranked
#print axioms criterion_prime_unranked
