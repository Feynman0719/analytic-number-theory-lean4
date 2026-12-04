import PrimeBlock0
import PrimeBlock1
import PrimeBlock2
import PrimeBlock3
import PrimeBlock4
import PrimeBlock5
import PrimeBlock6
import PrimeBlock7
import PrimeBlock8
import PrimeBlock9
import PrimeBlock10
import PrimeBlock11
import PrimeBlock12
import PrimeBlock13
import PrimeBlock14
import PrimeBlock15
import PrimeBlock16
import PrimeBlock17
import PrimeBlock18
import PrimeBlock19
import PrimeBlock20
import PrimeBlock21
import PrimeBlock22
import PrimeBlock23
import PrimeBlock24
import PrimeBlock25
import PrimeBlock26
import PrimeBlock27
import PrimeBlock28
import PrimeBlock29
import PrimeBlock30
import PrimeBlock31
import PrimeBlock32
import PrimeBlock33
import PrimeBlock34
import PrimeBlock35
import PrimeBlock36
namespace PrimeTail
theorem gap20000 (n : ℕ) (hb : primeAt n ≤ 20000) : gap n ≤ 52 := by
  have hp := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).two_le
  change 2 ≤ primeAt n at hp
  by_cases h0 : primeAt n < 593
  · exact cover_gap_from blockCheck0 n (by omega) (by omega)
  by_cases h1 : primeAt n < 1163
  · exact cover_gap_from blockCheck1 n (by omega) (by omega)
  by_cases h2 : primeAt n < 1721
  · exact cover_gap_from blockCheck2 n (by omega) (by omega)
  by_cases h3 : primeAt n < 2273
  · exact cover_gap_from blockCheck3 n (by omega) (by omega)
  by_cases h4 : primeAt n < 2803
  · exact cover_gap_from blockCheck4 n (by omega) (by omega)
  by_cases h5 : primeAt n < 3373
  · exact cover_gap_from blockCheck5 n (by omega) (by omega)
  by_cases h6 : primeAt n < 3931
  · exact cover_gap_from blockCheck6 n (by omega) (by omega)
  by_cases h7 : primeAt n < 4447
  · exact cover_gap_from blockCheck7 n (by omega) (by omega)
  by_cases h8 : primeAt n < 4969
  · exact cover_gap_from blockCheck8 n (by omega) (by omega)
  by_cases h9 : primeAt n < 5531
  · exact cover_gap_from blockCheck9 n (by omega) (by omega)
  by_cases h10 : primeAt n < 6089
  · exact cover_gap_from blockCheck10 n (by omega) (by omega)
  by_cases h11 : primeAt n < 6661
  · exact cover_gap_from blockCheck11 n (by omega) (by omega)
  by_cases h12 : primeAt n < 7211
  · exact cover_gap_from blockCheck12 n (by omega) (by omega)
  by_cases h13 : primeAt n < 7759
  · exact cover_gap_from blockCheck13 n (by omega) (by omega)
  by_cases h14 : primeAt n < 8293
  · exact cover_gap_from blockCheck14 n (by omega) (by omega)
  by_cases h15 : primeAt n < 8831
  · exact cover_gap_from blockCheck15 n (by omega) (by omega)
  by_cases h16 : primeAt n < 9343
  · exact cover_gap_from blockCheck16 n (by omega) (by omega)
  by_cases h17 : primeAt n < 9907
  · exact cover_gap_from blockCheck17 n (by omega) (by omega)
  by_cases h18 : primeAt n < 10433
  · exact cover_gap_from blockCheck18 n (by omega) (by omega)
  by_cases h19 : primeAt n < 10987
  · exact cover_gap_from blockCheck19 n (by omega) (by omega)
  by_cases h20 : primeAt n < 11549
  · exact cover_gap_from blockCheck20 n (by omega) (by omega)
  by_cases h21 : primeAt n < 12101
  · exact cover_gap_from blockCheck21 n (by omega) (by omega)
  by_cases h22 : primeAt n < 12671
  · exact cover_gap_from blockCheck22 n (by omega) (by omega)
  by_cases h23 : primeAt n < 13187
  · exact cover_gap_from blockCheck23 n (by omega) (by omega)
  by_cases h24 : primeAt n < 13697
  · exact cover_gap_from blockCheck24 n (by omega) (by omega)
  by_cases h25 : primeAt n < 14251
  · exact cover_gap_from blockCheck25 n (by omega) (by omega)
  by_cases h26 : primeAt n < 14783
  · exact cover_gap_from blockCheck26 n (by omega) (by omega)
  by_cases h27 : primeAt n < 15331
  · exact cover_gap_from blockCheck27 n (by omega) (by omega)
  by_cases h28 : primeAt n < 15859
  · exact cover_gap_from blockCheck28 n (by omega) (by omega)
  by_cases h29 : primeAt n < 16421
  · exact cover_gap_from blockCheck29 n (by omega) (by omega)
  by_cases h30 : primeAt n < 16931
  · exact cover_gap_from blockCheck30 n (by omega) (by omega)
  by_cases h31 : primeAt n < 17497
  · exact cover_gap_from blockCheck31 n (by omega) (by omega)
  by_cases h32 : primeAt n < 18041
  · exact cover_gap_from blockCheck32 n (by omega) (by omega)
  by_cases h33 : primeAt n < 18593
  · exact cover_gap_from blockCheck33 n (by omega) (by omega)
  by_cases h34 : primeAt n < 19087
  · exact cover_gap_from blockCheck34 n (by omega) (by omega)
  by_cases h35 : primeAt n < 19609
  · exact cover_gap_from blockCheck35 n (by omega) (by omega)
  by_cases h36 : primeAt n < 20029
  · exact cover_gap_from blockCheck36 n (by omega) (by omega)
  omega
end PrimeTail
