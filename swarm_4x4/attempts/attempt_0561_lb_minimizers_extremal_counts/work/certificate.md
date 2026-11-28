# Rounded mixed-cover supply certificate

Write P for exact essential products, D for distinct operand directions, K for the clean frequency count, I for the mixed injection count, and U_S = S + M_S + N_0 + d. Here N_S and M_S count respectively the nonmultiplication and multiplication reads of pure sources above S, and d counts cancellation reads.

| Established inequality | Multiplier |
| --- | ---: |
| K + 2 U_S - 2 D - I ≥ 32, from MixedSupply.program_budget | 5 |
| 4 D + 8 P - 5 K ≥ 485, from the same theorem in the small-product or visibility branch | 1 |

The sum is 10 U_S + 8 P - 6 D - 5 I ≥ 645. For fixed integer P, D and I, integer U_S is at least ceil((645 + 6 D + 5 I - 8 P)/10). Setting I to zero gives a weaker necessary bound, sufficient for the two separated rows.

For 1 ≤ S ≤ 16 use the exact read split R_S = N_S + M_S + Q_S + E_S, together with N_S + c ≥ 32 - S and Q_S + E_S ≥ 17 - S. They give U_S ≤ R_S + N_0 + d + c + 3 S - 49. For S = 25 use Q_S + E_S ≥ 0, giving U_25 ≤ R_25 + N_0 + d + c + 18. The small-product versions of these implications are checked in RoundedSupply.lean.

Rows 91 and 95 both have P=36, D=51. Their rational floor is 663/10 and the rounded floor is 67. Both have supply 66 at four cells and a supply upper bound of 66 at nine cells. They are already excluded by the later physical census. The rounded floors for the four latest profiles are 64 at (P,D)=(37,48) and 62 at (38,46). All four still achieve 448 in the expanded count model.

Run from the attempt directory with PYTHONDONTWRITEBYTECODE=1 and ../../.venv/bin/python. work/rounded_supply.py writes the multiplier and archived-row checks to work/supply.json. work/search.py enumerates supports through size three, denominators 2 through 4 and reduced positive weights below each denominator. work/census.py compares the projected, rounded, and expanded model minima and records the surviving count tuples.
