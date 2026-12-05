# Two independent digit checks for powers of two

All 141,295 reported survivors have a 2 among the first 27 trits from the left. Independently, all have a 2 among the first 102 trits from the right. Both maxima are attained.

Assuming the sieve enumerates every survivor, this covers all 450,283,905,890,997,363 even exponents from 26588814358957503287788 through 26589714926769285282512 inclusive. Each exponent discarded by the initial sieve already has a 2 in its lowest 72 trits. Every odd exponent has units trit 2 since 2 is congruent to minus one modulo 3.

## Coverage and reproducibility

Run `python ends.py [directory]` beside the 128 completed part files, or pass their directory. Each exponent has the form `n = 3^47 + 1 + 2(r + 3^23 u)`, with `0 <= r < 3^23` and `0 <= u < 3^14`.

The verifier rebuilds the 2,048 depth-12 prefixes by direct modular powers in traversal order. It checks each row's partition, bounds and uniqueness, each job's completion record and the expected leaf and visit counts. These checks detect incomplete files and many transcription errors. Completeness of the sieve itself depends on its enumeration argument and implementation.

| Stage | Count |
| --- | ---: |
| Completed jobs | 128 |
| Depth-24 leaves | 8,388,608 |
| Lower words visited | 34,359,738,368 |
| Clean through 48 low trits, as counted by the sieve | 2,383,424,653 |
| Clean through 72 low trits, checked individually | 141,295 |
| Lacking a leading witness after verification | 0 |
| Lacking a trailing witness after verification | 0 |

SHA-256 of decimal survivor exponents, one per line with LF, in ascending job order and then numerical order within each job

`06d63015bfaeff3b9dbd6deac81a04867a4f6d2d18326f7d68427a0ac21db5a4`

## Why the digit checks are exact

For each reported exponent the verifier computes `pow(2,n,3**72)` and checks every trit of the residue. A second modular power starts at 180 trits and supplies the first 2 from the units end. Its residue must agree with the first modulo `3^72`. Omitted leading zeroes in a residue cannot affect the first 2 from the right.

For the leading digits, store an interval `[a,b] * 3^e`. All endpoints are nonnegative integers. Multiplication multiplies the two lower endpoints and the two upper endpoints, and adds the exponents of 3. To discard k trits, divide the lower product by `3^k` rounding down, divide the upper product rounding up, and increase the scale exponent by k. This preserves containment. Starting from exact powers 1 and 2, repeated multiplication thus encloses each cached power and finally the whole power.

Comparisons with integer powers of 3 give both endpoint lengths. Only equal lengths and equal full prefixes certify a prefix, since every integer between the endpoints then shares it. The verifier increases precision if either comparison fails and extends a clean prefix if needed. The longest prefix checked was 72 trits. The maximum working precision setting was 152 trits.

## Extremal witnesses

Positions start at 1 at the indicated end. In a tie the example uses the smallest exponent. The digit strings are written most significant first.

From the left, position **27** occurs 4 time(s). For `n = 26588944908149231220362`, the expansion has 16,775,756,458,623,652,453,395 trits and begins with

`111110101100110100101000112000020022121202210110021122000202120000210002`

From the right, position **102** occurs 1 time(s). For `n = 26588970359555721634784`, the expansion ends with

`210101011110011100000001011101101001010110000000010000110000000110110010001111101101100000101110001011`

## First occurrence among the reported survivors

Each pair of columns gives an independent histogram. Positions with zero count are omitted.

| From left | Count | From right | Count |
| ---: | ---: | ---: | ---: |
| 1 | 52,258 | 73 | 47,254 |
| 2 | 23,349 | 74 | 31,401 |
| 3 | 19,948 | 75 | 20,870 |
| 4 | 14,860 | 76 | 13,801 |
| 5 | 10,278 | 77 | 9,238 |
| 6 | 6,830 | 78 | 6,276 |
| 7 | 4,635 | 79 | 4,187 |
| 8 | 3,064 | 80 | 2,839 |
| 9 | 2,048 | 81 | 1,840 |
| 10 | 1,320 | 82 | 1,265 |
| 11 | 926 | 83 | 782 |
| 12 | 585 | 84 | 542 |
| 13 | 392 | 85 | 332 |
| 14 | 262 | 86 | 245 |
| 15 | 171 | 87 | 144 |
| 16 | 132 | 88 | 100 |
| 17 | 83 | 89 | 72 |
| 18 | 58 | 90 | 31 |
| 19 | 29 | 91 | 27 |
| 20 | 22 | 92 | 16 |
| 21 | 12 | 93 | 8 |
| 22 | 11 | 94 | 7 |
| 23 | 9 | 95 | 1 |
| 24 | 6 | 96 | 6 |
| 25 | 2 | 97 | 2 |
| 26 | 1 | 98 | 4 |
| 27 | 4 | 99 | 1 |
|  |  | 100 | 1 |
|  |  | 101 | 2 |
|  |  | 102 | 1 |

## Trading leading digits for trailing digits

For each suffix length of at least 72, the smallest sufficient prefix length is the largest left position among survivors whose right position exceeds that suffix length, or zero if none remain. The table shows only the rows where this bound improves, including the starting row. Minimality uses the exhibited survivors. Sufficiency on the entire interval also uses sieve completeness.

| Suffix length | Required prefix length | Remaining after suffix |
| ---: | ---: | ---: |
| 72 | 27 | 141,295 |
| 77 | 25 | 18,731 |
| 79 | 20 | 8,268 |
| 84 | 18 | 1,000 |
| 87 | 14 | 279 |
| 100 | 9 | 3 |
| 101 | 5 | 1 |
| 102 | 0 | 0 |
