# Covering codes

The sections below are on ternary codes, q = 3, except the last, [Binary, quaternary and quinary codes](#binary-quaternary-and-quinary-codes).

## Classical and direct-sum constructions

Each of these reaches the record size.

- The ternary Hamming codes of lengths 4 and 13 (K3(4,1) = 9, K3(13,1) = 3^10) and the ternary Golay code (K3(11,2) = 729), and their direct sums with all of GF(3)^m (K3(5,1), K3(14,1), K3(12,2) to K3(14,2)).
- Direct sums with repetition codes, whose covering radius is m - ceil(m/3): K3(8,3) <= 27, K3(11,5) <= 27, K3(14,7) <= 27, K3(8,4) <= 9, K3(14,8) <= 9, K3(11,6) <= 9, and two Hamming codes for K3(8,2) <= 81.
- Amalgamated direct sums (K3(n1 + n2 - 1, R1 + R2) <= K3(n1,R1) K3(n2,R2) / 3), which by size alone would give most of the R >= 3 records from smaller codes, failed for every choice of coordinates and relabeling tried, with the Hamming code of length 4, the codes for R = 0 and the three-word repetition codes as one factor. Ternary codes are often not normal, which the construction needs; normal codes for the other factor would have to be found first.

## Codes from the literature

Checked as printed or rebuilt from the constructions given there:

- van Laarhoven, Aarts, van Lint and Wille's codes for K3(6,1) <= 73, K3(7,1) <= 186 and K3(8,1) <= 486, as transcribed in Florath's CoveringCodes library (florath-2026). The paper prints them as Fig. 1, Fig. 2 and a matrix-method S and A.
- Östergård (1994), matrix method: K3(11,1) <= 9477 and K3(12,1) <= 27702.
- Di Pasquale and Östergård (2003): K3(9,1) <= 1269, from orbit representatives under a group of order 648.
- Östergård and Hämäläinen (1997), Table 3 (the 73-word code of length 6, in their compressed notation) and Table 5 (its partition): K3(9,2) <= 219, blockwise with the punctured Hamming code (their Theorem 13). Their construction b5 gives K3(13,3) <= 1215, from the Golay code split by coordinate sum and the code {000, 111, 122, 212, 221}.
- The same Theorem 13, with the Golay code split by coordinate sum as code B, also gives K3(14,3) <= 2187 (the Hamming code of length 4 as code A) and K3(14,4) <= 729 (the repetition code of length 4 as code A), both linear. The paper's table stops at length 13 and credits these bounds to Östergård (1991, 1992), which wasn't read. With the roles swapped, the punctured Golay code as A and the Hamming or repetition code as B, no assignment of classes worked, and neither did their amalgamated direct sums with the Golay code.
- Bertolo, Östergård and Weakley (2004), Example 3.5: K3(10,2) <= 555, from the 183-word near-covering of length 7 and the partition printed there. The paper doesn't give the length-3 codes or the six extra words. The translates of {000, 111, 222}, with 00000 22 followed by 000 and by 111 and likewise for 11111 and 22222, work.
- Kéri and Östergård (2007), Theorem 15: K3(13,6) <= 36, the normal K3(10,4) <= 36 code printed there with its last coordinate repeated three more times.
- Not reproduced from the papers, which weren't available: K3(9,3) <= 54 (a (3,6,18)2 code and partition in Östergård 1991) and K3(13,5) <= 108 (Östergård 1999, Theorem 5). Codes of the same forms were found by search instead; see [Blockwise codes found by annealing on the block conditions](#blockwise-codes-found-by-annealing-on-the-block-conditions).

## Simulated annealing on the codewords

Pick an uncovered word, move a random codeword into its ball, Metropolis on the number of uncovered words. Each took seconds: K3(3,1) <= 5, K3(5,2) <= 8, K3(6,2) <= 17, K3(7,2) <= 34, K3(6,3) <= 6, K3(7,3) <= 12, and K3(9,5) <= 6. K3(6,1) <= 73 took about a minute.

It falls short at larger sizes. For K3(9,3) <= 54 and K3(10,3) <= 105 (3 * 10^7 steps per seed) it ended with hundreds of words uncovered, and with moves of single coordinates added it didn't find K3(9,5) <= 6 at 2 * 10^4 steps. With 10^6 steps it didn't reach K3(10,5) <= 12 (at best 239 words uncovered) or K3(11,5) <= 27 (at best 55). Picking a random codeword to move is too blunt for these sizes.

## Matrix method (unions of cosets)

A set S of M syndromes and an r x n parity-check matrix H, such that every syndrome is a syndrome of S plus a sum of at most R multiples of columns of H. Simulated annealing over both S and the columns of H, minimizing the number of syndromes not covered, with r chosen so that the record is M * 3^(n-r). Each of the following took seconds to a few minutes; the cost is recomputed from scratch at each step, so it slows down for r >= 9.

- Found: K3(10,1) <= 3645 (r = 4, M = 5), K3(8,1) <= 486 (r = 4, M = 6), K3(11,3) <= 243 (r = 6, M = 1), K3(9,4) <= 18 (r = 7, M = 2), K3(10,4) <= 36 (r = 8, M = 4), K3(11,4) <= 81 (r = 7, M = 1), K3(9,5) <= 6 (r = 8, M = 2), K3(12,5) <= 54 (r = 9, M = 2), K3(14,5) <= 243 (r = 9, M = 1), K3(14,6) <= 81 (r = 10, M = 1).
- Fell short, R = 1, over tens to hundreds of restarts of 10^5 to 3 * 10^5 steps (an hour each): K3(9,1) <= 1269 (r = 6, M = 47), K3(11,1) <= 9477 (r = 5, M = 13), K3(12,1) <= 27702 (r = 6, M = 38) and K3(7,1) <= 186 (r = 6, M = 62) got stuck at 56, 12, 32 and 57 uncovered syndromes. Östergård's published codes for n = 11 and 12 have these same r and M, so the search just fell short; K3(9,1) <= 1269 came from a group action instead.
- Fell short, larger R, 20 restarts of 2 * 10^4 to 3 * 10^4 steps: K3(14,3) <= 2187 (r = 7, M = 1, best 76 uncovered; r = 8, M = 3, worse), K3(14,4) <= 729 (r = 8, M = 1, best 8), K3(13,3) <= 1215 (r = 8, M = 5, best 120) (all three exist, from the Golay code), K3(9,3) <= 54 (r = 6, M = 2, best 6; r = 7, M = 6, best 18), K3(10,3) <= 105 (r = 9, M = 35, best about 770), K3(10,5) <= 12 (r = 9, M = 4, best 68). K3(12,6) <= 18 and K3(13,5) <= 108 (r = 10) were too slow to finish a restart, and K3(12,7), K3(13,6), K3(13,7) (r = 11, 12), K3(12,3) and K3(10,2) weren't tried. A faster incremental cost would help.
- Variant with the generator matrix of the linear code annealed, the syndromes chosen greedily and then re-chosen one at a time, and the uncovered syndromes counted by a correlation over (Z/3)^r (an FFT). K3(9,3): r = 6, M = 2 ended at 6 uncovered syndromes in each of 12 runs of 20,000 steps; r = 7, M = 6 at 3 in seven of nine runs. K3(13,5): r = 10, M = 4 ended at 16 uncovered syndromes in five of six runs of 2,500 steps (16 minutes each). Annealing on the codewords started from the r = 7 code, which leaves 27 words uncovered, didn't move.

## Block-constant codes

Codes whose words are constant on blocks of coordinates, the shape that an amalgamated direct sum with repetition codes gives (as in Kéri and Östergård 2007, Theorem 15). A word's distance to such a code depends only on how many 0s, 1s and 2s it has in each block, so for blocks of sizes b_1, ..., b_t the words fall into prod C(b_i + 2, 2) classes, and a codeword is one symbol per block. Simulated annealing over the block symbols (pick an uncovered class, move a nearby codeword to cover it, Metropolis on the number of uncovered classes), run over the partitions of n into blocks, found within a minute or two each: K3(10,5) <= 12 (blocks 1,1,1,1,1,1,4), K3(12,6) <= 18 (blocks 1,1,1,1,8; six other partitions also gave 18 words), K3(12,7) <= 6 (blocks 1,1,1,1,1,1,1,1,4) and K3(13,7) <= 12 (blocks 1,1,1,1,1,4,4). These match Östergård's (1991) bounds; his codes weren't seen. Each code was then checked word by word by a separate program. The same search gave K3(9,4) <= 18 again, with blocks 1,1,1,1,5 and three other partitions.

With one word fewer than the record, it found nothing: K3(9,4) with 17 words (the 17 partitions with at most 20,000 classes, four runs each of 10^5 to 3 * 10^6 steps; at best 9 classes left uncovered), K3(10,4) with 35 words (14 partitions; at best 41) and K3(12,6) with 17 words (blocks 1,1,1,1,4,4, two runs; at best 14).

## Blockwise codes for K3(9,3) <= 54

The form of the K3(9,2) <= 219 code (Östergård and Hämäläinen's Theorem 13): the punctured Hamming code of length 4 blockwise with 18 words of length 6 in three classes. A (3,1)-subnormal (3,6,18)2 code is needed; Östergård (1991) gives one, but that paper wasn't read. Neither attempt found it:

- Annealing over the words and their classes at once: four runs of 2 * 10^5 steps ended with 171 to 267 of the 19683 words uncovered.
- Classes fixed (six words each) and the exact number of uncovered words as cost: a word y of length 6 costs 18 if it is farther than 2 from all 18 words, and 3 for each class that it is farther than 3 from while being farther than 1 from the other two. 12 runs of 10^8 steps ended with 18 to 78 uncovered. Six further runs of 3 * 10^7 steps (36 to 144 uncovered) weren't improved by eight restarts each from the best state at lower temperature. Requiring the three classes to be translates of one another was worse (at best 153 in 12 runs of 4 * 10^5 steps).

## Lower bounds in Lean

- Sphere-covering bound (`formal/LeapsInBounds/Proofs/TernaryCoveringSphere.lean`), exact for the perfect codes: K3(4,1) >= 9, K3(13,1) >= 59049, K3(11,2) >= 729. K3(3,1) >= 5 is in `TernaryCoveringThreeOne.lean`. Both follow Florath's library.
- `TernaryCoveringShellCG.lean`: for every constant of lengths 5 to 14, the sphere-covering bound where it is the best of these, and otherwise a two-round Chvátal–Gomory shell-convolution bound, each checked by `decide`. All fall below the literature records.
- The records for the other constants come from counting arguments (Habsieger, Haas, the improved sphere-covering bound) that could be formalized, from exhaustive searches (Kéri and Östergård), or from semidefinite programming (Gijswijt and Polak 2025, solved numerically, so a rigorous version would need exact dual solutions). Hashimoto's preprint (`hashimoto-2026-covering-codes`) claims K3(9,2) >= 133, K3(10,4) >= 19 and K3(12,3) >= 283, and exact versions of Gijswijt and Polak's bounds, from exact rational SDP dual certificates (doi:10.5281/zenodo.24867132) that haven't been checked here.

## Empty two-coordinate cells at radius three

For an 11-row search at length 7, pick one symbol in each of two
columns. If their row sets are disjoint and have total size at most
7, relabel the cell as 00. Covering that slice requires a cover of
the five remaining coordinates by at most seven radius-two balls,
with the other rows contributing radius-one balls.

Enlarge some balls to give exactly seven large slots. Normalise a
closest pair, allowing distance zero. After each large centre, order
only coordinates with identical histories. Branch on the 11 ways to
cover the first remaining hole by a small ball. Even when the slice
is covered early, unused slots need all possible tails. Restoring the
two columns allows any subset of the seven slots to stay large.
The 01, 02, 10 and 20 slices give two independent two-colouring
tests. Only 30 lifts survived them in this traversal, all failing
direct coverage.

If there is no such cell, make a graph on partitions of the rows
into three parts. Join two partitions when every disjoint pair of
parts has size sum at least 8. Fixing one column of the first shape
present leaves 2,874 seven-cliques. Each misses at least 198 words.

[Reduction and replay instructions](https://github.com/cyanseek/ternary-covering-code-7-3/blob/0786d9b35a1a9e6f6f5f53480ad2c765ddcb1f20/docs/EMPTY_CELL_SEARCH.md)
and [C++20 search](https://github.com/cyanseek/ternary-covering-code-7-3/blob/0786d9b35a1a9e6f6f5f53480ad2c765ddcb1f20/src/empty_cell_search.cpp).
The search took about half a minute on one core. These counts come
from a computational search outside the Lean checker.

The same reduction can minimise uncovered words. With a budget
of six, project on a small empty cell if its size sum is at most
six or it contains at most three misses. Otherwise every small
empty cell needs four of the six misses. Any two must intersect,
so the symbols they specify on a shared column must agree. This
prunes the partition search.

On lifting, each suffix gives a three-by-three square of prefixes.
A row at suffix distance two covers a cross, one at distance three
a singleton. Optimising the remaining prefixes separately on each
square bounds the total loss from below. Only 112 lifts survived,
all missing six words and falling into four isometry classes.
[Search and checks](https://github.com/cyanseek/ternary-covering-code-7-3/blob/02061517c85eed747f9071a21f85aeeb031790ed/docs/GLOBAL_PLATEAU.md)
(`make replay-global-plateau`, a few minutes on one core).

## Erasing one coordinate at radius two

For 16 rows of length six, erase a coordinate containing a least
frequent symbol, say 0. Its class A has size 2 to 5 by volume and
averaging. On the 0 slice the suffixes of A give radius-two balls
and those of the remaining rows B give radius-one balls. Keep B
as a multiset. Each target suffix with no centre within distance
one needs two members of B at distance two, ultimately with
different first symbols. Checking the count before assigning any
symbols leaves 196 mixed classes up to suffix isometry. In 195
there is a triangle of forced inequalities. In the other, three
pairs force a triple to be monochromatic when it needs both
colours. [Search and checks](https://github.com/cyanseek/ternary-covering-code-6-2/blob/9e72582d0d008381bef25500918ddf0fddbaae0f/docs/SLICE_SEARCH.md)
(`make replay-slices`, about a minute on one core).

## Changing one prefix symbol in a mixed-radius cover

To test whether a suffix cover extends, assign each prefix symbol a
set of rows. Changing the chosen symbol to either alternative shrinks
the balls on its set by one and enlarges those on the alternative
set by one. Try all splits of the complement that allow both changes.
The chosen sets must also have the prescribed row sums. For a surviving
tuple, restore whole columns, testing all combinations of changes.

For 11 rows at length 10 and radius 5, a choice on four columns with
no triple hit needs at least four double hits. Of 1,871 six-coordinate
suffixes (including free last words), lowering any subset of the
smaller radii left 2,662 profiles, none with compatible row sums.
Deleting one column at a time now forces at least seven doubles on
five columns without a triple, since each double survives three
deletions. This step matters: some large balls on five coordinates
can shrink. At seven doubles the split test left 1,056 tuples, all
failing restoration. The two restrictions prune a search on partitions
of the rows. It found no cover. The same approach with a four-column
prefix excluded 13 rows at length 9 and radius 4.

[Search and controls](https://github.com/cyanseek/leaps-in-bounds/tree/2e87fc5074d17fa6fdc4b62ab27354f3a1fab356/replay/mixed-radius)
(C++20, `python3 replay.py`, about 11 minutes on one core with GCC 13.3
and native optimisation). These are finite searches outside Lean.

## Prefix counts for the five-match football pool

For a putative 26-word cover, let a prefix of length m have count a(x).
Its fibre contains 3^(5−m) outcomes. A ticket with this prefix covers
11−2m of them, and one in a neighbouring prefix covers one. Split each
a(x) into three counts for the next symbol. The lower inequalities for
the other two symbols also give an upper inequality for the first. These
upper inequalities prune the search before the last coordinate is needed.

At size 26 there are 5, 8 and 9 surviving prefix types at lengths 1, 2 and 3
under coordinate and symbol permutations. For each of the nine parents,
already a single fourth-symbol slice is impossible. This applies the
prefix-count method of Östergård and Weakley, section 2, to size 26.
Their classification is for size 27. The 27-word linear covering passes
the slice inequalities along its actual extensions.

An earlier computer proof by Linderoth, Margot and Thain used integer
programming with isomorphism pruning to establish the same optimum of 27
([section 2.1](https://jlinderoth.github.io/papers/Linderoth-Margot-Thain-07-TR-2.pdf#page=6)).

## Blockwise codes found by annealing on the block conditions

Writing the blockwise conditions on the small factor directly, rather than annealing on the codewords of the whole code, made both missing records easy. Claude Fable 5.2 found these by simulated annealing in a few minutes each, and an independent program checked every word of GF(3)^n.

- K3(9,3) <= 54, as the union of A_i x P_i, with P_i the three classes {y : y_1 + y_2 + y_3 = 0, y_1 - y_2 = i} of the punctured Hamming code. For any y of length 3, the distances to the P_i are (0,2,2) up to order if y is in the punctured code and (1,1,1) if not. So the code has covering radius 3 exactly when (C1) d(x, A) <= 2 for all x, and (C2) for every x and j, d(x, A_j) <= 3 or d(x, A \ A_j) <= 1. Annealing on 18 (word, class) pairs with the number of failed (C1)/(C2) conditions as cost reaches 0. The A_i found have six words each.
- K3(13,5) <= 108, as the union of A_a x B_a for a in Z_4. Take A_a = s_a + <1111111>, four cosets of the repetition code of length 7 with d(x, A) <= 3 and every d(x, A_a) <= 4: a code of three words of length 7 has covering radius 7 - ceil(t/3), where t is the number of coordinates where all three differ, so the classes have to be cosets of lines spanned by {1,2}^7 words. Fixing A_0 and searching three lines takes seconds. Then it suffices that the mixed code {(a, y) : y in B_a} in Z_4 x GF(3)^6, with 36 words, has covering radius 2: for every y, some d(y, B_b) <= 1 or every d(y, B_a) <= 2. That follows by annealing over the 2916 (a, y) variables.
- An exhaustive matrix-method search, with H = [I | A] and A enumerated as a multiset of rows up to sign, finds no K3(9,3) <= 54 code that is a union of two cosets of a [9,3] code (r = 6, M = 2): all 27,132 matrices fail. Fable reports that B above isn't a union of four cosets of one [6,2] code either. A CP-SAT model of the K3(9,3) blockwise form (2187 Boolean variables, the 2916 covering clauses for the four distance profiles of y, and at most 18 words) returned no answer in 25 minutes on 10 workers.
## Binary, quaternary and quinary codes

Upper bounds for q = 2, 4 and 5, with q^n <= 3^14, searched by Claude Opus 5.5 in about four hours on 8 cores. 93 of the 159 records were reached; the other 66 are open for a better search or a published code.

- Classical constructions: the Hamming codes K2(7,1) = 16, K2(15,1) = 2048, K4(5,1) = 64 and K5(6,1) = 625; Mollard's K(2m+1,1) <= 2^m K(m,1) from annealed codes, for K2(19,1) <= 31744 and K2(21,1) <= 122880; and direct sums of these and of the codes found below, which give the rest of R = 1 for q = 2 and 5 (n = 16 to 22 and 7 to 9) and several larger R.
- Simulated annealing on the codewords, the same move as for ternary codes, with 3 * 10^7 steps per run: reached every binary record up to n = 10, K2(11,1) <= 192, K2(11,2) <= 44, K2(12,1) <= 380, the size-4 codes at R = (n - 2)/2, and K4(n,R) and K5(n,R) up to length 5 or 6. It failed at 3 * 10^7 steps on everything binary from n = 11 up at R >= 2, K2(13,1) <= 704 and K2(14,1) <= 1408. A run takes hours at large R, since the cost of a step grows with the ball.
- Matrix method, as for ternary codes but over GF(q) with H = [I | A], annealing the columns of A and the syndromes together, restarts of 3 * 10^6 steps within 150 s per (r, M). It found 44 records in seconds to minutes, for example K2(12,2) <= 78 (r = 11, M = 39), K2(13,2) <= 128 (r = 8, M = 4), K2(17,2) <= 1536 (r = 10, M = 12), K2(21,2) <= 14336 (r = 11, M = 14), K4(9,1) <= 12288 (r = 4, M = 12) and K5(7,3) <= 100 (r = 5, M = 4). Restarts of 2 * 10^8 steps never cooled within the time limit, so the short ones matter. Over GF(4) the code is listed word by word, since the checker's linear form is for prime q, so K4(10,1), K4(11,1) and K4(11,2) are too large for the 500 kB limit as word lists; a generator could print them.
- Not reached in 150 s for each of the three smallest (r, M) splits of the record: K2(13,1) <= 704, K2(14,1) <= 1408, K2(13,5) <= 7, K2(15,6) <= 7 and the other size-7 codes of length 2R + 3 (annealing over codewords also failed on K2(11,4) <= 7 before the matrix method's r = n case found it), K2(18,2) <= 2944, K2(22,2) <= 24576, most binary R = 3 to 9 cells from n = 14 up, K4(6,3), K4(7,1), K4(7,2), K4(7,4), K4(8,1) to K4(8,4), K4(10,3) to K4(10,5), K4(11,3), K4(11,4), K4(11,6), K4(11,7), K5(4,1) <= 51, K5(7,2), K5(7,4), K5(8,2) to K5(8,5), K5(9,2) to K5(9,6). Longer runs, larger r with more cosets, or Kéri's lists of which constructions give each record would be the next things to try.

### Focused local search and coordinate-wise LNS (Antigravity)

- **Reached**: K4(6,3) <= 14 (0.17s), K5(7,4) <= 21 (28.4s), and K2(14,4) <= 28 (1.21s, binary bit-parallel) via Marosi-style focused local search (Lemma 1 exact delta evaluation), and K5(9,5) <= 55 by coordinate-wise transform LNS + focused local search (reaching 54 words with 4 uncovered, then adding centroid `112123003`).
- **Fell short on 12-core runs** (using descending-coordinate unrolled focused local search, 2-opt beam LNS with coordinate-wise exact gain transform, and binary bit-parallel Remove-and-Repair):
  - K2(14,4) <= 27: 12 binary Remove-and-Repair workers for 120s (~16M total steps) from the 28-word certificate plateaued at `best_uncov=3`.
  - K2(16,5) <= 28 / K2(18,6) <= 28 / K2(20,8) <= 12: 5 min binary focused search from random start reached `best_uncov=44` / `79` / `450`.
  - K5(9,5) <= 49: Starting from the new 50-word certificate minus 1 codeword (`uncov=621`), 6 `owner_xor` incremental-cache workers (253–273 steps/s per core on 12 cores, 7.5x faster than `v2_fast`) reached `best_uncov=78` in 300s.
  - K5(9,5) <= 54: 10 workers for 30 min from two independent `uncov=4` checkpoints stayed at `best_uncov=4` (superseded by the Matrix Method 50-word code below).
  - K4(10,5) <= 53: 1 LNS worker for 30 min from `GREEDY:53` reached `best_uncov=150`.
  - K4(8,4) <= 28: 4 workers for 5 min from `RANDOM:28` reached `best_uncov=5`; a further 60s 12-worker polish/beam-LNS run stayed at `best_uncov=5`. An incremental `owner_xor` loss-cache + depth-4 Ejection Chain solver (1,090–1,960 steps/s per core on 12 cores) improved this to `best_uncov=4`, where a 12-core 180s run (~3M steps) plateaued. Exact Matheuristic LNS with OR-Tools CP-SAT (`k=2..4`, 500 candidates, 70+ subproblems in 90s) performed exact plateau jumps at `u=4` without breaking below 4. Group-orbit symmetry LNS (`Z_4` constant-shift 7 orbits, 4-block cyclic 7 orbits, negation 14 orbits) reached `best_uncov=64`, `68`, `175` respectively in 90s. K4(8,4) <= 27 reached `best_uncov=12` in 30 min from `RANDOM:27`.
  - K5(8,4) <= 65 / 64: 5 min LNS from `GREEDY:65` / `GREEDY:64` reached `best_uncov=178` / `216`.
  - K2(18,5) <= 63: 4 binary bit-parallel Remove-and-Repair workers for 5 min from the 64-word certificate reached `best_uncov=96`.
- **Ablation & additional methods tested**:
  - **Hole-Merging + $P_1$ tie-breaking** (secondary objective on `u=4` plateaus) hurt convergence on K4(8,4) <= 28 (`best_u=11` vs `5` from `RANDOM:28` in 60s), consistent with Marosi's finding that unweighted tie-breaking is best. **Geometric spatial crossover** (without tie-break bias) reached `u=5` from `RANDOM:28` in 34s and reconverged to `u=4` from crossover of two independent K5(9,5) `u=4` states in 62s.
  - **Piecewise-constant (block-constant) global CP-SAT** (`blocks=[1,1,1,3]` for K4(6,3), `[1,1,1,1,4]` and `[1,1,1,2,3]` for K4(8,4)) timed out (`UNKNOWN`) in 15–30s due to set-cover symmetry.
  - **Incremental column-decomposition Matrix Method** (evaluating candidate columns of $H=[I_r \mid A]$ via $B_{H \setminus k}^{(R)} \cup \bigcup_\alpha (\alpha h_k + B_{H \setminus k}^{(R-1)})$ with low-private-coverage focused leader relocation) was orders of magnitude faster on prime $q$. Codes it found:
    - **K5(9,5) <= 50** ($r=7, M_s=2$, 2 cosets of a linear $[9,2]$ code over GF(5), found in 16.11s).
    - **K5(9,4) <= 250** ($r=6, M_s=2$, 2 cosets of a linear $[9,3]$ code over GF(5), found in <2s).
    - **K5(9,3) <= 1250** ($r=5, M_s=2$, 2 cosets of a linear $[9,4]$ code over GF(5), found in 2.20s).
    - Also K2(22,6) <= 128 ($r=15, M_s=1$, 0.10s), K2(20,5) <= 128 ($r=13, M_s=1$, 2.04s), K2(19,4) <= 256 ($r=11, M_s=1$, 8.71s), K2(21,6) <= 64 ($r=15, M_s=1$, 16.99s), K2(19,5) <= 64 ($r=13, M_s=1$, 20.78s), K2(22,3) <= 4096 ($r=10, M_s=1$, 61.90s), and K2(17,4) <= 112 ($r=13, M_s=7$, 84.29s). Also reproduced K2(18,5) <= 64 in 0.018s and K5(7,3) <= 100 in 0.96s.
    - **Fell short (60–300s)**: K3(12,4) <= 162 ($r=8, M_s=2$, `synd_uncov=4` on 6 of 12 seeds), K5(9,3) <= 1125 ($r=6, M_s=9$, `synd_uncov=47`), K5(9,4) <= 225 / 200 ($r=7, M_s=9 / 8$, `synd_uncov=26` / `92`), K2(14,1) <= 1408 ($r=7, M_s=11$, `synd_uncov=1`), K2(13,1) <= 704 ($r=7, M_s=11$, `synd_uncov=3`), K2(14,4) <= 28 ($r=12, M_s=7$, `synd_uncov=4`), K2(21,3) <= 3072 ($r=11, M_s=3$, `synd_uncov=6`), K2(17,3) <= 320 ($r=11, M_s=5$, `synd_uncov=8`), K2(16,2) <= 768 ($r=8, M_s=3$, `synd_uncov=9`), K2(22,4) <= 1536 ($r=13, M_s=3$, `synd_uncov=9`), K2(16,5) <= 28 ($r=14, M_s=7$, `synd_uncov=10`), K2(15,4) <= 32 ($r=10, M_s=1$, `synd_uncov=12`), K2(15,2) <= 384 ($r=8, M_s=3$, `synd_uncov=13`), K2(22,2) <= 24576 ($r=9, M_s=3$, `synd_uncov=16`), K5(7,2) <= 525 ($r=5, M_s=21$, `synd_uncov=21`), K2(19,6) <= 32 ($r=14, M_s=1$, `synd_uncov=24`), K2(17,5) <= 32 ($r=12, M_s=1$, `synd_uncov=24`), K5(8,3) <= 325 ($r=6, M_s=13$, `synd_uncov=38`), K3(13,5) <= 81 ($r=9, M_s=1$, `synd_uncov=54`), K2(18,2) <= 2944 ($r=11, M_s=23$, `synd_uncov=63`), K2(22,5) <= 448 / 480 ($r=16, M_s=7$ / $r=17, M_s=15$, `synd_uncov=76` / `153`), K2(22,4) <= 1280 / 1408 (`synd_uncov=88` / `231`), K2(18,4) <= 176 (`synd_uncov=97`), K5(8,2) <= 1625 (`synd_uncov=104`), K3(13,6) <= 27 (`synd_uncov=108`), K5(8,4) <= 65 / 60 / 50 (`synd_uncov=149` / `148` / `125`), K2(20,7) <= 24 (`synd_uncov=166`), K2(20,6) <= 56 (`synd_uncov=167`), K3(11,5) <= 24 (`synd_uncov=188`), K2(18,5) <= 60 (`synd_uncov=194`), K3(12,5) <= 45 (`synd_uncov=198`).
  - **SWAR bit-parallel $\mathrm{GF}(4)$ / $\mathbb{Z}_4$ Matrix Method and Inverse-Syndrome Exact Global evaluation** (evaluating all $q^r$ candidate columns and all $q^r$ candidate leaders globally via $h = \alpha^{-1}(u - s - b)$ and $s = u - b$, with $O(1)$ zero-divisor accumulation for $2h \equiv d \pmod 4$ over $\mathbb{Z}_4$):
    - **Codes found**:
      - K4(10,4) <= 192 ($\mathrm{GF}(4)$, $r=7, M_s=3$, 0.72s), K4(11,4) <= 512 ($\mathrm{GF}(4)$, $r=7, M_s=2$, 1.62s), K4(11,1) <= 131072 ($\mathrm{GF}(4)$, $r=4, M_s=8$, 0.06s; stored as `.txt.xz`, 150 kB), and K4(10,1) <= 49152 (direct sum of K4(9,1) <= 12288 with all four symbols; stored as `.txt.xz`, 34.6 kB).
      - K4(8,2) <= 256 ($\mathbb{Z}_4$, $r=4, M_s=1$, 0.0054s), K4(8,4) <= 28 ($\mathbb{Z}_4$, $r=7, M_s=7$, 34.28s), and K4(11,3) <= 2048 ($\mathbb{Z}_4$ Free-Basis + LAHC, $r=6, M_s=2$, 1.89s).
      - K4(7,2) <= 128 (Additive $\mathbb{F}_2$-linear Free-Basis FWHT + LAHC over $\mathrm{GF}(4)$, $r_2=7, M_s=1$, 0.033s; representing $\mathrm{GF}(4)^n \cong (\mathbb{F}_2^2)^n$ with an $r_2 \times 2n$ binary parity-check matrix).
      - K2(21,8) <= 16 ($\mathbb{F}_2$ Exact Global, $r=17, M_s=1$, 2.65s), K2(17,3) <= 320 ($\mathbb{F}_2$ Exact Global, $r=11, M_s=5$, 8.76s), K2(22,4) <= 1536 ($\mathbb{F}_2$ Exact Global, $r=13, M_s=3$, 55.1s), K2(21,4) <= 768 (Free-Basis FWHT exact global Matrix Method with LAHC, $r=13, M_s=3$, 54.2s; 31x faster than explicit inverse-syndrome loops via XOR convolution $\mathbf{1}_U *_{\oplus} \mathbf{1}_{S+B^{(R-1)}}$ and all-$n$ rank-preserving column moves), K2(18,2) <= 2944 (Free-Basis FWHT + LAHC + exact 2-column simultaneous search, $r=11, M_s=23$, warm-started `u=2 -> u=1 -> u=0`, 156.9s), and K2(20,6) <= 56 (Free-Basis FWHT + LAHC + exact 2-column simultaneous search, $r=17, M_s=7$, 516.0s, 7,140 iters).
    - **Almost-Linear + Sparse Patch & Remove-and-Repair**: K4(10,3) <= 816 ($\mathrm{GF}(4)$ Exact Global reached `synd_uncov=1` at $r=6, M_s=3$ [768 words, 256 uncovered] in 6.5s, patched with 48 words via exact coordinate-wise transform + OR-Tools CP-SAT; Remove-and-Repair at $M=815$ reached `uncov=2` across 4 cores for 1800s); K5(9,4) <= 247 (Radix-5 $r$-D FFT Free-Basis + LAHC reached `synd_uncov=8` at $r=7, M_s=9$ [225 words, 200 uncovered], patched with 24 words to $M=249$, then reduced to $M=248$ in 474.1s and $M=247$ in 1473.0s via chained `owner_xor` Ejection Chain Remove-and-Repair).
    - **Fell short (30–1800s)**: K2(18,4) <= 176 (Free-Basis FWHT + 2-col, $r=14, M_s=11$, `synd_uncov=23` in 1800s), K2(17,4) <= 104 (Free-Basis FWHT + 2-col, $r=14, M_s=13$, `28`), K2(22,4) <= 1408 (Free-Basis FWHT + 2-col, $r=15, M_s=11$, `101`), K4(10,3) <= 768 (Additive $\mathbb{F}_2$-linear FWHT, $r_2=12, M_s=3$, `synd_uncov=4` in 1800s), K4(10,4) <= 160 / 176 / 191 / 190 (Additive FWHT $r_2=15, M_s=5$ `57`; $r_2=16, M_s=11$ `109`; Ejection Chain Remove-and-Repair from $M=192$ stayed at `uncov=91` / `174` in 900s), K4(11,4) <= 448 / 384 (Additive FWHT, `194` / `260`), K4(9,3) <= 224 (Additive FWHT, `104`), K4(9,2) <= 896 (Additive FWHT, `199`), K5(9,3) <= 1125 (Radix-5 FFT, $r=6, M_s=9$, `synd_uncov=16` in 1800s), K2(22,3) <= 3584 (Free-Basis FWHT, $r=13, M_s=7$, `94`), K2(19,4) <= 224 (Free-Basis FWHT, $r=14, M_s=7$, `327`), K4(8,3) <= 96 (Additive $\mathbb{F}_2$-linear FWHT with 2-column swaps, $r_2=11, M_s=3$, `synd_uncov=4` [128 words] across 1.18M iters; non-linear Ejection Chain and LNS from that state also stayed at `128`; $\mathbb{Z}_4$ `14`; $\mathrm{GF}(4)$ `18`), K4(7,1) <= 992 (Additive FWHT with 2-column swaps, $r_2=9, M_s=31$, `synd_uncov=5` [160 words]; non-linear Ejection Chain/LNS stayed at `160`), K4(8,1) <= 3456 (Additive FWHT, $r_2=9, M_s=27$, `11`), K4(11,2) <= 15872 (Additive FWHT, $r_2=13, M_s=31$, `369`; $\mathbb{Z}_4$ $M=15360$ `49`; $\mathrm{GF}(4)$ `61`), K4(8,4) <= 28 ($\mathrm{GF}(4)$ `4`), K4(8,4) <= 24 ($\mathbb{Z}_4$ `12`, 48 uncovered, greedy/CP-SAT patch needed 5 words -> 29), K4(10,1) <= 45056 ($\mathrm{GF}(4)$, $r=5, M_s=44$, `16`), K5(7,2) <= 525 (Radix-5 FFT, $r=5, M_s=21$, `16`), K5(8,3) <= 325 (Radix-5 FFT, $r=6, M_s=13$, `21`), K4(11,1) <= 126976 ($\mathrm{GF}(4)$, $r=5, M_s=31$, `31`), K4(10,5) <= 48 / 54 (Additive $\mathbb{F}_2$-linear FWHT with 2-column swaps, $r_2=16, M_s=3$, `synd_uncov=13` [208 uncovered]; adding 6 greedy patch words to $M=54$ gave `uncov=44`, improved by Ejection Chain to `uncov=38` in 19s, where 90s LNS and exact 2-opt plateaued; $\mathrm{GF}(4)$ `35`; $\mathbb{Z}_4$ `55`), K2(22,5) <= 448 (Free-Basis FWHT + 2-col, $r=16, M_s=7$, `48` in 900s), K2(18,5) <= 56 (Free-Basis FWHT + 2-col, $r=15, M_s=7$, `72`), K2(22,6) <= 112 ($r=18, M_s=7$, `866`), K2(20,5) <= 112 ($r=16, M_s=7$, `873`), K5(9,4) <= 246 (Ejection Chain Remove-and-Repair from $M=247$, `uncov=3` in 900s), K4(10,4) <= 176 ($\mathrm{GF}(4)$ Free-Basis FWHT, $r=8, M_s=11$, `131`), K4(11,4) <= 448 ($\mathrm{GF}(4)$ Free-Basis FWHT, `154`, $\mathbb{Z}_4$ `271`), K3(12,4) <= 162 (Radix-3 $r$-D FFT Free-Basis + LAHC, `synd_uncov=4` in 0.074s, 324 uncovered; greedy/CP-SAT patch needed 23 words -> 185, and warm-start Ejection Chain at $M=175$ stayed at `uncov=168`). Fixed-$H$ exact CP-SAT leader optimization proved `INFEASIBLE` on the best $H$ found for K2(14,1) <= 1408 (`u=1`, $r=7, M_s=11$) and K2(16,2) <= 768 (`u=9`, $r=8, M_s=3$).
    - **Additional negative / structural search results**: Pure 2- to 4-block binary Piecewise Constant codes (weighted $L_1$ CP-SAT) found no solutions for the remaining binary cells (`K2(13,1)..K2(22,2)`). Exact $\mathrm{PGL}(3,3)$ coordinate-orbit CP-SAT on $\mathrm{PG}(2,3)$ (15 and 30 orbits) proved `INFEASIBLE` for K2(13,1) <= 704 under pure coordinate permutations. Punctured-Hamming blockwise C++ focused local search / SA reached `uncov=8` on K2(14,2) <= 248 ($M_A=31$), `36` on K2(15,3) <= 112 ($M_A=14$), `18` on K5(8,3) <= 325 and K5(8,4) <= 65 ($M_A=13$), and `54` on K5(8,2) <= 1625 ($M_A=13$).
  - **Binary bit-parallel focused local search, ADS, block-constant search, and symmetry-orbit CP-SAT**:
    - **Binary focused local search**: K2(13,5) <= 7, K2(15,6) <= 7, K2(15,4) <= 32.
    - **Amalgamated direct sum (ADS)**: Triplicating coordinate 0 (ADS with $\{000,111\}$) gave K2(17,7) <= 7, K2(19,8) <= 7, K2(21,9) <= 7; K2(17,5) <= 32, K2(19,6) <= 32, K2(21,7) <= 32; K2(16,5) <= 28, K2(18,6) <= 28, K2(20,7) <= 28, K2(22,8) <= 28 (from K2(14,4) <= 28); and K2(20,8) <= 12, K2(22,9) <= 12 (from K2(18,7) <= 12). 5-plicating coordinate 0 (ADS with the length-5 quaternary repetition code) gave K4(11,6) <= 32 (from K4(7,3) <= 32).
    - **Block-constant focused local search ($q \in \{4,5\}$)**: K4(11,7) <= 11 (blocks `[1,5,5]`, 0.009s) and K5(8,5) <= 15 (blocks `[1,1,1,5]`, 87.2s). K5(9,6) <= 12 reached `uncov_cls=2` on `[1,1,7]` and `[1,2,6]`, and `3` on `[1,1,1,6]` (7.3s; `[1,1,2,5]` `9`, `[1,1,3,4]` `10`, `[1,2,2,4]` `14`, `[1,2,3,3]` `19`, `[1,1,1,1,5]` `22`, `[2,2,2,3]` `28`; direct Ejection Chain reached `uncov=1011` in 132s; 3-block CP-SAT timed out at 10s). Exact CP-SAT on 3-block partitions proved `INFEASIBLE` for K4(10,6) <= 15 (`[1,4,5],[2,4,4],[3,3,4],[1,3,6],[2,3,5],[1,1,4,4]`) and K4(11,7) <= 10 (`[1,5,5],[2,4,5],[3,4,4],[1,4,6],[2,3,6]`).
    - **Exact profile-based blockwise CP-SAT** ($\bigcup_a A_a \times P_a$ using exact distance profiles of punctured codes): Symmetry-orbit CP-SAT proved `INFEASIBLE` for K2(15,3) <= 112 (`cyc3_flip`, `cyc_all_flip`), K2(14,2) <= 248 (`cyc_all`), K5(8,2) <= 1625 (`cyc3`, `cyc3_neg`), and K5(8,3) <= 325 (`cyc3`); unconstrained CP-SAT timed out (`UNKNOWN`) in 25s. Direct Ejection Chain on K3(10,3) <= 105 reached `best_uncov=1682` in 120s (400k steps).
    - **Ejection Chain / Exact 2-opt / Symmetry-orbit CP-SAT**: K4(7,4) <= 10 via `owner_xor` Ejection Chain (9.11s). K5(4,1) <= 51 via symmetry-orbit exact CP-SAT (3-coordinate cyclic group, 225 orbits, <8s; also found under negation symmetry, 313 orbits), after 8 cores of Ejection Chain / 4 cores of native C++ exact 2-opt (7.65M iterations, 3.91M plateau jumps) and 45s CP-SAT LNS (`k=4..10`) had plateaued at `best_uncov=3`. For K4(8,4) <= 27, starting from the $\mathbb{Z}_4$-linear 28-word code minus 1 word, `owner_xor` Ejection Chain reached `best_uncov=1` on 2/12 cores in 90s; 8 cores of native C++ exact 2-opt for 120s (5,278 iterations, 2,136 plateau jumps) stayed at `best_uncov=1`. Symmetry-orbit CP-SAT also proved `INFEASIBLE` for K4(7,2) <= 128 (`cyc7_v4`, `aff7_sh4`), K2(14,2) <= 248 (`dih14_flip`), K2(15,3) <= 112 (`cyc15_frob`, `cyc15_frob_flip`), K4(8,3) <= 96 (`dih8_sh4`, `cyc8_v4_m2`), and K4(8,4) <= 27 (`dih8_v4`, `cyc8_v4_m2`). Punctured $\mathrm{GF}(4)$ Hamming blockwise construction $\bigcup_{a=0}^3 A_a \times P_a$ proved `INFEASIBLE` via CP-SAT for K4(7,2) <= 128 ($M_A \le 8$) and K4(8,3) <= 96 ($M_A \le 6$).

### Layer-DP Matrix Method, exact FWHT shift polish, and coset-skeleton hole patching

Evaluating the exact syndrome distance table $D_k[x]$ for $H = [I_r \mid A]$ via $k$ layer-DP sweeps ($D_0[x] = \mathrm{wt}_q(x)$, $D_j[x] = \min_{c \in \mathrm{GF}(q)} ((c \neq 0) + D_{j-1}[x - c a_j])$) lets simulated annealing jointly optimize columns of $A$ and coset leaders $S$ in $O(k q^{r+1})$ byte ops per step, using L1-cached chunked subtraction tables for $q \in \{3, 5\}$ and 1-cycle bitwise XOR plus bit-parallel scalar multiplication for $q \in \{2, 4\}$. Over $\mathrm{GF}(2)$ and $\mathrm{GF}(4)$, coordinate-descent leader polish uses an exact `int64_t` Fast Walsh–Hadamard Transform (dividing by $N = 2^b$ only after the inverse transform; shifting prior to the inverse transform introduces truncation noise for $N \ge 16{,}384$).

- **Reached directly**:
  - `K5(7,2) <= 500` ($r = 4, M_s = 4$, 4 cosets of a linear $[7,3]$ code over $\mathrm{GF}(5)$, 625 syndromes, 0.12s on 28 cores; note the smaller-coset split $r = 5, M_s = 21$ above stalled at 21 uncovered syndromes).
  - `K4(10,4) <= 192` ($r = 7, M_s = 3$, 3 cosets of a $\mathrm{GF}(4)$-linear $[10,3]$ code, 16,384 syndromes, 0.03s).
- **Reached via coset-skeleton + exact $B_R$ greedy hole patching**:
  - `K4(10,3) <= 816`: 3 cosets of a $\mathrm{GF}(4)$-linear $[10,4]$ code ($r = 6, M_s = 3$, 768 codewords) reached `synd_uncov = 1` (256 uncovered words in $\mathrm{GF}(4)^{10}$) in 0.11s; exact radius-3 greedy ball-voting over all $4^{10}$ candidate centers covered the single missed coset with 48 explicit patch words ($768 + 48 = 816$).
- **Fell short (10–22s per target on 28 cores)**:
  - **$\mathbb{F}_2$-additive quaternary codes** ($H \in \mathbb{F}_2^{r_2 \times 2n}$, dropping $\mathrm{GF}(4)$-linearity to allow arbitrary $2^{k_2}$ coset sizes) consistently trailed $\mathrm{GF}(4)$-linear codes: K4(10,3) <= 768 (`best_E=36` vs `1` for $\mathrm{GF}(4)$-linear), K4(10,4) <= 160 / 128 (`103` / `32`), K4(11,4) <= 384 (`309`), K4(11,5) <= 96 (`444`), K4(9,4) <= 48 / 56 (`267` / `225`), K4(8,4) <= 24 (`24`), K4(10,5) <= 48 (`22`), K4(9,3) <= 224 (`172`), K4(8,3) <= 88 / 80 (`105` / `64`), K4(7,3) <= 28 (`84`).
  - **Prime $q$ coset skeletons + greedy patching**: K5(9,2) <= 6250 ($r=4, M_s=2$, `synd_uncov=17`), K5(8,3) <= 250 ($r=5, M_s=2$, `synd_uncov=36`; 75 patches left 755 holes), K5(8,4) <= 50 ($r=6, M_s=2$, `synd_uncov=125`; 15 patches left 601 holes), K5(7,3) <= 75 ($r=5, M_s=3$, `synd_uncov=40`; 25 patches left 96 holes), K5(7,2) <= 375 ($r=4, M_s=3$, `synd_uncov=30`; 125 patches left 776 holes), K3(13,5) <= 81 ($r=9, M_s=1$, `synd_uncov=54`; 27 patches left 532 holes), K3(14,5) <= 162 ($r=10, M_s=2$, `synd_uncov=432`), K5(7,4) <= 20 ($r=6, M_s=4$, `synd_uncov=33`).
  - **Binary $r = 15..19$ with exact `int64_t` FWHT**: K2(22,5) <= 448 / 384 (`synd_uncov=70` / `98`), K2(18,6) <= 24 (`87`), K2(22,7) <= 56 / 48 (`136` / `304`), K2(20,7) <= 24 (`166`), K2(20,6) <= 48 (`252`), K2(21,5) <= 224 (`386`), K2(22,8) <= 24 (`446`), K2(22,6) <= 96 (`1447`).
  - **Larger-coset $\mathrm{GF}(4)$ splits & FWHT ruin-and-recreate LNS**: K4(10,4) <= 176 ($r=8, M_s=11$, `synd_uncov=106`), K4(11,4) <= 448 ($r=8, M_s=7$, `synd_uncov=229`), K4(11,5) <= 112 ($r=9, M_s=7$, `synd_uncov=270`), K4(11,2) <= 15360 ($r=6, M_s=15$, `synd_uncov=61`), K4(10,2) <= 3840 ($r=6, M_s=15$, `synd_uncov=164`), K4(10,6) <= 12 ($r=9, M_s=3$, `synd_uncov=1246`), K4(10,5) <= 52 ($[10,1]$ weight-9 code, $r=9, M_s=13$, `synd_uncov=26` = 104 words via exact `int64_t` FWHT ruin-and-recreate LNS; unfreezing with 1 greedy patch word to 53 free codewords in $\mathrm{GF}(4)^{10}$ reached `best_uncov=92` in 30s).

### Almost-linear FWHT + unrestricted exact hole patching (2026-12-22, Antigravity)

- **New record**:
  - **K2(22,5) <= 507**: Free-Basis `int64_t` FWHT + LAHC Matrix Method at $r = 17, M_s = 15$ (480 words, 15 cosets of a binary $[22,5]$ linear code) reached `synd_uncov = 12` (384 uncovered words in $\mathbb{F}_2^{22}$) in 90.8s on 1 core. Unrestricted exact reverse ball-voting set-cover optimization (with 2/3-word LNS and dynamic hole weights) covered all 384 holes with 27 patch words ($511 \to 510 \to 509 \to 508 \to 507$ in 18s), independently matched by HiGHS MILP (`K = 27`, trivial lower bound for this skeleton `24`; `K = 26` reached `uncov = 2`).
- **Independent reproductions of binary bounds**:
  - K2(15,3) <= 104 (Free-Basis FWHT Matrix Method, $r = 13, M_s = 26$, 7.90s) and K2(17,4) <= 104 (ADS triplicating coordinate 0 of that code with $\{000,111\}$).
  - K2(22,7) <= 48 via ADS triplicating normal coordinate 0 (norm $13 = 2R+1$) of K2(20,6) <= 48, and independently by 2-column puncturing of McKay's order-24 Hadamard matrix.
  - K2(18,4) <= 184 (Free-Basis FWHT at $r = 14, M_s = 11$, 176 words leaving `synd_uncov = 4` = 64 holes, plus 8 patch words proven optimal for that skeleton by HiGHS MILP; superseded by Quantavane's 160-word code).
- **Near-misses and negative results (1–2 cores, 15–180s per target)**:
  - **Binary FWHT + patching**: K2(18,2) <= 2816 ($r = 11, M_s = 22$, `synd_uncov = 5` = 640 holes in 0.38s; patching with 127 words left 386 holes), K2(20,4) <= 448 / 480 / 496 ($r = 14, M_s = 7$ `synd_uncov = 56` = 3584 holes, 63 patch words left 40; $r = 15, M_s = 15$ `54`; $r = 16, M_s = 31$ `68` = 1088 holes, 15 patch words left 68), K2(16,3) <= 184 ($r = 13, M_s = 23$, `synd_uncov = 12` = 96 holes, 7 patch words left 38), K2(17,3) <= 312 ($r = 14, M_s = 39$, `synd_uncov = 27`), K2(21,5) <= 240 ($r = 17, M_s = 15$, `232`), K2(22,4) <= 1472 ($r = 16, M_s = 23$, `101`).
  - **3-way-split $q$-ary Ejection Chain + Marosi Lemma 1 + reverse ball-voting**: K4(8,4) <= 27 repeatedly reached `uncov = 1` in 0.5–10s from the $\mathbb{Z}_4$-linear 28-word certificate (and `uncov = 4` from a 24+4 $\mathrm{GF}(4)$ code with `min_priv = 8`), without closing to 0.
  - **3-way-split incremental column-decomposition Matrix Method ($\mathrm{GF}(3)/\mathrm{GF}(4)/\mathbb{Z}_4/\mathrm{GF}(5)$) and $\mathbb{F}_2$-additive FWHT ($q = 4$)**: K4(10,5) <= 48 / 52 ($\mathbb{F}_2$-additive FWHT, $r_2 = 16, M_s = 3$ `synd_uncov = 14` = 224 holes, patched to 60; $r_2 = 18, M_s = 13$ `38` = 152 holes, patched to 61), K4(8,4) <= 24 ($\mathrm{GF}(4)$, $r = 7, M_s = 6$, `synd_uncov = 8` = 32 holes, patched to 28), K5(9,4) <= 225 ($\mathrm{GF}(5)$, $r = 7, M_s = 9$, `synd_uncov = 19` = 475 holes, patched to 258), K3(12,4) <= 162 ($\mathrm{GF}(3)$, $r = 9, M_s = 6$, `synd_uncov = 26` = 702 holes), K5(8,3) <= 300 (`synd_uncov = 45`), K5(9,3) <= 1125 (`synd_uncov = 40`), K5(8,4) <= 69 via 2-column puncturing of Paley $GH(5,2)$ (50 words leaving 525 holes) + HiGHS MILP patching.
