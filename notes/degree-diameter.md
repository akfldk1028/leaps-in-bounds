# Degree-diameter notes

## Random Cayley graphs of metacyclic groups

A random Cayley graph of a metacyclic group: Z_m ⋊ Z_s with product (a, b)(c, e) = (a + r^b c, b + e), where r^s ≡ 1 (mod m), and a random inverse-closed connection set of size at most d. Cayley graphs are vertex-transitive, so each candidate needs only one BFS from the identity. A small C program picked random (m, s, r) and connection sets for each order N, for d = 4 to 20 and k = 3 to 10.

A few thousand random tries usually found a graph at once at n = 4000, for 97 of 112 constants with larger records, and for (6,6) and (13,4) with more tries. Where the records are below or near 4000, uniformly random generators fell short, searching downward in N:

| (d,k) | found | record then |
|---|---|---|
| (4,8) | 2943 | 3243 |
| (4,9), (5,7) | 3996 | 7884, 6000 |
| (5,6) | 1554 | 2836 |
| (7,5) | 2394 | 2810 |
| (8,5) | 3955 | 5334 |
| (10,4), (11,4), (12,4) | 2041, 2500, 3976 | 2556, 3645, 6156 |
| (17,3), (18,3) | 1140, 1421 | 2210 |
| (19,3), (20,3) | 1500, 1771 | 2783, 2796 |

At order exactly 4000, 10⁶ tries failed for (4,9), (5,7), (8,5) and (12,4). For (5,6), 60000 tries at each order from 1600 to 2400 in steps of 16 found nothing. Cartesian products of existing witnesses (degrees add and diameters add) and undirected Kautz graphs were much worse than random Cayley graphs here.

## The `cayley-metacyclic` witness format

The records at diameters 7 to 10 are almost all Cayley graphs of metacyclic groups, far too large to list. `cayley-metacyclic` gives the group and the connection set instead of the edges, and one search from the identity settles the diameter (see certificates/README.md for the numbering and the group law).

**Cost.** About 1.08 bytes a vertex at peak, and on a laptop 1 s for 27 million vertices, 12 s for 266 million, 99 s for 1.7 billion and 233 s for (13,10) 3,792,687,274 (4.09 GB). `CAYLEY_CHUNK` trades the memory beyond the per-vertex array against numpy call overhead. Bitsets were measured instead of a byte per vertex: they took 1.4 to 1.6 times the time at every size, and saved nothing at 19 million vertices, a fifth at 180 to 266 million and 42% at 1.7 billion. That is the trade to revisit if `MAX_CAYLEY_VERTICES` needs raising.

**Limits.**

- The format only reaches Cayley graphs of a semidirect product of two cyclic groups, with published parameters.
- Above `MAX_CAYLEY_VERTICES`, a memory limit rather than one of the format: Taghiyev's (14,10) 8,053,596,813, (15,10) 16,027,646,852 and (16,10) 29,980,608,233, and Rajiv's (18,9) 6645271633, (19,9) 10829019852, (20,9) 16669570133, (17,10) 50125320600, (18,10) 90017766839 and (19,10) 120461699776.
- Yugeswardeenoo's (12,7) 2,219,399 and (16,7) 15,234,375 aren't given as Cayley graphs. Comellas' description pages present his other entries as voltage lifts over groups, one "constructed as a two-copy voltage lift over the semidirect product Z11 ⋊265 Z268". A lift would need its own format.

**Pitfall: two conventions for the group law.** Comellas' description pages give [x, y] × [u, v] = [(x+u) mod m, (y·a^u + v) mod n], which is the one the format fixes and Taghiyev's deposit uses. The random search above, Rajiv, Bhakar and Yugeswardeenoo use the other, which twists the other coordinate. Neither source warns about the other. Reading a witness under the wrong one is usually caught (r^M = 1 (mod N) fails), but not always: Taghiyev's (12,8) passes that and fails only the ranges allowed for r and the elements. Multiplying on the other side is harmless, since g ↦ g⁻¹ is an isomorphism between the two Cayley graphs.

**Converting other authors' parameter files.** Rajiv has Z_m ⋊_t Z_q with (a1, b1)(a2, b2) = (a1 + t^b1 a2, b1 + b2) and the element (a, b) written as the integer a + m b. The format has [x, y][u, v] = [x + u, y r^u + v]. The conversion is

    M = q,  N = m,  r = t⁻¹ mod m,  (a, b) ↦ [b, a r^b mod m]

which is an isomorphism of groups, so the Cayley graph is the same. To check it, test that the map respects the product on 2000 random pairs, and that the search from the identity gives the same layer sizes before and after.

- **Taghiyev** (doi:10.5281/zenodo.24121859): no conversion needed. `gens` is half the connection set, plus a self-inverse generator in `inv` for odd degree. Layer sizes are in the `layers` field of `graphs.json`.
- **Rajiv** (`witnesses/mc_*.json` in each deposit's `data-and-verification.zip`): `gens` is the whole connection set. An `encoding` field states the encoding, except in the files of zenodo.22928337, which use the same one.
- **Bhakar** (`construction.json` files of f4t4nt/degree-diameter-graphs): ⟨x, y | x^N = y^M = 1, y x y⁻¹ = x^r⟩ with x^i y^j numbered i + N j, the same rule with m = N, q = M, t = r. `connection_set` is half the set, with the involution included once for odd degree; the inverse of (a, b) is (−t^(−b) a, −b). Layer sizes are in `verification.txt`.
- **Yugeswardeenoo** (`deg*_diam*_n*.json` in his Zenodo deposits): Z_m ⋊_r Z_n with (i, j) numbered j m + i, so q = n and t = r. Each `unit` with i = j = 0 and `kind` 0 is a generator `val` whose inverse has to be added, and `kind` 1 an involution. Every file looked at had `h: 1`, which by the files' `lift_rule` means a Cayley graph of G itself.
- Bhakar's and Rajiv's files also hold constructions just below the records of late 2026: Bhakar's (6,10) 1394189, (7,8) 264440, (7,10) 6641680, (8,7) 139679, (9,8) 1961370, (9,10) 89543818, (10,7) 624690, (11,9) 81961120, (13,7) 3691038 and (13,8) 36275160, and Rajiv's (14,8) 65017283.

## Explicit graphs from published files

Record graphs up to a few tens of thousands of vertices can be given as sparse6 after converting the authors' files. Check maximum degree d, diameter at most k and not at most k - 1 on the original numbering.

- **Sources.** Comellas' table (https://web.mat.upc.edu/francesc.comellas/delta-d/, files under desc_g/adjacencies/) for records up to about 7000 vertices; Yugeswardeenoo's Zenodo deposits (versions 23691325, 24064364, 24150407, 24284158, 24400414, 24478282, 24593415, 24787217 and 24894895); Rajiv's (zenodo.22907863, 22928337, 23052995, 23057003, 23788455 and 24817972), whose `data-and-verification.zip` holds edge lists (`.edges`, `.edges.xz`) or adjacency lists with line i giving the neighbours of vertex i (`.adj`, `.adj.xz`). Sparse6 strings inside SageMath scripts can be read as text, without running anything.
- **Table typos and lags.** The (6,6) entry 8802 is a typo for 8082 (the incidence graph of H(5), 7812 vertices, plus 270 subdivision vertices); the (8,6) page shows 40537 for 40637; Gupta's (6,6) entry of September 8, 2026 is shown with order 2794, a typo whose real order is unknown. Cross-check orders against the author's own file names.
- **Raw adjacency format.** de Messieres' (5,3) 76 file is in the table's "raw adjacency list" format (first vertex of each row is adjacent to the rest), not the implicit one; read as implicit it looks 6-regular.
- **Zenodo versions.** The DOIs in `literature/sources.yml` are sometimes Zenodo's concept DOI; the files are under the version's own record id, which `https://zenodo.org/api/records/<id>` returns in `id`. Each version of de Messieres' deposit (concept record 23113462) holds only the graphs it adds. The last graph of zenodo.24593415 is (15,5), not (16,5) as the table legend says.
- **Zenodo downloads** of files over about 15 MB were often cut off part way, and the API answered 504 for hours at a time. Resuming with an HTTP range request (`curl -C -`) and comparing the size and MD5 with the record's listing got every file tried, up to 163 MB.
- **Renumbering to fit the size limit.** Renumbering the vertices in breadth-first order from vertex 0, taking neighbours in increasing order of their original number, shrinks the xz of sparse6: (6,8) 80190 from 543 to 419 kB, (12,5) 42352 from 528 to 495 kB, (12,5) 41699 from 501 to 461 kB. Compare the decoded result with the original edge by edge. For (12,5) 43740 it isn't enough (561 to 520 kB); other roots, depth-first order (549 kB) and other xz settings didn't help. Reverse Cuthill-McKee wasn't tried.
- **Rebuilding from a description.** Rajiv's (15,5) 122958 and (12,5) 42525 come with JSON complete enough to rebuild the graph: a base lift (a group, darts and voltages) and an invertible matrix M and vector d over GF(3) per dart, joining x to M x + t d. A stdlib generator of about 100 lines reproduced the edge list of the first exactly in 3 s. The (16,4) 17010 JSON gives only a summary and the edge list.

## Recovering a construction from an adjacency list

Many records are deposited only as adjacency lists, far over the size limit as sparse6. When the graph has a known structure, that structure can be read back off the list and written as a short witness. The check that matters is the last one in each case: the witness, rebuilt, has the same edge set as the deposited list under the vertex map that was found. Everything before it is a way to find candidates. All of this was plain Python with numpy on a laptop.

### Cayley graphs of metacyclic groups

- **Test for a regular group.** Fix one vertex and refine colours: give each vertex the rank of the row made of its colour and the sorted colours of its neighbours, until the number of colours stops growing. If every vertex ends with a colour of its own, then listing the vertices by colour, once with vertex 0 fixed and once with v fixed, gives the only automorphism that could take 0 to v. When that map is an automorphism for every v tried, the graph is a Cayley graph with vertex v as the element taking 0 to v. Refinement took 8 to 12 rounds: 2 s at 140,000 vertices, 4 minutes at 6.6 million.
- **Reading off the group.** A metacyclic group has a cyclic derived subgroup. Of six commutators of random elements, take one of largest order as τ, of order N. With M the order of the graph divided by N, an element σ of order M none of whose powers of prime index lies in ⟨τ⟩ gives a complement; r comes from σ⁻¹τσ = τ^r. Writing each vertex as σ^a τ^b, the neighbours of vertex 0 are the connection set, in the format's coordinates. At most nine random elements were needed to find σ.
- **What it reached.** Yugeswardeenoo's (8,7) 139867, (7,8) 267512, (10,7) 625464, (9,8) 1961496, (7,9) 1336852 and (7,10) 6645690, in under a minute to 97 minutes each, nearly all of it computing automorphisms.
- **Where it stops.**
  - (6,8) 80190 and (6,10) 1407672 are Cayley graphs (trivial stabilizers), but not of a metacyclic group as far as the recipe can tell. For (6,10), six commutators of order 57 gave three different subgroups of order 3, so the derived subgroup isn't cyclic. For (6,8), a Sylow 3-subgroup of a metacyclic group of that order would have an element of order at least 27, and 300 random elements had orders 3, 5, 6, 10, 11, 15, 22, 30 and 33 only, so the group is probably not metacyclic.
  - (12,7) 2219399 and (13,7) 3719898 have vertex stabilizers of order 3 (refinement with one vertex fixed leaves classes of 3). A version that also fixes a neighbour of vertex 0 gets automorphisms one by one, about 5 minutes each at 3.7 million vertices. For (13,7) it found commutators of order 9841 = 13·757, but none of four random automorphisms normalized the subgroup one of them generates.
  - (14,5) 95790 isn't regular (degrees 13 and 14), and (11,7) 1211210 isn't vertex-transitive: refinement gives classes of different sizes from different vertices.
- **Orders with a cube.** Several records have orders with a prime to the third power or more: 3^6 in (6,8), and (10,8) 4574934 = 2 · 3^3 · 7^3 · 13 · 19, (11,8) and (15,7) 9804378 = 2 · 3 · 29^3 · 67, (9,9) 13456702 = 2 · 7 · 23^3 · 79 and (12,8) 20117979 = 3^2 · 7^6 · 19 (zenodo.24787217, 159 to 911 MB each, not downloaded). This suggests groups with an elementary abelian normal subgroup. A witness format for F_p^m ⋊ Z_s, with Z_s acting by a matrix, is the next thing to try on them.

### Quotients by the automorphism group

A graph that isn't vertex-transitive can still have a large automorphism group G. Then a generator can store G and, for one vertex r_i of each orbit, its neighbours, each written as (j, x) for the vertex x·r_j, and rebuild the edges as g·r_i ~ (g x)·r_j for every g in G.

- **Finding the group.** The vertices of an orbit share every invariant, so first sort the vertices by a cheap one: the numbers of vertices at each distance from v, and of edges within each distance class and between consecutive ones, from a breadth-first search to depth 5 from every vertex (in C). Then fix a vertex b of the smallest class and refine colours as [above](#cayley-graphs-of-metacyclic-groups). If every vertex ends with a colour of its own, at most one automorphism takes b to each vertex, so trying each vertex of b's class finds b's whole orbit, and the automorphisms found are all of G, whose order is the orbit's size since b's stabilizer is trivial.
- **What it reached.** Yugeswardeenoo's (12,5) 43740 (zenodo.24894895) falls into 38 classes of the invariant, of sizes 108 to 5832, all multiples of 108. From a vertex of the class of 108, 72 of the maps were automorphisms (4 minutes in Python with numpy): a non-abelian group of order 72, with centre of order 12 and derived subgroup of order 3. It has 610 orbits, 605 of size 72 and 5 of size 36, whose vertices have stabilizers of order 2. The generator gives G by three permutations of 72 points (its left regular representation) and one line per orbit: 54.5 kB, running in 5 s, and the checker took 23 s on its output.
- **Where it stops.** With vertex 0 fixed, six random vertices gave no automorphism, as expected when 0's orbit holds at most 72 of the 43740 vertices; the classes of the invariant are what keep the search short. A graph with a trivial or small automorphism group gains nothing from this.

### Generalized hexagons with subdivided incidences

Yugeswardeenoo's (9,6) 77418, (10,6) 137234, (12,6) 364272 and (14,6) 825086 (zenodo.23691325 and 24478282) are the incidence graph of H(q), q = 8, 9, 11 and 13, with some incidences subdivided: the new vertex on an incidence is joined to its line and its point, the new vertices of a line form a clique, and further edges join new vertices of different lines. A generator for them is the hexagon generator of `cage-10-12-upper-132860` plus the list of changes in its numbering: 60 to 326 kB, the last with its numbers in base 36 to fit.

- **Reading the changes off.** H(q) has girth 12, so the vertices in triangles are exactly the new vertices and the lines with subdivided incidences. A new vertex has one neighbour outside triangles, its point. Putting the edge from its line back and deleting the new vertices leaves a (q+1)-regular bipartite graph H'.
- **The isomorphism from the generated H(q) to H'.** Colour refinement with vertices fixed one at a time doesn't work here: fixing a vertex only splits the others by distance, and the search branched without end. What works uses the fact that two vertices at distance at most 5 are joined by a unique shortest path, so a map known on both ends is known on the path. Map a 12-cycle through a line to one in H' and close under shortest paths; the cycle alone is closed. Add a neighbour of a vertex of the cycle (any image) and a neighbour of the vertex five steps along (each candidate image tried). For q = 8 and 9 the closure is the subhexagon over GF(2) or GF(3), 126 and 728 vertices, and one more vertex outside it, again with each candidate tried, gives everything; for q = 11 and 13 it gives everything at once. 2 to 5 tries, under a minute to 13 minutes.
- **Checker time.** The diameter check of the four generators' outputs took 1, 3.5, 20 and 77 minutes, so (14,6) is over the hour allowed.

## Replacing the inner layers of diameter-three graphs

In some diameter-three graphs the outer vertices stay within distance three of each other when the core is removed. This permits a search on a much smaller graph.

### Keeping the boundary

For the 176-vertex graph of `yugeswardeenoo-2026-11-08`, half the diagonal of the fifth power of the adjacency matrix separates 128 outer vertices (17 or 22), 32 boundary vertices (16) and 16 inner vertices (32). Keep the 512 edges incident to the outer vertices. Each boundary vertex then has four outer neighbours and three free edges. Replace the 16 inner vertices by 24 and use simulated annealing on the 56 non-outer vertices, switching the endpoints of two edges at a time. Count pairs still farther apart than three. The resulting graph is in `degree-diameter-7-3-lower-184`.

For a fast score, precompute the distances up to three in the fixed part. From a non-outer vertex to an outer vertex, try zero, one or two initial variable edges followed by fixed edges. Each outer vertex has only one non-outer neighbour, so these orders suffice. Between two non-outer vertices a shortest path of length at most three is wholly fixed or wholly variable. The sets of variable neighbours fit in 64-bit words.

### Using affine planes inside Delorme's graph

Start with vertices 73 through 584 of [Pelekhaty's numbering](https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/adjacencies/adjD3/n585d9k3_adjlist.txt) of the 585-vertex graph in `delorme85agraphs`. In the two witnesses below the new numbers are 0 through 511. Each of eight branches has eight blocks of eight consecutive vertices. Every two different blocks have one edge between them. Attach q parents to all eight vertices in each block, for degree limit 8+q. Parents in different blocks are now within three steps.

Give each branch a parallel class on each of several affine planes of order q. A line vertex meets its q points and one parent in each of the branch's eight blocks. This fills its degree exactly. A point reaches every outer vertex in at most three steps via a line and a parent. Assignments of parents to lines can therefore be searched branch by branch or in pairs. A line can be duplicated if the points and parents have room.

- For q=4, use two planes over GF(4). Pair six branches into three directions and double each line in the remaining two directions. Join each point to its twin in the other plane and translate within its plane by a fixed nonzero vector parallel to the last direction. For each pair of branches, enumerate the links among eight parents of corresponding blocks, allowing one extra edge at each outer vertex of degree seven. Vary the permutation of the four labels between planes. Six small patterns suffice. See `degree-diameter-12-3-lower-880`, with parents 512–767, points 768–799 and lines 800–879.
- For q=5, use three planes with directions x, x, y, y, x+y, x+2y, x+3y and x+4y modulo five. Translate points from plane 0 to 1 by (1,3) and (2,1), from 1 to 2 by (1,3), (2,1) and (4,2), and from 2 to 0 by (1,1) and (2,3). All edges are undirected. Giving only planes 1 and 2 the extra translation leaves one free edge at every point of plane 0. Duplicate its x+y lines. Match corresponding parents in adjacent pairs of blocks of that branch and choose the four line labels by cyclic shifts. See `degree-diameter-13-3-lower-1032`, with parents 512–831, points 832–906, lines 907–1026 and additional lines 1027–1031.

In both examples the only vertices with spare degree lie in the outer layer. Even the union of their radius-two balls misses some points. Adding one vertex with no changes to the old edges cannot work.

## False twins and the `hamming-lines` format

Adding a false twin of a vertex (a new vertex joined to the same neighbors) keeps the diameter if it's at least 2, and raises by one the degree of each neighbor. So a graph of degree d and diameter k, with a set of S vertices whose neighborhoods are disjoint, gives N(d+1,k) >= n + S. Badaoui and Vaughan used this on Yugeswardeenoo's (16,5) graph on 159744 vertices, with S = 7936, for (17,5). The same trick may lift other records by one degree; it only needs a large set of vertices pairwise at distance at least 3 in the record graph.

That graph is too big for sparse6 under the size limit, but it's made of 624 copies of the Hamming graph H(4,4) whose lines are matched in pairs, each pair joined as K_{4,4}, so the `hamming-lines` format stores only the matching and the clone sources (377 kB). See certificates/README.md. The checker's numpy BFS, from 512 vertices at a time, takes about 2.5 minutes on it; its work grows with n².

## Carrying witnesses over

The statements ask for maximum degree at most d and diameter at most k, so a witness for (d', k') is also one for every (d, k) with d >= d' and k >= k', at the same checking cost. The best carried witness is often well under half the record. Where Bhakar's `construction.json` files (see [above](#the-cayley-metacyclic-witness-format)) have a below-record graph for the constant itself, it does much better.

## Exact line search over one generator's translation

A local search over the connection set of Z_M ⋉ Z_N, [x, y][u, v] = [x + u, y r^u + v], reaches records that independent random tries don't. In any word in the generators, the Z_N part is affine in the translation y_j of one chosen generator j. So with the Z_M parts and the other translations fixed, one pass over the words counts, for every one of the N values of y_j at once, how many group elements stay beyond distance k: an exact "line" through the search space. The search moves to the best value on the line and repeats with another generator. Details that mattered:

- **Words a coset at a time.** For k = 8 and 9 there are too many words to store. Words of length up to k are made from two tables of half-words (meet in the middle), one coset of Z_M at a time, so memory is set by the largest coset, and a larger M makes each line cheaper.
- **Spreading words over the cosets.** The Z_M parts of the generators are chosen (screening about 1000 random sets, then coordinate descent) so that words fall evenly into the cosets. Uneven sets leave some cosets badly covered whatever the translations are.
- **Odd degree.** One involution is needed. Taking N = P₋·P₊ with r^{M/2} ≡ −1 (mod P₋) and +1 (mod P₊) makes the only involutions [M/2, y] with y ≡ 0 (mod P₊), and one of them is used.
- **Inversion symmetry.** The ball of the other generators is closed under inverses, so coset M − c mirrors coset c and only cosets 0..M/2 need scanning (about 1.9× faster).
- **Sieve.** A first pass with part of the targets gives lower bounds on each line value's count. Only values with count 0 after that pass go on, either to the remaining targets or straight to a full breadth-first search, which stops at the first value leaving nothing beyond distance k. For k = 9 this made one exact line take a few hours on 8 threads.
- **Choosing the group.** Treating the elements beyond distance k as random gives λ = n·exp(−Moore(d,k)/n) of them, and a line of length L has about L·exp(−λ'/2) values with none, where λ' is λ times a small factor for how evenly the words spread (about 1.1 for odd degree with one involution, about 1.0 for even degree). That picks n for a given compute budget. For even degree the runs used F_p ⋊ μ_m with m an odd prime and p ≡ 1 (mod 2m). Restarting lines from random points ("hunting") found a record for one odd-degree case; for one even-degree case it found nothing in 25 tries, fewer than that estimate predicts.

Searches that found nothing, for diameter 3:
- **False twins on the newer records.** Twins can't be added to soraixy's (20,3) graph: its degree-19 vertices have only a few degree-19 neighbours. On Rajiv's (16,3) graph, CP-SAT showed the existing twin packings for degree 17 and 18 are already optimal. A wider family of "partial twins" (a copy of a vertex attached to one member of each twin class of its neighbours, which keeps diameter 3 automatically) only matched them in a few hours of CP-SAT, with the upper bound still open.
- **Deleting from lifts.** Removing a perfect matching, an edge, or a fibre from the line lifts of degree 20 breaks diameter 3 for hundreds of thousands of pairs.
- **Line lifts over GF(5).** Two agents separately found that a simple 4-regular controller graph, in which every vertex lies on a triangle and every non-adjacent pair is joined by a non-backtracking walk of length exactly 3, lifts over GF(5) (frame ports, matrices matching the pencils of lines) to a 20-regular graph of diameter 3 on 125 times as many vertices. In this family the conditions are also necessary. Counting allows at most 39 controller vertices. A SAT search with checked LRAT proofs ruled out 37 to 39, and 36 whenever a vertex lies on two triangles. The last case, 36 vertices whose 12 triangles partition the vertex set, is ruled out too: counting the walks shows that the quotient on the triangles is a simple 6-regular graph in which every neighbourhood spans at most 4 edges, and only 3 of the 7849 6-regular graphs on 12 vertices (nauty's `geng 12 -d6 -D6`) pass; all 3 are UNSAT, with LRAT proofs checked by lrat-trim and cake_lpr and the same result from a second, independent encoding. So no controller with 36 or more vertices exists, and this family can't beat the current graphs. Random and voltage-graph searches stall near 30.

## Cutting and filling Rajiv's W(13) compounds (diameter 4)

Rajiv's (17,4), (18,4) and (19,4) graphs (zenodo.23052995, Theorem 3) are compounds Q13(T_m) of m = 4 or 5 copies of the incidence graph of the symplectic quadrangle W(13), joined by perfect matchings, and new vertices each joined to one point and one line of every copy. For (17,4) and (18,4), the point matchings are cut at a set of points and the line matchings at a spread; (19,4) has no cuts. Every point of W(13) is within distance 3 of every line, so such a vertex is within distance 4 of the whole compound. What raised these graphs:
- **Collinear cut points.** The points cut needn't be pairwise non-collinear. A collinear pair of cut points x, b leaves far only pairs of the form (x in copy i, a line through b in an adjacent copy j), and an attached vertex joined to x and to a spread line through b repairs them. The cut set was grown one point at a time and the attachments chosen by local search, scored by the exact number of far pairs (breadth-first search only from the cut points that can be far). The limit was repairing points with four or five collinear partners. A search also found a partial ovoid of W(13) larger than Rajiv's.
- **A core and a block.** Rajiv's (19,4) graph is the 18-regular compound for m = 5 plus a block of attached vertices, each with exactly 10 compound neighbours, which among themselves form a graph of maximum degree at most 9. Replacing the block by a larger graph of maximum degree 9 works up to the number of free compound slots: Cayley graphs of metacyclic groups and voltage lifts of a 2-vertex base graph, found by random search, with 3 to 7% of their own pairs at distance more than 4, then each vertex's 10 compound neighbours chosen by local search on an estimate of the far pairs between block vertices, and an exact repair step using an incremental far-pair count. Cutting the compound as above frees more slots (each cut point frees one per copy). The last far pairs closed with a move that lets a block vertex take a spare compound neighbour of a vertex two steps away in the block.
- **Annealing the point-line matchings.** Between two copies, the matching that joins points of one to lines of the other can be any bijection: a pair of points, or of lines, in different copies is joined by one matching edge and a path of length at most 3 in one copy whatever the bijection is. So these bijections are free to repair far pairs. After cutting, the only pairs that can be far are a cut point x in one copy and a line l in another such that the point of l collinear with x is cut too, and the dual pairs. Simulated annealing on swaps of two edges within one bijection, or within the attachments, with exact walk counts for these pairs, repairs cut sets much larger than the attachments alone can, and it allows general sets of cut lines instead of a spread. The last few hundred far pairs go quickly with directed moves: pick a far pair, walk from both ends, and make the swap that joins the walks.
- **Six quadrangles with one derived.** For six copies of W(13) the degree count needs an even number of pairs of copies, and there are 15. Replacing one copy by its Payne derivation at a point x (points not collinear with x; lines not through x, and the hyperbolic lines through x without x) gives a generalized quadrangle of order (12, 14), whose points and lines have different degrees, and the count closes at degree 19. Some points of the other copies then have no neighbour among the derived copy's points; choosing them as a set with few collinear pairs and annealing the bijections as above repairs their far pairs. The same parity trick works for other odd q, but only q = 13 beat the known graphs at diameter 4 for degrees 16 to 20.
- **Spare-slot insertion.** A new vertex joined to at most d vertices of degree below d, whose balls of radius k − 1 together cover the graph, keeps the diameter at most k; a false twin is the case where the set is a vertex's neighbourhood. A greedy cover over bitsets of the balls finds such a set for Rajiv's original (19,4) graph, whose many vertices of degree 18 leave room for several, but for none of the other non-regular sparse6 records with d = 8 to 20 and k = 3 to 5. Counting the slots against the cover sizes rules it out for carrying (d−1,k) records to (d,k) at k = 5.

Searches that found nothing, for diameter 4 and 5:
- **Line lifts over F_q^4 and F_q^5.** The (12,4), (13,4), (14,4), (15,4), (16,4) and (20,4) records are line lifts over F_3^4 or F_5^4 with a single chart for all controller vertices ((12,4) and (20,4) were rebuilt edge for edge from a chart and controller permutations), and the (15,5), (16,5), (18,5) and (20,5) records are line lifts over F_q^5. Searches for larger controllers with the records' own charts found none: exhaustive in the families containing the records for (12,4) and (20,4); for the (18,5) chart over F_3^5, Cayley controllers of order 841 to 1008, metacyclic and others such as PSL(2,7) × Z_6, left at least 2 pairs of controller vertices uncovered. A new chart over F_4^4 worked at 64 controller vertices but stalled a few pair orbits short at 68 to 72.
- **Deleting from larger records.** Every edge of the (20,4) record is the only path of length at most 4 for some pair, so no matching can be removed to lower the degree.

## Cutting and filling the hexagon compounds (diameter 6)

The compounds of Gómez and Fiol join m copies of the incidence graph of the split Cayley hexagon H(q) by perfect matchings, for degree q + m and diameter 6. As for W(13) above, every point of H(q) is within distance 5 of every line, so some of the matchings that preserve type can be cut at sets of points and lines, and new vertices joined to one freed point and one freed line of every copy (Rajiv, `rajiv-2026-09c`). What allows much larger cut sets here:
- **Cut points on a Hermitian spread.** Cut the points on the q^3 + 1 hexagon lines in a hyperplane that meets the quadric in an elliptic quadric. These lines are pairwise at distance 6, so two cut points are collinear only on one of them, and every detour around a cut edge still has length at most 6. No search is needed, and counting tangent lines shows that no larger set works by this argument.
- **Cut lines that meet.** The cut lines can be any set if each new vertex holds the same line in every copy and the new vertices of two cut lines that meet are adjacent. It is then enough that each cut line meets no more others than a new vertex has degree to spare, and simulated annealing finds such sets quickly. Without that rule, a set in which each line meets at most one other works.
- **Symmetry first.** The spread is invariant under a cyclic subgroup of SU(3,q), of order 37, 157 and 241 for q = 11, 13 and 16, which acts semiregularly on points and lines. Choosing the cut lines, the attachments and the edges between new vertices as unions of its orbits leaves one breadth-first search per orbit, which the `automorphisms` field of a witness can use. The few far pairs left between new vertices went by exchanging orbits of attachments.
- **Two copies.** The Gómez-Fiol construction needs m(m − 1)/2 to be even. Two copies still work at degree q + 3: the points of copy 1 are matched both to the lines and to the points of copy 2, which covers all pairs between the copies. This leaves room for false twins of points of copy 1, at most two on each line, besides the new vertices on the cut points.

The arguments were checked by breadth-first search from every vertex for small q (5, 7 and 8) before building the large graphs.

What didn't help: with five copies at q = 13, a version with more orbits of cut points and lines stalled with about 124 far pairs left (its new vertices have only 8 neighbours among themselves, so many pairs of them depend on paths through the hexagons). Other symmetry groups for choosing the twins (orders 17, 91 and 273, a 17 × 17 torus, or none) gave no real gain.

## Upper bounds below the Moore bound: Damerell's argument in Lean

`LeapsInBounds.Proofs.DegreeDiameterDamerell` proves N(d,k) <= M(d,k) - 2 for odd d and k >= 3, one pair (d,k) at a time, by Damerell's argument (`damerell-1973`) as presented in Steller's MSc thesis (University of Delaware, 2020), chapter 5.

- **Shape of the proof.** A graph of order M - 1 is d-regular, since a vertex of smaller degree leaves out at least 1 + (d-1) + ... + (d-1)^(k-1) vertices. For odd d that's impossible: M - 1 = d(1 + (d-1) + ... + (d-1)^(k-1)) is odd, and a regular graph of odd degree has an even number of vertices. At order M every layer around every vertex is full, so the distance-i matrices are polynomials G_i(A), A is a root of (X - d)F with F = G_0 + ... + G_k, and tr(A^a) is known for a <= k. The trace of p(A), for p = (X - d)F/(X - λ), computed from the eigenvalues and from these traces, gives the multiplicity of a root λ of F. This replaces Biggs' formula through left eigenvectors and needs only Mathlib's spectral theorem. The lemmas in `DegreeDiameterMooreGraph`, `DegreeDiameterDamerellSpectral` and `DegreeDiameterDamerellFinal` don't depend on the pair.
- **Per-pair data instead of the trigonometric analysis.** Steller derives the closed form of the multiplicity (Theorem 5.6) and locates the roots of F (Lemmas 5.6 to 5.8) for all k at once. The Lean proof instead checks, for each pair:
  - the identity Φ N - d(λ² - 4(d-1))(λ - d)F' = S F by `ring`, where Φ comes from the traces and N is the denominator of Damerell's formula for the multiplicity;
  - k + 1 points at which F alternates in sign, so its k roots are simple;
  - that one of the intervals lies between consecutive integers and has both ends with square at most 4(d-1), so the root in it is irrational with λ² < 4(d-1).
- **How the data was computed.** A short sympy script did this; it isn't needed to check anything, since Lean checks the data.
  - S is the quotient of the left side by F over the rationals, with remainder zero.
  - For the points, scan the odd multiples of 1/8 in [-B, B], with B = floor(2 sqrt(d-1)) + 2, and keep the k intervals where F changes sign. Take the first interval with both ends in some [t, t+1] and squares at most 4(d-1). The points are the left ends of the intervals up to that one and the right ends from it on.
  - It found the data, with S quadratic, for every odd d from 3 to 19 and k from 3 to 10, which suggests the identity can be proved for all k at once.
- **Pitfalls.**
  - A grid of multiples of 1/4 hits integer roots: F has the root 5 for (11,4) and -3 for (19,4).
  - `decide` evaluates the coefficient recursions (`fco`, `cf`), which aren't memoized and grow exponentially in k. They are fast up to k = 10; larger k wasn't tried.
  - Give the functions that the per-pair theorems mention the same parameter types, here `d k : ℕ` with integer coefficients cast to ℝ inside the definitions. With d an integer in some and a natural number in others, `simp only` misses rewrites hidden behind casts such as `((5 : ℕ) : ℤ)`.
- **Where it stops.**
  - For even d the parity step fails, so the argument gives only M - 1. Order M - 1 then needs the nonexistence of graphs of defect 1 (`bannai-ito-1981`, with Kurosawa and Tsujii 1981; see Finding sources below).
  - Nothing below M - 2: published bounds below it rest on excluding graphs of defect 2 or more (`feria-puron-miller-pineda-2010`; for d = 3, `jorgensen-1992` and `miller-pineda-2009`), which this argument doesn't reach.
- **Related.** `CageCubicSeven` rules out the cubic Moore graph of diameter 3 in another way: Hoffman and Singleton's adjacency identity, with traces taken modulo 7.
- **Ideas.**
  - A proof for all k would need the general form of the multiplicity and the trigonometric location of the roots.
  - For defect 1 with even d, `trace_adj_pow` and `multiplicity_relation` may carry over to the matrix equation of Bannai-Ito and Kurosawa-Tsujii.

## Excluding defect 2 for d = 3: counting walks in Lean

`CubicJorgensen` proves that no cubic graph of diameter k >= 4 has defect 2 (`jorgensen-1992`), and `DegreeDiameterCubicJorgensen` combines it with `DegreeDiameterDamerell`, the parity of cubic graphs and a ball bound for graphs with a vertex of degree at most 2 (`DegreeDiameterCubicReduce`).

- **Counting instead of BFS layers.** From any vertex of a cubic graph there are 3·2^k - 2 non-backtracking walks of length at most k (`CubicWalks.card_nbwLE`). If every vertex is within distance k, the order is that number minus the excess Σ_w (number of walks ending at w - 1), so defect δ means every vertex has exactly δ excess walks. "x lies on one more short cycle" then reads "x has more than δ excess walks", and a vertex whose excess walks are all known is saturated: any new pair of walks with a common end contradicts it.
- **Repeats are cycles.** With walks of length at most k - 1 unique, two different walks with a common end leave the start and reach the end in different directions and close a cycle of length 2k - 1 or 2k (`cycle_of_repeat`); `rebalance` turns two walks that meet, of total length at most 2k, into such a pair.
- **What worked.** Writing each step of the paper as "this vertex is saturated by these named walks" and building the new walks by prepending, appending and reversing, with their positions recorded, rather than through cycle maps on `ZMod n`. Some published steps are only sketched; the proofs here follow the published outline but several cases were reworked.
- **Defect 4.** A proof along the same lines that excludes defect 4 for k >= 5 (`miller-pineda-2009`) also exists, built on these modules, but with its imports it is about 0.7 MB of Lean, over the 500 kB evidence limit, so it isn't here.

## Excluding small defects for d >= 4, k >= 4: counting eigenvalues in Lean

The `DegreeDiameterWindow_<d>_<k>` modules prove upper bounds below the Moore bound M = M(d,k) by excluding each order M - e on its own. The general part is in the `RegularWindow*` modules; each pair only adds data that Lean's kernel evaluates (`decide +kernel`). The method, including the integer eigenvalue counts and the linear-programming certificates, is Sitjar's for k = 3 (Zenodo 10.5281/zenodo.25207252, sections 8 and 9), whose paper has bounds at k = 3 at least as strong as this gives. What follows is the version for k >= 4.

- **Windows.** A graph of order M - e, for e small, is d-regular, and G(A) = J + B, where G is the sum of the non-backtracking walk polynomials F_0, ..., F_k, J is the all-ones matrix and B >= 0 counts the extra walks, with row sums e. So every eigenvalue x other than d has |G(x)| <= e, which leaves k short disjoint intervals, one around each root of G. The number of eigenvalues in each is an integer.
- **Traces.** For e <= d a cycle shorter than 2k - 1 would cost more than e extra walks, so tr F_i(A) and tr(F_i(A) B) are known or bounded for i < k, and the walk matrices F_i(A), i < k, have disjoint supports. That also bounds tr(F_i(A) X) for the nonnegative matrices X = B² - e and X = B³ - (2e - 1)B. For e from d + 1 to 2d - 1 there can be cycles of length 2k - 2, but at most one through each vertex, and every bound is affine in the number r of vertices on them, so only r = 0 and r = n matter.
- **Certificates.** An integer combination of F_i G^j, j <= 3, that is at least w_s on window s bounds the weighted count Σ w_s n_s. Two of them, with weights w and -w, exclude the order if no integer lies between the bounds. Where no pair does, several inequalities leave a small box of integer points, and each point violates one of them (`RegularWindowCuts`). Rows F_i with i >= k may be used with coefficients <= 0, since their traces are nonnegative.
- **Finding them.** A linear program for each weight vector. In the monomial or walk basis, double precision loses about 2e-7 n, too much for large n. Writing the combination in the Hermite basis at the roots of G, computed with 110 digits, makes the program well scaled, at 0.02 to 0.1 s each. Then round to the smallest denominator that passes an exact check. The dual solutions show which weight vectors to try next.
- **Lean.** Positivity on a window is checked by Horner's scheme and bisection on integer polynomials (`RegularWindowPoly`). One module per pair, split into parts for the larger ones: one per degree needed over 5 GB of memory.
- **Controls.** The same search doesn't exclude the known graphs of small defect, (4,2), (5,2) and (3,3).

Where it stops:
- **k = 4 and part of k = 5.** There are integer counts that satisfy every inequality above, so no certificate of these kinds exists for the next e. A sharper bound on the traces with B² is needed.
- **k = 6.** The intervals for Σ w_s n_s are typically 1 to 3.5 wide, just too wide.
- **e >= 2d.** From there cycles of length 2k - 3 can occur. The trace bounds have an analogue for e = 2d and 2d + 1, not tried in Lean; for many pairs with k >= 7 the bound stops at 2d for this reason only.

Defect 2 for d odd and k even is also excluded by Lemma 2.15 of `garbe-2014` whenever F_0 + ... + F_k takes neither value 2 nor -2 at an integer: a one-line check that succeeds for every odd d from 5 to 2001 and even k from 4 to 40 except (5,4), and its Theorem 1.3 covers k = 4.

## Finding sources

- Comellas' per-diameter entry pages (nine, dated separately) hold "Former result" chains showing records beaten within a day, which the main table hides. Entry pages for orders above about 20,000 lag the table and have no per-entry history for diameters 7 to 10; intermediate steps there come only from dated deposits (Rajiv's, Yugeswardeenoo's and Taghiyev's Zenodo records, Bhakar's commit dates).
- Authors' own repositories can be ahead of the table: Mizuno's (rmizuno42/ddp) marks results with `exceeds_table` and dates each graph in `results.json`.
- Comellas' table covers only degrees 3 to 16. For degrees 17 to 20, the sources are Loz-Pineda-Villavicencio (tables 1-9; N(20,9) >= 12,951,451,931 in Table 8 equals Loz-Širáň's old (16,10) number but is not a transcription error), PolarStar (Lakhotia et al., arXiv:2302.07217, diameter 3), Isham-Lakhotia-Monroe-Petrini (arXiv:2608.27253) and Rajiv's papers.
- Some of Comellas' entries link an edge list that returns 404 but also a SageMathCell script (`sagecell.sagemath.org/?q=...`). The HTML that link returns holds the script's code URL-encoded inside `decodeURIComponent('...')`, with the graphs as sparse6 strings. The (10,4) 2632 script (`?q=qirfur`) defines two graphs that aren't isomorphic (136 and 137 triangles).
- combinatoricswiki.org serves a certificate for the wrong host, so its degree-diameter page can't be fetched; use the Wayback snapshot of 2026-11-15.
- Zenodo's full-text search is close to useless for finding deposits. The reliable route is the table legend plus each author's own DOI series.
- Kerem Ozdemir's Zenodo record 23685374 (diameter-2 Cayley graphs for degrees 18 to 20 and more) improves only the Cayley table, not the general one.
- Defect-1 nonexistence for regular graphs (Bannai-Ito 1981) is stated only in a closing remark, without a full proof; Jørgensen 1992, Conde-Gimbert 2009 and Miller-Pineda-Villavicencio 2009 confirm the upper bounds credited to them. The (17,2) graph of order 274 in Loz-Pineda-Villavicencio is the EFH-Brown graph of Erdős-Fajtlowicz-Hoffman 1980.
- An improved Moore bound for girths seven and eleven (arXiv:2611.26037) is about girth, so it belongs to the cage family.

## Ideas

- A witness format for voltage lifts would reach records that `cayley-metacyclic` can't, such as (12,7) and (16,7). A lift of a base graph B over a group G has one orbit per vertex of B, so the diameter follows from |V(B)| searches instead of n.
- For k = 3 and 4 with d ≥ 10, and (5,6) and (7,5), records are within reach of explicit graphs, so better constructions matter: semidirect products with non-cyclic kernels, as in Loz's and the Exoo tables; hill-climbing on the connection set; and algebraic constructions for diameter 3, such as voltage graphs over Brown polarity graphs.
- False twins on other record graphs, as above.
