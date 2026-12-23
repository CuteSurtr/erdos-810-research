# Checked examples

**Partial results only. Not refereed. Novelty not yet confirmed.**

Run `python3 check.py` (standard library only, under a second). It rechecks every file here from its edge list.

- `two_lifts/mXX.json`: a graph on `2m` vertices with `m(m − 1)` edges, properly coloured with at most `2m` colours so that every 4-cycle
  gets four different colours, for `m = 4, …, 19, 21, 29`. The largest has 812 edges on 58 vertices, about `0.2414n²`.
  Each entry `[u, v, c, p]` stands for the two edges `(u, i)–(v, i xor p)`, `i = 0, 1`, both of colour `c`.
- `star_k16_16.json`: a star edge-colouring of `K_{16,16}` with 32 colours, given as a 16 × 16 table. A star edge-colouring is proper and has
  no 2-coloured 4-edge path or 4-cycle.

These are single small examples. They say nothing about large `n` and do not answer Erdős problem #810. Whether they are new has not been
established.
