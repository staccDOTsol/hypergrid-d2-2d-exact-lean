> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Exact Induced Saturation Number of the Diamond Poset `D_2` in 2D Hypergrids (`[t1] x [t2]`)

Standalone, zero-import, zero-Mathlib Lean 4 (`v4.37.1`, `-DautoImplicit=false`) proof determining the exact induced poset saturation number of the 4-element diamond poset `D_2` (`K_{1,2,1}` / `Q_2`) in every 2-dimensional hypergrid `[t1] x [t2]` and square hypergrid `[t]^2`:

```text
sat*([t1] x [t2], D_2) = t1 + t2 - 1   for all t1 >= 1, t2 >= 1
sat*([t]^2, D_2)       = 2 * t - 1     for all t >= 1
```

For 2D hypergrids, this upgrades the general `Omega(sqrt(n))` dichotomy lower bound in Ciceksiz, Falgas-Ravry, Lato, and Sharifzadeh (`arXiv:2604.12641`, Apr 2026) and generalizes the Boolean-lattice diamond theorem `sat*([2]^n, D_2) = n + 1` (Ivan and Jaffe) to an exact closed formula on every `[t1] x [t2]` and `[t]^2`.

## Main Theorems (`HypergridD2_2DExact.lean`)

- `HypergridD2_2DExact.sat_grid2_D2_exact`:
  For all `t1 >= 1` and `t2 >= 1`, `canonChain2 t1 t2` is duplicate-free and induced-`D_2`-saturated in `[t1] x [t2]` of exact cardinality `t1 + t2 - 1`, and every duplicate-free induced-`D_2`-saturated subset `F` of `[t1] x [t2]` satisfies `t1 + t2 - 1 <= F.length`.
- `HypergridD2_2DExact.sat_grid_sq_D2_exact`:
  Corollary `sat*([t]^2, D_2) = 2 * t - 1` for all `t >= 1`.
- `HypergridD2_2DExact.grid2_hit_every_col`, `HypergridD2_2DExact.grid2_hit_every_row`:
  Every induced-`D_2`-saturated family in `[t1] x [t2]` intersects every column and every row.
- `HypergridD2_2DExact.grid2_bipartite_connected`:
  The bipartite graph on `[t1] + [t2]` with edge set `F` is connected for every induced-`D_2`-saturated family `F` in `[t1] x [t2]`.
- `HypergridD2_2DExact.grow_spanning_edges`:
  Elementary spanning-tree edge bound: every connected bipartite graph on `[t1] + [t2]` has at least `t1 + t2 - 1` edges.

## Proof Overview

1. **Upper bound (`canonChain2`):** The canonical L-shaped maximal chain `{(x, 0) : x < t1} union {(t1 - 1, y) : 0 < y < t2}` has cardinality `t1 + t2 - 1`, contains no induced `D_2`, and every missing point `(x, y)` satisfies `x < t1 - 1` and `y > 0`, forming an induced `D_2` with `(0, 0)`, `(t1 - 1, 0)`, and `(t1 - 1, t2 - 1)`.
2. **Full coordinate projection (`empty_col_has_free_pt`, `grid2_hit_every_col`, `grid2_hit_every_row`):** If a column `c` is empty, splitting `F` into `F_<` (`x < c`) and `F_>` (`x > c`) yields an uncovered point `(c, y)` in every case. When `P = {u in F_< : exists v in F_>, u.2 <= v.2}` is nonempty, picking `u in P` maximizing `(u.1, u.2)` makes `Z = (c, u.2)` `D_2`-free in `F`. Row coverage follows by coordinate swap symmetry.
3. **Bipartite connectivity (`exists_covering_cross`, `grid2_free_mixed_of_comp`, `grid2_free_mixed_of_all_inc`):** Suppose `F subset (A1 x A2) union (B1 x B2)` for a nontrivial bipartition `[t1] = A1 + B1`, `[t2] = A2 + B2`.
   - If some comparable cross-pair exists, pick a covering cross-pair `(p, q)` maximizing `p.2` and then minimizing `q.1`; then `Z = (p.1, q.2)` is mixed (`Z not in F`) and `D_2`-free in `F`.
   - If all cross-pairs are incomparable, pick a cross-pair `(u, v)` with `u.1 < v.1` and `u.2 > v.2` minimizing `v.1 + u.2`; then `Z = (v.1, u.2)` is mixed and `D_2`-free in `F`.
4. **Edge count (`grow_spanning_edges`):** Repeatedly adding crossing edges to a growing vertex set yields `t1 + t2 - 1 <= F.length`.

## Verification

Tested on Lean `4.37.1` (`arm64-apple-darwin24.6.0`):

```bash
lean -DautoImplicit=false HypergridD2_2DExact.lean
```

- Exit code `0`, `0` errors, `0` warnings.
- `0` imports (zero Mathlib, zero Std), `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `1,157` lines, `59,773` bytes, `53` theorems (`53` public).
- SHA-256 (`HypergridD2_2DExact.lean`): `27ed7150db6f757ddd24f08f1a6dff807fa3758e0191e80bc961b5aff0e7bf37`.

Axiom check (`14/14` checked theorems, `AX_RC=0`, all strictly `[propext, Classical.choice, Quot.sound]`):

`canonChain2_length`, `canonChain2_nodup`, `canonChain2_isGrid2D2Sat`, `empty_col_has_free_pt`, `grid2_hit_every_col`, `grid2_hit_every_row`, `exists_covering_cross`, `grid2_free_mixed_of_comp`, `grid2_free_mixed_of_all_inc`, `grid2_bipartite_connected`, `grow_spanning_edges`, `sat_grid2_D2_ge`, `sat_grid2_D2_exact`, `sat_grid_sq_D2_exact`.

## Author & Attribution

Author: Jarett Dunn (`@staccoverflow`).

Prior art credited: R. Altar Ciceksiz, Victor Falgas-Ravry, Sabrina Lato, and Maryam Sharifzadeh, *Induced poset saturation in the hypergrid* (`arXiv:2604.12641`, Apr 2026), and Ivan and Jaffe's exact Boolean-lattice diamond saturation theorem `sat*([2]^n, D_2) = n + 1`.

## Scope Note

This repository proves the exact formula `sat*([t1] x [t2], D_2) = t1 + t2 - 1` for all 2D hypergrids (`n = 2`, all `t1, t2 >= 1`). The general higher-dimensional conjecture `sat*([t]^n, D_2) = (t - 1) * n + 1` for `n >= 3` and `t >= 3` remains open.

## License

MIT License. See [LICENSE](LICENSE).
