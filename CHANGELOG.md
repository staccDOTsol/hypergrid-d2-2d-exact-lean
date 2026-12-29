# Changelog

## 2026-12-29T22:58:18Z - Initial publication

- **Summary:** Published standalone zero-import Lean `4.37.1` proof of the exact induced saturation number `sat*([t1] x [t2], D_2) = t1 + t2 - 1` for all `t1, t2 >= 1` and `sat*([t]^2, D_2) = 2 * t - 1` for all `t >= 1` via full coordinate projection, bipartite connectivity of `F` on `[t1] + [t2]`, and the L-shaped maximal chain `canonChain2`.
- **Changed files:** `HypergridD2_2DExact.lean`, `README.md`, `CHANGELOG.md`, `LICENSE`, `.github/FUNDING.yml`, `SHA256SUMS.txt`.
- **Metrics:** `HypergridD2_2DExact.lean` (`1,157` lines, `59,773` bytes, `53` public theorems, SHA-256 `27ed7150db6f757ddd24f08f1a6dff807fa3758e0191e80bc961b5aff0e7bf37`).
- **Verification:** `lean -DautoImplicit=false HypergridD2_2DExact.lean` exit `0` (`0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`/`native_decide`); `14/14` checked theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` verified `5/5 OK`.
