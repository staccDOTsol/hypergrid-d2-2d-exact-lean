/-
  Exact induced poset saturation number of the diamond D_2 (K_{1,2,1}) in
  every 2D hypergrid [t1] x [t2]:

    sat*([t1] x [t2], D_2) = t1 + t2 - 1   for ALL t1, t2 >= 1,
    sat*([t]^2, D_2)       = 2 * t - 1     for ALL t >= 1.

  Proof outline (elementary, zero external dependencies):
  1. Upper bound (canonChain2): the canonical L-shaped maximal chain
     (0,0) -> (t1-1, 0) -> (t1-1, t2-1) has size t1 + t2 - 1, is D_2-free,
     and every missing point (x, y) has x < t1 - 1 and y > 0, forming an
     induced D_2 with (0, 0), (t1 - 1, 0), and (t1 - 1, t2 - 1).
  2. Full coordinate projection (grid2_hit_every_col, grid2_hit_every_row):
     every D_2-saturated family F in [t1] x [t2] hits every column x in [t1]
     and every row y in [t2]. If a column c is empty, splitting into F_< and
     F_> leaves an uncovered point (c, y): if some u in F_< lies below some
     v in F_>, picking u in {u in F_< : exists v in F_>, u.2 <= v.2}
     maximizing (u.1, u.2) makes Z = (c, u.2) D_2-free in F.
  3. Bipartite connectivity (grid2_bipartite_connected): for any bipartition
     [t1] = A1 + B1, [t2] = A2 + B2 with F subset (A1 x A2) u (B1 x B2),
     either:
     - some comparable cross-pair exists, in which case picking a covering
       cross-pair (p, q) maximizing p.2 and then minimizing q.1 makes
       Z = (p.1, q.2) D_2-free in F (grid2_free_mixed_of_comp), or
     - all cross-pairs are incomparable, in which case picking a cross-pair
       (u, v) with u.1 < v.1 and u.2 > v.2 minimizing v.1 + u.2 makes
       Z = (v.1, u.2) D_2-free in F (grid2_free_mixed_of_all_inc).
  4. Connected bipartite graph edge bound (connected_bipartite_edges_ge):
     a connected bipartite graph on [t1] + [t2] has at least t1 + t2 - 1 edges.

  Standalone Lean 4.37.1 proof (-DautoImplicit=false, zero imports, zero
  Mathlib, zero Std, zero set_option, zero sorry, zero native_decide;
  standard axioms only).

  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace HypergridD2_2DExact

-- ============================================================================
-- Section 0: Basic List helpers (Init-only)
-- ============================================================================

theorem nodup_cons_mem_false {α : Type} {a : α} {as : List α}
    (hnd : (a :: as).Nodup) (hm : a ∈ as) : False :=
  (List.nodup_cons.mp hnd).1 hm

theorem erase_length_of_mem {α : Type} [DecidableEq α] {a : α} {l : List α}
    (h : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    rw [List.erase_cons]
    by_cases hba : b = a
    · subst hba; simp
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      rw [hbeq]
      simp only [Bool.false_eq_true, ite_false, List.length_cons]
      have ha' : a ∈ bs := (List.mem_cons.mp h).resolve_left (fun e => hba e.symm)
      have := ih ha'
      omega

theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun e : x = a => han (e ▸ hx))).mpr
        (hsub x (List.mem_cons_of_mem a hx))
    have h1 := ih has hsub'
    have h2 := erase_length_of_mem ha2
    simp only [List.length_cons]
    omega

theorem exists_min_in_list {α : Type} (score : α → Nat) {l : List α} (hne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, score x ≤ score y := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
      rw [List.mem_singleton.mp hy]
      exact Nat.le_refl _
    | cons b bs =>
      obtain ⟨m, hm, hmin⟩ := ih (by simp)
      by_cases ham : score a ≤ score m
      · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · exact Nat.le_trans ham (hmin y hy')
      · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hmin y hy'

theorem exists_max_in_list {α : Type} (score : α → Nat) {l : List α} (hne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, score y ≤ score x := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
      rw [List.mem_singleton.mp hy]
      exact Nat.le_refl _
    | cons b bs =>
      obtain ⟨m, hm, hmax⟩ := ih (by simp)
      by_cases ham : score m ≤ score a
      · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax y hy') ham
      · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hmax y hy'

theorem nodup_filter_ok {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    rw [List.filter_cons]
    cases hp : p a
    · exact ih has
    · exact List.nodup_cons.mpr ⟨fun hm => han (List.mem_filter.mp hm).1, ih has⟩

-- ============================================================================
-- Section 1: 2D Hypergrid [t1] x [t2] and Induced Diamond D_2
-- ============================================================================

abbrev Pt (t1 t2 : Nat) := Fin t1 × Fin t2

def le2 {t1 t2 : Nat} (p q : Pt t1 t2) : Prop :=
  p.1.val ≤ q.1.val ∧ p.2.val ≤ q.2.val

def lt2 {t1 t2 : Nat} (p q : Pt t1 t2) : Prop :=
  le2 p q ∧ p ≠ q

def inc2 {t1 t2 : Nat} (p q : Pt t1 t2) : Prop :=
  ¬ le2 p q ∧ ¬ le2 q p

def swapPt {t1 t2 : Nat} (p : Pt t1 t2) : Pt t2 t1 := (p.2, p.1)

def revPt {t1 t2 : Nat} (p : Pt t1 t2) : Pt t1 t2 :=
  (⟨t1 - 1 - p.1.val, by have := p.1.isLt; omega⟩,
   ⟨t2 - 1 - p.2.val, by have := p.2.isLt; omega⟩)

theorem le2_refl {t1 t2 : Nat} (p : Pt t1 t2) : le2 p p :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem le2_trans {t1 t2 : Nat} {p q r : Pt t1 t2}
    (h1 : le2 p q) (h2 : le2 q r) : le2 p r :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

theorem le2_antisymm {t1 t2 : Nat} {p q : Pt t1 t2}
    (h1 : le2 p q) (h2 : le2 q p) : p = q :=
  Prod.ext (Fin.ext (Nat.le_antisymm h1.1 h2.1)) (Fin.ext (Nat.le_antisymm h1.2 h2.2))

theorem lt2_of_le_of_lt1 {t1 t2 : Nat} {p q : Pt t1 t2}
    (h1 : p.1.val < q.1.val) (h2 : p.2.val ≤ q.2.val) : lt2 p q :=
  ⟨⟨Nat.le_of_lt h1, h2⟩, fun e => by subst e; omega⟩

theorem lt2_of_le_of_lt2 {t1 t2 : Nat} {p q : Pt t1 t2}
    (h1 : p.1.val ≤ q.1.val) (h2 : p.2.val < q.2.val) : lt2 p q :=
  ⟨⟨h1, Nat.le_of_lt h2⟩, fun e => by subst e; omega⟩

theorem lt2_trans {t1 t2 : Nat} {p q r : Pt t1 t2}
    (h1 : lt2 p q) (h2 : lt2 q r) : lt2 p r :=
  ⟨le2_trans h1.1 h2.1, fun e => h1.2 (le2_antisymm h1.1 (e ▸ h2.1))⟩

theorem lt2_of_le_of_lt {t1 t2 : Nat} {p q r : Pt t1 t2}
    (h1 : le2 p q) (h2 : lt2 q r) : lt2 p r :=
  ⟨le2_trans h1 h2.1, fun e => h2.2 (le2_antisymm h2.1 (e ▸ h1))⟩

theorem lt2_of_lt_of_le {t1 t2 : Nat} {p q r : Pt t1 t2}
    (h1 : lt2 p q) (h2 : le2 q r) : lt2 p r :=
  ⟨le2_trans h1.1 h2, fun e => h1.2 (le2_antisymm h1.1 (e ▸ h2))⟩

theorem inc2_symm {t1 t2 : Nat} {p q : Pt t1 t2} (h : inc2 p q) : inc2 q p :=
  ⟨h.2, h.1⟩

theorem inc2_cases {t1 t2 : Nat} {p q : Pt t1 t2} (h : inc2 p q) :
    (p.1.val < q.1.val ∧ q.2.val < p.2.val) ∨
    (q.1.val < p.1.val ∧ p.2.val < q.2.val) := by
  have h1 := h.1
  have h2 := h.2
  unfold le2 at h1 h2
  by_cases hx : p.1.val < q.1.val
  · left; exact ⟨hx, by omega⟩
  · right
    by_cases hy : p.2.val < q.2.val
    · exact ⟨by omega, hy⟩
    · exfalso; apply h2; exact ⟨by omega, by omega⟩

theorem inc2_of_nw {t1 t2 : Nat} {p q : Pt t1 t2}
    (hx : p.1.val < q.1.val) (hy : q.2.val < p.2.val) : inc2 p q :=
  ⟨fun h => by have := h.2; omega, fun h => by have := h.1; omega⟩

theorem inc2_of_se {t1 t2 : Nat} {p q : Pt t1 t2}
    (hx : q.1.val < p.1.val) (hy : p.2.val < q.2.val) : inc2 p q :=
  inc2_symm (inc2_of_nw hx hy)

def isD2 {t1 t2 : Nat} (a b c d : Pt t1 t2) : Prop :=
  lt2 a b ∧ lt2 a c ∧ lt2 b d ∧ lt2 c d ∧ inc2 b c

def hasD2 {t1 t2 : Nat} (F : List (Pt t1 t2)) : Prop :=
  ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, isD2 a b c d

def isGrid2D2Sat {t1 t2 : Nat} (F : List (Pt t1 t2)) : Prop :=
  F.Nodup ∧ ¬ hasD2 F ∧ ∀ z : Pt t1 t2, z ∉ F → hasD2 (z :: F)

theorem isD2_swap_mid {t1 t2 : Nat} {a b c d : Pt t1 t2}
    (h : isD2 a b c d) : isD2 a c b d :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, inc2_symm h.2.2.2.2⟩

theorem isD2_replace_bot {t1 t2 : Nat} {a a' b c d : Pt t1 t2}
    (hle : le2 a' a) (h : isD2 a b c d) : isD2 a' b c d :=
  ⟨lt2_of_le_of_lt hle h.1, lt2_of_le_of_lt hle h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem isD2_replace_top {t1 t2 : Nat} {a b c d d' : Pt t1 t2}
    (hle : le2 d d') (h : isD2 a b c d) : isD2 a b c d' :=
  ⟨h.1, h.2.1, lt2_of_lt_of_le h.2.2.1 hle, lt2_of_lt_of_le h.2.2.2.1 hle, h.2.2.2.2⟩

theorem d2_of_add {t1 t2 : Nat} {F : List (Pt t1 t2)} {z : Pt t1 t2}
    (hfree : ¬ hasD2 F) (hadd : hasD2 (z :: F)) :
    (∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, isD2 z b c d) ∨
    (∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, isD2 a b c z) ∨
    (∃ a ∈ F, ∃ b ∈ F, ∃ d ∈ F, isD2 a z b d) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hD⟩ := hadd
  rcases List.mem_cons.mp ha with rfl | ha'
  · have hb' : b ∈ F := (List.mem_cons.mp hb).resolve_left (fun e => hD.1.2 e.symm)
    have hc' : c ∈ F := (List.mem_cons.mp hc).resolve_left (fun e => hD.2.1.2 e.symm)
    have hd' : d ∈ F := (List.mem_cons.mp hd).resolve_left (fun e =>
      (lt2_trans hD.1 hD.2.2.1).2 e.symm)
    exact Or.inl ⟨b, hb', c, hc', d, hd', hD⟩
  · rcases List.mem_cons.mp hd with rfl | hd'
    · have hb' : b ∈ F := (List.mem_cons.mp hb).resolve_left (fun e => hD.2.2.1.2 e)
      have hc' : c ∈ F := (List.mem_cons.mp hc).resolve_left (fun e => hD.2.2.2.1.2 e)
      exact Or.inr (Or.inl ⟨a, ha', b, hb', c, hc', hD⟩)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have hc' : c ∈ F := (List.mem_cons.mp hc).resolve_left (fun e => hD.2.2.2.2.1 (e ▸ le2_refl _))
        exact Or.inr (Or.inr ⟨a, ha', c, hc', d, hd', hD⟩)
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact Or.inr (Or.inr ⟨a, ha', b, hb', d, hd', isD2_swap_mid hD⟩)
        · exact False.elim (hfree ⟨a, ha', b, hb', c, hc', d, hd', hD⟩)

-- Symmetries: swap coordinates and reverse order
theorem swapPt_invol {t1 t2 : Nat} (p : Pt t1 t2) : swapPt (swapPt p) = p := rfl

theorem le2_swapPt_iff {t1 t2 : Nat} {p q : Pt t1 t2} :
    le2 (swapPt p) (swapPt q) ↔ le2 p q := by
  dsimp [le2, swapPt]; exact And.comm

theorem lt2_swapPt_iff {t1 t2 : Nat} {p q : Pt t1 t2} :
    lt2 (swapPt p) (swapPt q) ↔ lt2 p q := by
  constructor
  · intro ⟨hl, hn⟩
    exact ⟨le2_swapPt_iff.mp hl, fun e => hn (e ▸ rfl)⟩
  · intro ⟨hl, hn⟩
    exact ⟨le2_swapPt_iff.mpr hl, fun e => hn (by
      have := congrArg swapPt e; simpa [swapPt_invol] using this)⟩

theorem inc2_swapPt_iff {t1 t2 : Nat} {p q : Pt t1 t2} :
    inc2 (swapPt p) (swapPt q) ↔ inc2 p q := by
  dsimp [inc2]; simp only [le2_swapPt_iff]

theorem isD2_swapPt_iff {t1 t2 : Nat} {a b c d : Pt t1 t2} :
    isD2 (swapPt a) (swapPt b) (swapPt c) (swapPt d) ↔ isD2 a b c d := by
  dsimp [isD2]; simp only [lt2_swapPt_iff, inc2_swapPt_iff]

theorem hasD2_swap_iff {t1 t2 : Nat} {F : List (Pt t1 t2)} :
    hasD2 (F.map swapPt) ↔ hasD2 F := by
  constructor
  · intro ⟨a', ha', b', hb', c', hc', d', hd', hD⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
    exact ⟨a, ha, b, hb, c, hc, d, hd, isD2_swapPt_iff.mp hD⟩
  · intro ⟨a, ha, b, hb, c, hc, d, hd, hD⟩
    exact ⟨swapPt a, List.mem_map.mpr ⟨a, ha, rfl⟩,
           swapPt b, List.mem_map.mpr ⟨b, hb, rfl⟩,
           swapPt c, List.mem_map.mpr ⟨c, hc, rfl⟩,
           swapPt d, List.mem_map.mpr ⟨d, hd, rfl⟩,
           isD2_swapPt_iff.mpr hD⟩

theorem nodup_map_swapPt {t1 t2 : Nat} {F : List (Pt t1 t2)} (hnd : F.Nodup) :
    (F.map swapPt).Nodup := by
  induction F with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has⟩
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
    have : x = a := by have := congrArg swapPt heq; simpa [swapPt_invol] using this
    exact han (this ▸ hx)

theorem isGrid2D2Sat_swap {t1 t2 : Nat} {F : List (Pt t1 t2)}
    (hsat : isGrid2D2Sat F) : isGrid2D2Sat (F.map swapPt) := by
  refine ⟨nodup_map_swapPt hsat.1, fun h => hsat.2.1 (hasD2_swap_iff.mp h), fun z hz => ?_⟩
  have hzn : swapPt z ∉ F := fun hm => hz (List.mem_map.mpr ⟨swapPt z, hm, rfl⟩)
  have hadd := hsat.2.2 (swapPt z) hzn
  have hmap := hasD2_swap_iff.mpr hadd
  simpa [List.map_cons, swapPt_invol] using hmap

theorem revPt_invol {t1 t2 : Nat} (p : Pt t1 t2) : revPt (revPt p) = p := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp [revPt]
  · have := p.1.isLt; omega
  · have := p.2.isLt; omega

theorem le2_revPt_iff {t1 t2 : Nat} {p q : Pt t1 t2} :
    le2 (revPt p) (revPt q) ↔ le2 q p := by
  dsimp [le2, revPt]
  have h1 := p.1.isLt; have h2 := q.1.isLt
  have h3 := p.2.isLt; have h4 := q.2.isLt
  omega

theorem lt2_revPt_iff {t1 t2 : Nat} {p q : Pt t1 t2} :
    lt2 (revPt p) (revPt q) ↔ lt2 q p := by
  constructor
  · intro ⟨hl, hn⟩
    exact ⟨le2_revPt_iff.mp hl, fun e => hn (e ▸ rfl)⟩
  · intro ⟨hl, hn⟩
    exact ⟨le2_revPt_iff.mpr hl, fun e => hn (by
      have := congrArg revPt e; rw [revPt_invol, revPt_invol] at this; exact this.symm)⟩

theorem inc2_revPt_iff {t1 t2 : Nat} {p q : Pt t1 t2} :
    inc2 (revPt p) (revPt q) ↔ inc2 p q := by
  dsimp [inc2]; simp only [le2_revPt_iff]; exact And.comm

theorem isD2_revPt_iff {t1 t2 : Nat} {a b c d : Pt t1 t2} :
    isD2 (revPt d) (revPt b) (revPt c) (revPt a) ↔ isD2 a b c d := by
  dsimp [isD2]
  simp only [lt2_revPt_iff, inc2_revPt_iff]
  constructor
  · intro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h3, h4, h1, h2, h5⟩
  · intro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h3, h4, h1, h2, h5⟩

theorem hasD2_rev_iff {t1 t2 : Nat} {F : List (Pt t1 t2)} :
    hasD2 (F.map revPt) ↔ hasD2 F := by
  constructor
  · intro ⟨a', ha', b', hb', c', hc', d', hd', hD⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
    exact ⟨d, hd, b, hb, c, hc, a, ha, isD2_revPt_iff.mp hD⟩
  · intro ⟨a, ha, b, hb, c, hc, d, hd, hD⟩
    exact ⟨revPt d, List.mem_map.mpr ⟨d, hd, rfl⟩,
           revPt b, List.mem_map.mpr ⟨b, hb, rfl⟩,
           revPt c, List.mem_map.mpr ⟨c, hc, rfl⟩,
           revPt a, List.mem_map.mpr ⟨a, ha, rfl⟩,
           isD2_revPt_iff.mpr hD⟩

theorem nodup_map_revPt {t1 t2 : Nat} {F : List (Pt t1 t2)} (hnd : F.Nodup) :
    (F.map revPt).Nodup := by
  induction F with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has⟩
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
    have : x = a := by have := congrArg revPt heq; rw [revPt_invol, revPt_invol] at this; exact this
    exact han (this ▸ hx)

theorem isGrid2D2Sat_rev {t1 t2 : Nat} {F : List (Pt t1 t2)}
    (hsat : isGrid2D2Sat F) : isGrid2D2Sat (F.map revPt) := by
  refine ⟨nodup_map_revPt hsat.1, fun h => hsat.2.1 (hasD2_rev_iff.mp h), fun z hz => ?_⟩
  have hzn : revPt z ∉ F := fun hm =>
    hz (List.mem_map.mpr ⟨revPt z, hm, revPt_invol z⟩)
  have hadd := hsat.2.2 (revPt z) hzn
  have hmap := hasD2_rev_iff.mpr hadd
  simpa [List.map_cons, revPt_invol] using hmap

-- ============================================================================
-- Section 2: Upper Bound sat*([t1] x [t2], D_2) <= t1 + t2 - 1
-- ============================================================================

def canonChain2 (t1 t2 : Nat) (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) : List (Pt t1 t2) :=
  (List.finRange t1).map (fun x => (x, ⟨0, by omega⟩)) ++
  ((List.finRange t2).drop 1).map (fun y => (⟨t1 - 1, by omega⟩, y))

theorem canonChain2_length (t1 t2 : Nat) (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) :
    (canonChain2 t1 t2 h1 h2).length = t1 + t2 - 1 := by
  simp only [canonChain2, List.length_append, List.length_map, List.length_drop,
    List.length_finRange]
  omega

theorem mem_canonChain2_iff {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) (p : Pt t1 t2) :
    p ∈ canonChain2 t1 t2 h1 h2 ↔ p.2.val = 0 ∨ p.1.val = t1 - 1 := by
  simp only [canonChain2, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨x, _, rfl⟩ | ⟨y, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (hy | hx)
    · left
      exact ⟨p.1, List.mem_finRange p.1, Prod.ext rfl (Fin.ext hy.symm)⟩
    · by_cases hy0 : p.2.val = 0
      · left
        exact ⟨p.1, List.mem_finRange p.1, Prod.ext rfl (Fin.ext hy0.symm)⟩
      · right
        refine ⟨p.2, ?_, Prod.ext (Fin.ext hx.symm) rfl⟩
        have hlt : p.2.val < t2 := p.2.isLt
        have hdrop : (List.finRange t2).drop 1 = (List.finRange t2).drop 1 := rfl
        obtain ⟨k, hk⟩ : ∃ k : Nat, p.2.val = k + 1 := ⟨p.2.val - 1, by omega⟩
        have hklt : 1 + k < (List.finRange t2).length := by rw [List.length_finRange]; omega
        have heq : ((List.finRange t2).drop 1)[k]'(by rw [List.length_drop, List.length_finRange]; omega) = p.2 := by
          rw [List.getElem_drop, List.getElem_finRange]
          exact Fin.ext (by dsimp; omega)
        exact heq ▸ List.getElem_mem _

theorem canonChain2_nodup (t1 t2 : Nat) (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) :
    (canonChain2 t1 t2 h1 h2).Nodup := by
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · have haux : ∀ l : List (Fin t1), l.Nodup →
        (l.map (fun x => (x, (⟨0, by omega⟩ : Fin t2)))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hnd
        have ⟨han, has⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has⟩
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
        exact han ((Prod.mk.inj heq).1 ▸ hx)
    exact haux _ (List.nodup_finRange t1)
  · have hdrop_nd : ((List.finRange t2).drop 1).Nodup :=
      (List.nodup_finRange t2).sublist (List.drop_sublist 1 _)
    have haux : ∀ l : List (Fin t2), l.Nodup →
        (l.map (fun y => ((⟨t1 - 1, by omega⟩ : Fin t1), y))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hnd
        have ⟨han, has⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih has⟩
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
        exact han ((Prod.mk.inj heq).2 ▸ hy)
    exact haux _ hdrop_nd
  · intro a ha b hb heq
    subst heq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, heq2⟩ := List.mem_map.mp hb
    have hy0 : y.val = 0 := by
      have := congrArg (fun p : Pt t1 t2 => p.2.val) heq2
      simpa using this
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy
    rw [List.getElem_drop, List.getElem_finRange] at hget
    have : (1 + k) = y.val := congrArg Fin.val hget
    omega

theorem canonChain2_isGrid2D2Sat (t1 t2 : Nat) (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) :
    isGrid2D2Sat (canonChain2 t1 t2 h1 h2) := by
  refine ⟨canonChain2_nodup t1 t2 h1 h2, ?_, ?_⟩
  · rintro ⟨_, _, b, hb, c, hc, _, _, hD⟩
    have hbm := (mem_canonChain2_iff h1 h2 b).mp hb
    have hcm := (mem_canonChain2_iff h1 h2 c).mp hc
    rcases inc2_cases hD.2.2.2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases hbm with hby | hbx
      · omega
      · have := c.1.isLt; omega
    · rcases hcm with hcy | hcx
      · omega
      · have := b.1.isLt; omega
  · intro z hz
    have hnot : ¬ (z.2.val = 0 ∨ z.1.val = t1 - 1) := fun h =>
      hz ((mem_canonChain2_iff h1 h2 z).mpr h)
    have hzy : 0 < z.2.val := by omega
    have hzx : z.1.val < t1 - 1 := by have := z.1.isLt; omega
    let a : Pt t1 t2 := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let c : Pt t1 t2 := (⟨t1 - 1, by omega⟩, ⟨0, by omega⟩)
    let d : Pt t1 t2 := (⟨t1 - 1, by omega⟩, ⟨t2 - 1, by omega⟩)
    have haF : a ∈ canonChain2 t1 t2 h1 h2 := (mem_canonChain2_iff h1 h2 a).mpr (Or.inl rfl)
    have hcF : c ∈ canonChain2 t1 t2 h1 h2 := (mem_canonChain2_iff h1 h2 c).mpr (Or.inl rfl)
    have hdF : d ∈ canonChain2 t1 t2 h1 h2 := (mem_canonChain2_iff h1 h2 d).mpr (Or.inr rfl)
    refine ⟨a, List.mem_cons_of_mem z haF, z, List.mem_cons_self ..,
            c, List.mem_cons_of_mem z hcF, d, List.mem_cons_of_mem z hdF, ?_⟩
    refine ⟨lt2_of_le_of_lt2 (Nat.zero_le _) hzy,
            lt2_of_le_of_lt1 (by dsimp [a, c]; omega) (Nat.le_refl _),
            lt2_of_le_of_lt1 (by dsimp [d]; omega) (by have := z.2.isLt; dsimp [d]; omega),
            lt2_of_le_of_lt2 (Nat.le_refl _) (by have := z.2.isLt; dsimp [c, d]; omega),
            inc2_of_nw (by dsimp [c]; omega) (by dsimp [c]; omega)⟩

-- ============================================================================
-- Section 3: Full Coordinate Projection (every column & row is hit by F)
-- ============================================================================

theorem empty_col_has_free_pt {t1 t2 : Nat} (h2 : 1 ≤ t2) {F : List (Pt t1 t2)}
    (hfree : ¬ hasD2 F) (c : Fin t1) (hempty : ∀ r ∈ F, r.1 ≠ c) :
    ∃ y : Fin t2, ¬ hasD2 ((c, y) :: F) := by
  classical
  let FL := F.filter (fun r => decide (r.1.val < c.val))
  let FR := F.filter (fun r => decide (c.val < r.1.val))
  have hpart : ∀ r ∈ F, r ∈ FL ∨ r ∈ FR := fun r hr => by
    have hne : r.1.val ≠ c.val := fun e => hempty r hr (Fin.ext e)
    by_cases hlt : r.1.val < c.val
    · exact Or.inl (List.mem_filter.mpr ⟨hr, decide_eq_true hlt⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨hr, decide_eq_true (by omega)⟩)
  by_cases hFL : FL = []
  · by_cases hFR : FR = []
    · have hFnil : F = [] := by
        cases h : F with
        | nil => rfl
        | cons r rs =>
          rcases hpart r (by rw [h]; exact List.mem_cons_self ..) with hm | hm
          · rw [hFL] at hm; cases hm
          · rw [hFR] at hm; cases hm
      refine ⟨⟨0, by omega⟩, fun hadd => ?_⟩
      subst hFnil
      obtain ⟨a, ha, b, hb, _, _, _, _, hD⟩ := hadd
      have ha' := List.mem_singleton.mp ha
      have hb' := List.mem_singleton.mp hb
      exact hD.1.2 (ha'.trans hb'.symm)
    · -- FL = [], FR ≠ []: pick A in FR minimizing (A.1, A.2)!
      obtain ⟨A, hAFR, hAmin⟩ := exists_min_in_list (fun r : Pt t1 t2 => r.1.val * t2 + r.2.val) hFR
      have hA_gt : c.val < A.1.val := of_decide_eq_true (List.mem_filter.mp hAFR).2
      have hAF : A ∈ F := (List.mem_filter.mp hAFR).1
      refine ⟨A.2, fun hadd => ?_⟩
      rcases d2_of_add hfree hadd with ⟨b, hb, d2, hd2, e, he, hD⟩ | ⟨a, ha, _, _, _, _, hD⟩ | ⟨a, ha, _, _, _, _, hD⟩
      · have hA_le_r : ∀ r ∈ F, le2 (c, A.2) r → le2 A r := fun r hr hcr => by
          have hrFR : r ∈ FR := (hpart r hr).resolve_left (fun hm => by rw [hFL] at hm; cases hm)
          have hmin := hAmin r hrFR
          have hAx : A.1.val ≤ r.1.val := by
            have := A.2.isLt; have := r.2.isLt
            by_cases hlt : r.1.val < A.1.val
            · have : r.1.val * t2 + r.2.val < A.1.val * t2 + A.2.val := by
                have hmul : (r.1.val + 1) * t2 ≤ A.1.val * t2 := Nat.mul_le_mul_right t2 hlt
                rw [Nat.add_mul, Nat.one_mul] at hmul; omega
              omega
            · omega
          exact ⟨hAx, hcr.2⟩
        have hAb : lt2 A b := ⟨hA_le_r b hb hD.1.1, fun eq => by
          have : le2 b d2 := eq ▸ hA_le_r d2 hd2 hD.2.1.1
          exact hD.2.2.2.2.1 this⟩
        have hAd2 : lt2 A d2 := ⟨hA_le_r d2 hd2 hD.2.1.1, fun eq => by
          have : le2 d2 b := eq ▸ hA_le_r b hb hD.1.1
          exact hD.2.2.2.2.2 this⟩
        exact hfree ⟨A, hAF, b, hb, d2, hd2, e, he, hAb, hAd2, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2⟩
      · have haFR : a ∈ FR := (hpart a ha).resolve_left (fun hm => by rw [hFL] at hm; cases hm)
        have hgt := of_decide_eq_true (List.mem_filter.mp haFR).2
        have := (lt2_trans hD.1 hD.2.2.1).1.1; dsimp at this; omega
      · have haFR : a ∈ FR := (hpart a ha).resolve_left (fun hm => by rw [hFL] at hm; cases hm)
        have hgt := of_decide_eq_true (List.mem_filter.mp haFR).2
        have := hD.1.1.1; dsimp at this; omega
  · by_cases hFR : FR = []
    · -- FL ≠ [], FR = []: dual! Pick A in FL maximizing (A.1, A.2)!
      obtain ⟨A, hAFL, hAmax⟩ := exists_max_in_list (fun r : Pt t1 t2 => r.1.val * t2 + r.2.val) hFL
      have hAF : A ∈ F := (List.mem_filter.mp hAFL).1
      refine ⟨A.2, fun hadd => ?_⟩
      rcases d2_of_add hfree hadd with ⟨_, _, _, _, e, he, hD⟩ | ⟨a, ha, b, hb, d2, hd2, hD⟩ | ⟨_, _, _, _, e, he, hD⟩
      · have heFL : e ∈ FL := (hpart e he).resolve_right (fun hm => by rw [hFR] at hm; cases hm)
        have hlt := of_decide_eq_true (List.mem_filter.mp heFL).2
        have := (lt2_trans hD.1 hD.2.2.1).1.1; dsimp at this; omega
      · have hr_le_A : ∀ r ∈ F, le2 r (c, A.2) → le2 r A := fun r hr hrc => by
          have hrFL : r ∈ FL := (hpart r hr).resolve_right (fun hm => by rw [hFR] at hm; cases hm)
          have hmax := hAmax r hrFL
          have hrx : r.1.val ≤ A.1.val := by
            have := A.2.isLt; have := r.2.isLt
            by_cases hgt : A.1.val < r.1.val
            · have hmul : (A.1.val + 1) * t2 ≤ r.1.val * t2 := Nat.mul_le_mul_right t2 hgt
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega
            · omega
          exact ⟨hrx, hrc.2⟩
        have hbA : lt2 b A := ⟨hr_le_A b hb hD.2.2.1.1, fun eq => by
          have : le2 d2 b := eq ▸ hr_le_A d2 hd2 hD.2.2.2.1.1
          exact hD.2.2.2.2.2 this⟩
        have hd2A : lt2 d2 A := ⟨hr_le_A d2 hd2 hD.2.2.2.1.1, fun eq => by
          have : le2 b d2 := eq ▸ hr_le_A b hb hD.2.2.1.1
          exact hD.2.2.2.2.1 this⟩
        exact hfree ⟨a, ha, b, hb, d2, hd2, A, hAF, hD.1, hD.2.1, hbA, hd2A, hD.2.2.2.2⟩
      · have heFL : e ∈ FL := (hpart e he).resolve_right (fun hm => by rw [hFR] at hm; cases hm)
        have hlt := of_decide_eq_true (List.mem_filter.mp heFL).2
        have := hD.2.2.1.1.1; dsimp at this; omega
    · -- Both FL and FR are nonempty!
      let P := FL.filter (fun u => decide (∃ v ∈ FR, u.2.val ≤ v.2.val))
      by_cases hP : P = []
      · -- Every u in FL has u.2 > v.2 for all v in FR!
        obtain ⟨u, huFL, humin⟩ := exists_min_in_list (fun r : Pt t1 t2 => r.2.val) hFL
        obtain ⟨v, hvFR, hvmax⟩ := exists_max_in_list (fun r : Pt t1 t2 => r.2.val) hFR
        have hv_lt_u : v.2.val < u.2.val := by
          by_cases hle : u.2.val ≤ v.2.val
          · exfalso
            have hm : u ∈ P := List.mem_filter.mpr ⟨huFL, decide_eq_true ⟨v, hvFR, hle⟩⟩
            rw [hP] at hm; cases hm
          · omega
        refine ⟨u.2, fun hadd => ?_⟩
        rcases d2_of_add hfree hadd with ⟨b, hb, _, _, _, _, hD⟩ | ⟨_, _, b1, hb1, b2, hb2, hD⟩ | ⟨_, _, _, _, d, hd, hD⟩
        · have hbFR : b ∈ FR := (hpart b hb).resolve_left (fun hm => by
            have := of_decide_eq_true (List.mem_filter.mp hm).2
            have := hD.1.1.1; dsimp at this; omega)
          have := hvmax b hbFR; have := hD.1.1.2; dsimp at this; omega
        · have hb1FL : b1 ∈ FL := (hpart b1 hb1).resolve_right (fun hm => by
            have := of_decide_eq_true (List.mem_filter.mp hm).2
            have := hD.2.2.1.1.1; dsimp at this; omega)
          have hb2FL : b2 ∈ FL := (hpart b2 hb2).resolve_right (fun hm => by
            have := of_decide_eq_true (List.mem_filter.mp hm).2
            have := hD.2.2.2.1.1.1; dsimp at this; omega)
          have h1 := humin b1 hb1FL; have h2 := humin b2 hb2FL
          rcases inc2_cases hD.2.2.2.2 with ⟨_, hy⟩ | ⟨_, hy⟩
          · have := hD.2.2.1.1.2; dsimp at this; omega
          · have := hD.2.2.2.1.1.2; dsimp at this; omega
        · have hdFR : d ∈ FR := (hpart d hd).resolve_left (fun hm => by
            have := of_decide_eq_true (List.mem_filter.mp hm).2
            have := hD.2.2.1.1.1; dsimp at this; omega)
          have := hvmax d hdFR; have := hD.2.2.1.1.2; dsimp at this; omega
      · -- P is nonempty! Pick u in P maximizing (u.1, u.2)!
        obtain ⟨u, huP, humax⟩ := exists_max_in_list (fun r : Pt t1 t2 => r.1.val * t2 + r.2.val) hP
        have huFL : u ∈ FL := (List.mem_filter.mp huP).1
        have hu_lt_c : u.1.val < c.val := of_decide_eq_true (List.mem_filter.mp huFL).2
        have huF : u ∈ F := (List.mem_filter.mp huFL).1
        obtain ⟨v, hvFR, huv_y⟩ := of_decide_eq_true (List.mem_filter.mp huP).2
        have hv_gt_c : c.val < v.1.val := of_decide_eq_true (List.mem_filter.mp hvFR).2
        have hvF : v ∈ F := (List.mem_filter.mp hvFR).1
        have huZ : lt2 u (c, u.2) := lt2_of_le_of_lt1 hu_lt_c (Nat.le_refl _)
        have hZv : lt2 (c, u.2) v := lt2_of_le_of_lt1 hv_gt_c huv_y
        refine ⟨u.2, fun hadd => ?_⟩
        rcases d2_of_add hfree hadd with ⟨b, hb, d2, hd2, e, he, hD⟩ | ⟨a, ha, b, hb, d2, hd2, hD⟩ | ⟨a, ha, b, hb, d, hd, hD⟩
        · exact hfree ⟨u, huF, b, hb, d2, hd2, e, he, isD2_replace_bot huZ.1 hD⟩
        · exact hfree ⟨a, ha, b, hb, d2, hd2, v, hvF, isD2_replace_top hZv.1 hD⟩
        · have haFL : a ∈ FL := (hpart a ha).resolve_right (fun hm => by
            have := of_decide_eq_true (List.mem_filter.mp hm).2
            have := hD.1.1.1; dsimp at this; omega)
          have hdFR : d ∈ FR := (hpart d hd).resolve_left (fun hm => by
            have := of_decide_eq_true (List.mem_filter.mp hm).2
            have := hD.2.2.1.1.1; dsimp at this; omega)
          have hax_lt_c : a.1.val < c.val := of_decide_eq_true (List.mem_filter.mp haFL).2
          have hdx_gt_c : c.val < d.1.val := of_decide_eq_true (List.mem_filter.mp hdFR).2
          have hay_le : a.2.val ≤ u.2.val := hD.1.1.2
          have hdy_ge : u.2.val ≤ d.2.val := hD.2.2.1.1.2
          have hud : lt2 u d := lt2_of_le_of_lt1 (by omega) hdy_ge
          rcases inc2_cases hD.2.2.2.2 with ⟨hb_gt_c, hb_lt_u⟩ | ⟨hb_lt_c, hb_gt_u⟩
          · -- Case B: b SE of Z (b.1 > c, b.2 < u.2)
            by_cases hax_le : a.1.val ≤ u.1.val
            · have hau : lt2 a u := lt2_of_le_of_lt2 hax_le (Nat.lt_of_le_of_lt hD.2.1.1.2 hb_lt_u)
              have hbu : inc2 u b := inc2_of_nw (by dsimp at hb_gt_c; omega) hb_lt_u
              exact hfree ⟨a, ha, u, huF, b, hb, d, hd, hau, hD.2.1, hud, hD.2.2.2.1, hbu⟩
            · have ha_gt_u : u.1.val < a.1.val := by omega
              have hbFR : b ∈ FR := List.mem_filter.mpr ⟨hb, decide_eq_true hb_gt_c⟩
              have haP : a ∈ P := List.mem_filter.mpr ⟨haFL, decide_eq_true ⟨b, hbFR, hD.2.1.1.2⟩⟩
              have hle := humax a haP
              have hmul : (u.1.val + 1) * t2 ≤ a.1.val * t2 := Nat.mul_le_mul_right t2 ha_gt_u
              rw [Nat.add_mul, Nat.one_mul] at hmul
              have := u.2.isLt
              omega
          · -- Case A: b NW of Z (b.1 < c, b.2 > u.2)
            have hbFL : b ∈ FL := List.mem_filter.mpr ⟨hb, decide_eq_true hb_lt_c⟩
            have hbP : b ∈ P := List.mem_filter.mpr ⟨hbFL, decide_eq_true ⟨d, hdFR, hD.2.2.2.1.1.2⟩⟩
            have hle := humax b hbP
            have hbx_lt_u : b.1.val < u.1.val := by
              by_cases hge : u.1.val ≤ b.1.val
              · rcases Nat.lt_or_eq_of_le hge with hlt | heq
                · have hmul : (u.1.val + 1) * t2 ≤ b.1.val * t2 := Nat.mul_le_mul_right t2 hlt
                  rw [Nat.add_mul, Nat.one_mul] at hmul
                  have := u.2.isLt
                  omega
                · rw [heq] at hle
                  dsimp at hb_gt_u
                  omega
              · omega
            have hau : lt2 a u := lt2_of_le_of_lt1 (Nat.lt_of_le_of_lt hD.2.1.1.1 hbx_lt_u) hay_le
            have hub : inc2 u b := inc2_of_se hbx_lt_u hb_gt_u
            exact hfree ⟨a, ha, u, huF, b, hb, d, hd, hau, hD.2.1, hud, hD.2.2.2.1, hub⟩

theorem grid2_hit_every_col {t1 t2 : Nat} (h2 : 1 ≤ t2) {F : List (Pt t1 t2)}
    (hsat : isGrid2D2Sat F) (c : Fin t1) : ∃ r ∈ F, r.1 = c := by
  classical
  by_cases hex : ∃ r ∈ F, r.1 = c
  · exact hex
  · exfalso
    have hempty : ∀ r ∈ F, r.1 ≠ c := fun r hr he => hex ⟨r, hr, he⟩
    obtain ⟨y, hy⟩ := empty_col_has_free_pt h2 hsat.2.1 c hempty
    exact hy (hsat.2.2 (c, y) (fun hm => hempty (c, y) hm rfl))

theorem grid2_hit_every_row {t1 t2 : Nat} (h1 : 1 ≤ t1) {F : List (Pt t1 t2)}
    (hsat : isGrid2D2Sat F) (c : Fin t2) : ∃ r ∈ F, r.2 = c := by
  obtain ⟨r', hr', he⟩ := grid2_hit_every_col h1 (isGrid2D2Sat_swap hsat) c
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  exact ⟨r, hr, he⟩

-- ============================================================================
-- Section 4: Bipartite Connectivity of D_2-saturated Families in [t1] x [t2]
-- ============================================================================

def isCrossCover {t1 t2 : Nat} (F : List (Pt t1 t2)) (col : Pt t1 t2 → Bool)
    (p q : Pt t1 t2) : Prop :=
  p ∈ F ∧ q ∈ F ∧ col p ≠ col q ∧ lt2 p q ∧
  ∀ r ∈ F, ¬ (lt2 p r ∧ lt2 r q)

theorem exists_covering_cross {t1 t2 : Nat} {F : List (Pt t1 t2)}
    {col : Pt t1 t2 → Bool} :
    ∀ (gap : Nat) {u v : Pt t1 t2},
      u ∈ F → v ∈ F → col u ≠ col v → lt2 u v →
      (v.1.val - u.1.val) + (v.2.val - u.2.val) ≤ gap →
      ∃ p q : Pt t1 t2, isCrossCover F col p q ∧ le2 u p ∧ le2 q v
  | 0, u, v, _, _, _, huv, hgap => by
    have hx := huv.1.1; have hy := huv.1.2
    exact False.elim (huv.2 (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  | gap + 1, u, v, huF, hvF, hcol, huv, hgap => by
    classical
    by_cases hcov : ∀ r ∈ F, ¬ (lt2 u r ∧ lt2 r v)
    · exact ⟨u, v, ⟨huF, hvF, hcol, huv, hcov⟩, le2_refl u, le2_refl v⟩
    · have hex : ∃ r ∈ F, lt2 u r ∧ lt2 r v := by
        apply Classical.byContradiction
        intro hne
        exact hcov (fun r hr h => hne ⟨r, hr, h⟩)
      obtain ⟨r, hrF, hur, hrv⟩ := hex
      have hpos1 : 1 ≤ (r.1.val - u.1.val) + (r.2.val - u.2.val) := by
        have hx := hur.1.1; have hy := hur.1.2
        by_cases e1 : u.1.val = r.1.val
        · have e2 : u.2.val ≠ r.2.val := fun eq => hur.2 (Prod.ext (Fin.ext e1) (Fin.ext eq))
          omega
        · omega
      have hpos2 : 1 ≤ (v.1.val - r.1.val) + (v.2.val - r.2.val) := by
        have hx := hrv.1.1; have hy := hrv.1.2
        by_cases e1 : r.1.val = v.1.val
        · have e2 : r.2.val ≠ v.2.val := fun eq => hrv.2 (Prod.ext (Fin.ext e1) (Fin.ext eq))
          omega
        · omega
      have hsum : ((r.1.val - u.1.val) + (r.2.val - u.2.val)) +
                  ((v.1.val - r.1.val) + (v.2.val - r.2.val)) =
                  (v.1.val - u.1.val) + (v.2.val - u.2.val) := by
        have := hur.1.1; have := hur.1.2; have := hrv.1.1; have := hrv.1.2; omega
      by_cases hcr : col r = col u
      · obtain ⟨p, q, hcc, hrp, hqv⟩ :=
          exists_covering_cross gap hrF hvF (fun e => hcol (hcr.symm.trans e)) hrv (by omega)
        exact ⟨p, q, hcc, le2_trans hur.1 hrp, hqv⟩
      · obtain ⟨p, q, hcc, hup, hqr⟩ :=
          exists_covering_cross gap huF hrF (fun e => hcr e.symm) hur (by omega)
        exact ⟨p, q, hcc, hup, le2_trans hqr hrv.1⟩

theorem grid2_free_mixed_of_comp {t1 t2 : Nat} {F : List (Pt t1 t2)}
    (hfree : ¬ hasD2 F)
    (p1 : Fin t1 → Bool) (p2 : Fin t2 → Bool)
    (hmono : ∀ r ∈ F, p1 r.1 = p2 r.2)
    {u0 v0 : Pt t1 t2} (hu0 : u0 ∈ F) (hv0 : v0 ∈ F)
    (hcol0 : p1 u0.1 ≠ p1 v0.1) (huv0 : lt2 u0 v0) :
    ∃ z : Pt t1 t2, p1 z.1 ≠ p2 z.2 ∧ ¬ hasD2 (z :: F) := by
  classical
  let col : Pt t1 t2 → Bool := fun r => p1 r.1
  have hcol_ne_xy : ∀ r ∈ F, ∀ s ∈ F, col r ≠ col s → r.1.val ≠ s.1.val ∧ r.2.val ≠ s.2.val := by
    intro r hr s hs hne
    refine ⟨fun e => hne (by dsimp [col]; rw [Fin.ext e]), fun e => hne ?_⟩
    dsimp [col]
    rw [hmono r hr, hmono s hs, Fin.ext e]
  have hcol_eq_cases : ∀ a b c : Bool, a ≠ b → c = a ∨ c = b := by
    intro a b c hab; cases a <;> cases b <;> cases c <;> simp_all
  -- Collect all covering cross-pairs (p, q) in F x F
  let pairs := F.flatMap (fun p => F.map (fun q => (p, q)))
  let C := pairs.filter (fun pq => decide (isCrossCover F col pq.1 pq.2))
  have mem_C_iff : ∀ pq : Pt t1 t2 × Pt t1 t2, pq ∈ C ↔ isCrossCover F col pq.1 pq.2 := by
    intro pq
    constructor
    · intro hm
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    · intro hcc
      refine List.mem_filter.mpr ⟨?_, decide_eq_true hcc⟩
      exact List.mem_flatMap.mpr ⟨pq.1, hcc.1, List.mem_map.mpr ⟨pq.2, hcc.2.1, rfl⟩⟩
  obtain ⟨p0, q0, hcc0, _, _⟩ :=
    exists_covering_cross (col := col) ((v0.1.val - u0.1.val) + (v0.2.val - u0.2.val))
      hu0 hv0 hcol0 huv0 (Nat.le_refl _)
  have hC_ne : C ≠ [] := fun he => by
    have hm : (p0, q0) ∈ C := (mem_C_iff (p0, q0)).mpr hcc0
    rw [he] at hm; cases hm
  -- Pick (p, q) in C maximizing p.2, then minimizing q.1
  let score : Pt t1 t2 × Pt t1 t2 → Nat := fun pq => (t2 - 1 - pq.1.2.val) * t1 + pq.2.1.val
  obtain ⟨⟨p, q⟩, hpqC, hmin⟩ := exists_min_in_list score hC_ne
  have hcc : isCrossCover F col p q := (mem_C_iff (p, q)).mp hpqC
  have ⟨hpF, hqF, hcol_pq, hpq_lt, hpq_cov⟩ := hcc
  have ⟨hpx_ne, hpy_ne⟩ := hcol_ne_xy p hpF q hqF hcol_pq
  have hpx_lt : p.1.val < q.1.val := by have := hpq_lt.1.1; omega
  have hpy_lt : p.2.val < q.2.val := by have := hpq_lt.1.2; omega
  have hpy_max : ∀ p' q' : Pt t1 t2, isCrossCover F col p' q' → p'.2.val ≤ p.2.val := by
    intro p' q' hcc'
    have hle := hmin (p', q') ((mem_C_iff (p', q')).mpr hcc')
    have h1 := p.2.isLt; have h2 := p'.2.isLt
    have h3 := q.1.isLt; have h4 := q'.1.isLt
    dsimp [score] at hle
    by_cases hgt : p.2.val < p'.2.val
    · have hsub : t2 - 1 - p'.2.val < t2 - 1 - p.2.val := by omega
      have hmul : (t2 - 1 - p'.2.val + 1) * t1 ≤ (t2 - 1 - p.2.val) * t1 :=
        Nat.mul_le_mul_right t1 hsub
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · omega
  have hqx_min : ∀ p' q' : Pt t1 t2, isCrossCover F col p' q' → p'.2.val = p.2.val →
      q.1.val ≤ q'.1.val := by
    intro p' q' hcc' heq
    have hle := hmin (p', q') ((mem_C_iff (p', q')).mpr hcc')
    dsimp [score] at hle
    rw [heq] at hle
    omega
  -- Candidate mixed point Z = (p.1, q.2)
  let Z : Pt t1 t2 := (p.1, q.2)
  have hZ_mix : p1 Z.1 ≠ p2 Z.2 := by
    dsimp [Z]
    rw [← hmono q hqF]
    exact hcol_pq
  have hpZ : lt2 p Z := lt2_of_le_of_lt2 (Nat.le_refl _) hpy_lt
  have hZq : lt2 Z q := lt2_of_le_of_lt1 hpx_lt (Nat.le_refl _)
  refine ⟨Z, hZ_mix, fun hadd => ?_⟩
  rcases d2_of_add hfree hadd with ⟨b, hb, c, hc, d, hd, hD⟩ | ⟨a, ha, b, hb, c, hc, hD⟩ | ⟨a, ha, b, hb, d, hd, hD⟩
  · exact hfree ⟨p, hpF, b, hb, c, hc, d, hd, isD2_replace_bot hpZ.1 hD⟩
  · exact hfree ⟨a, ha, b, hb, c, hc, q, hqF, isD2_replace_top hZq.1 hD⟩
  · have hax_le : a.1.val ≤ p.1.val := hD.1.1.1
    have hay_le : a.2.val ≤ q.2.val := hD.1.1.2
    have hdx_ge : p.1.val ≤ d.1.val := hD.2.2.1.1.1
    have hdy_ge : q.2.val ≤ d.2.val := hD.2.2.1.1.2
    rcases inc2_cases hD.2.2.2.2 with ⟨hb_gt_px, hb_lt_qy⟩ | ⟨hb_lt_px, hb_gt_qy⟩
    · -- Case B: b SE of Z (b.1 > p.1, b.2 < q.2)
      dsimp [Z] at hb_gt_px hb_lt_qy
      by_cases hby_lt : b.2.val < p.2.val
      · have hap : lt2 a p := lt2_of_le_of_lt2 hax_le (Nat.lt_of_le_of_lt hD.2.1.1.2 hby_lt)
        have hpd : lt2 p d := lt2_of_le_of_lt2 hdx_ge (Nat.lt_of_lt_of_le hpy_lt hdy_ge)
        have hpb : inc2 p b := inc2_of_nw hb_gt_px hby_lt
        exact hfree ⟨a, ha, p, hpF, b, hb, d, hd, hap, hD.2.1, hpd, hD.2.2.2.1, hpb⟩
      · have hpb : lt2 p b := lt2_of_le_of_lt1 hb_gt_px (by omega)
        have hbx_ge : q.1.val ≤ b.1.val := by
          by_cases hlt : b.1.val < q.1.val
          · exfalso; exact hpq_cov b hb ⟨hpb, lt2_of_le_of_lt1 hlt (Nat.le_of_lt hb_lt_qy)⟩
          · omega
        have hbx_gt : q.1.val < b.1.val := by
          by_cases heq : b.1.val = q.1.val
          · exfalso; exact hpq_cov b hb ⟨hpb, lt2_of_le_of_lt2 (Nat.le_of_eq heq) hb_lt_qy⟩
          · omega
        have haq : lt2 a q := lt2_of_le_of_lt1 (Nat.lt_of_le_of_lt hax_le hpx_lt) hay_le
        have hqd : lt2 q d := lt2_of_le_of_lt1 (Nat.lt_of_lt_of_le hbx_gt hD.2.2.2.1.1.1) hdy_ge
        have hqb : inc2 q b := inc2_of_nw hbx_gt hb_lt_qy
        exact hfree ⟨a, ha, q, hqF, b, hb, d, hd, haq, hD.2.1, hqd, hD.2.2.2.1, hqb⟩
    · -- Case A: b NW of Z (b.1 < p.1, b.2 > q.2)
      dsimp [Z] at hb_lt_px hb_gt_qy
      by_cases hay_p : a.2.val ≤ p.2.val
      · have hap : lt2 a p := lt2_of_le_of_lt1 (Nat.lt_of_le_of_lt hD.2.1.1.1 hb_lt_px) hay_p
        have hpd : lt2 p d := lt2_of_le_of_lt2 hdx_ge (Nat.lt_of_lt_of_le hpy_lt (Nat.le_trans (Nat.le_of_lt hb_gt_qy) hD.2.2.2.1.1.2))
        have hpb : inc2 p b := inc2_of_se hb_lt_px (Nat.lt_trans hpy_lt hb_gt_qy)
        exact hfree ⟨a, ha, p, hpF, b, hb, d, hd, hap, hD.2.1, hpd, hD.2.2.2.1, hpb⟩
      · have hay_gt : p.2.val < a.2.val := by omega
        by_cases hdx_q : q.1.val ≤ d.1.val
        · have haq : lt2 a q := lt2_of_le_of_lt1 (Nat.lt_of_le_of_lt hax_le hpx_lt) hay_le
          have hqd : lt2 q d := lt2_of_le_of_lt2 hdx_q (Nat.lt_of_lt_of_le hb_gt_qy hD.2.2.2.1.1.2)
          have hqb : inc2 q b := inc2_of_se (Nat.lt_trans hb_lt_px hpx_lt) hb_gt_qy
          exact hfree ⟨a, ha, q, hqF, b, hb, d, hd, haq, hD.2.1, hqd, hD.2.2.2.1, hqb⟩
        · have hdx_lt : d.1.val < q.1.val := by omega
          -- Remaining: a.1 <= b.1 < p.1 <= d.1 < q.1 and p.2 < a.2 <= q.2 < b.2 <= d.2
          rcases hcol_eq_cases (col p) (col q) (col a) hcol_pq with hca | hca
          · have haq : lt2 a q := lt2_of_le_of_lt1 (Nat.lt_of_le_of_lt hax_le hpx_lt) hay_le
            obtain ⟨p', q', hcc', hap', _⟩ :=
              exists_covering_cross ((q.1.val - a.1.val) + (q.2.val - a.2.val))
                ha hqF (hca.symm ▸ hcol_pq) haq (Nat.le_refl _)
            have := hpy_max p' q' hcc'
            have := hap'.2
            omega
          · rcases hcol_eq_cases (col p) (col q) (col b) hcol_pq with hcb | hcb
            · have hne_ab : col a ≠ col b := by rw [hca, hcb]; exact hcol_pq.symm
              obtain ⟨p', q', hcc', hap', _⟩ :=
                exists_covering_cross ((b.1.val - a.1.val) + (b.2.val - a.2.val))
                  ha hb hne_ab hD.2.1 (Nat.le_refl _)
              have := hpy_max p' q' hcc'
              have := hap'.2
              omega
            · rcases hcol_eq_cases (col p) (col q) (col d) hcol_pq with hcd | hcd
              · have hne_bd : col b ≠ col d := by rw [hcb, hcd]; exact hcol_pq.symm
                obtain ⟨p', q', hcc', hbp', _⟩ :=
                  exists_covering_cross ((d.1.val - b.1.val) + (d.2.val - b.2.val))
                    hb hd hne_bd hD.2.2.2.1 (Nat.le_refl _)
                have := hpy_max p' q' hcc'
                have := hbp'.2
                omega
              · have hpd : lt2 p d :=
                  lt2_of_le_of_lt2 hdx_ge (Nat.lt_trans hpy_lt (Nat.lt_of_lt_of_le hb_gt_qy hD.2.2.2.1.1.2))
                have hne_pd : col p ≠ col d := hcd.symm ▸ hcol_pq
                obtain ⟨p', q', hcc', hpp', hq'd⟩ :=
                  exists_covering_cross ((d.1.val - p.1.val) + (d.2.val - p.2.val))
                    hpF hd hne_pd hpd (Nat.le_refl _)
                have hle_py := hpy_max p' q' hcc'
                have hge_py := hpp'.2
                have heq_py : p'.2.val = p.2.val := by omega
                have hqx_le := hqx_min p' q' hcc' heq_py
                have hq'x_lt : q'.1.val < q.1.val := Nat.lt_of_le_of_lt hq'd.1 hdx_lt
                omega

theorem grid2_free_mixed_of_all_inc {t1 t2 : Nat} {F : List (Pt t1 t2)}
    (hfree : ¬ hasD2 F)
    (p1 : Fin t1 → Bool) (p2 : Fin t2 → Bool)
    (hmono : ∀ r ∈ F, p1 r.1 = p2 r.2)
    (hall_inc : ∀ u ∈ F, ∀ v ∈ F, p1 u.1 ≠ p1 v.1 → inc2 u v)
    {u0 v0 : Pt t1 t2} (hu0 : u0 ∈ F) (hv0 : v0 ∈ F) (hcol0 : p1 u0.1 ≠ p1 v0.1) :
    ∃ z : Pt t1 t2, p1 z.1 ≠ p2 z.2 ∧ ¬ hasD2 (z :: F) := by
  classical
  let col : Pt t1 t2 → Bool := fun r => p1 r.1
  have hcol_ne_xy : ∀ r ∈ F, ∀ s ∈ F, col r ≠ col s → r.1.val ≠ s.1.val ∧ r.2.val ≠ s.2.val := by
    intro r hr s hs hne
    refine ⟨fun e => hne (by dsimp [col]; rw [Fin.ext e]), fun e => hne ?_⟩
    dsimp [col]
    rw [hmono r hr, hmono s hs, Fin.ext e]
  have hcol_eq_cases : ∀ a b c : Bool, a ≠ b → c = a ∨ c = b := by
    intro a b c hab; cases a <;> cases b <;> cases c <;> simp_all
  let pairs := F.flatMap (fun u => F.map (fun v => (u, v)))
  let isNW : Pt t1 t2 × Pt t1 t2 → Prop := fun uv =>
    uv.1 ∈ F ∧ uv.2 ∈ F ∧ col uv.1 ≠ col uv.2 ∧ uv.1.1.val < uv.2.1.val ∧ uv.2.2.val < uv.1.2.val
  let NW := pairs.filter (fun uv => decide (isNW uv))
  have mem_NW_iff : ∀ uv : Pt t1 t2 × Pt t1 t2, uv ∈ NW ↔ isNW uv := by
    intro uv
    constructor
    · intro hm; exact of_decide_eq_true (List.mem_filter.mp hm).2
    · intro h
      refine List.mem_filter.mpr ⟨?_, decide_eq_true h⟩
      exact List.mem_flatMap.mpr ⟨uv.1, h.1, List.mem_map.mpr ⟨uv.2, h.2.1, rfl⟩⟩
  have hNW_ne : NW ≠ [] := by
    rcases inc2_cases (hall_inc u0 hu0 v0 hv0 hcol0) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · intro he
      have hm : (u0, v0) ∈ NW := (mem_NW_iff (u0, v0)).mpr ⟨hu0, hv0, hcol0, hx, hy⟩
      rw [he] at hm; cases hm
    · intro he
      have hm : (v0, u0) ∈ NW := (mem_NW_iff (v0, u0)).mpr ⟨hv0, hu0, hcol0.symm, hx, hy⟩
      rw [he] at hm; cases hm
  -- Pick (u, v) in NW minimizing v.1 + u.2
  let score : Pt t1 t2 × Pt t1 t2 → Nat := fun uv => uv.2.1.val + uv.1.2.val
  obtain ⟨⟨u, v⟩, huvNW, hmin⟩ := exists_min_in_list score hNW_ne
  have ⟨huF, hvF, hcol_uv, hux_lt_vx, hvy_lt_uy⟩ := (mem_NW_iff (u, v)).mp huvNW
  -- Candidate mixed point Z = (v.1, u.2)
  let Z : Pt t1 t2 := (v.1, u.2)
  have hZ_mix : p1 Z.1 ≠ p2 Z.2 := by
    dsimp [Z]
    rw [← hmono u huF]
    exact hcol_uv.symm
  have huZ : lt2 u Z := lt2_of_le_of_lt1 hux_lt_vx (Nat.le_refl _)
  have hvZ : lt2 v Z := lt2_of_le_of_lt2 (Nat.le_refl _) hvy_lt_uy
  refine ⟨Z, hZ_mix, fun hadd => ?_⟩
  rcases d2_of_add hfree hadd with ⟨b, hb, c, hc, d, hd, hD⟩ | ⟨a, ha, b1, hb1, b2, hb2, hD⟩ | ⟨_, _, _, _, d, hd, hD⟩
  · exact hfree ⟨u, huF, b, hb, c, hc, d, hd, isD2_replace_bot huZ.1 hD⟩
  · -- Z is top d: a < b1, b2 < Z, b1 || b2
    have hca1 : col a = col b1 := by
      apply Classical.byContradiction; intro hne
      exact (hall_inc a ha b1 hb1 hne).1 hD.1.1
    have hca2 : col a = col b2 := by
      apply Classical.byContradiction; intro hne
      exact (hall_inc a ha b2 hb2 hne).1 hD.2.1.1
    have hcb12 : col b1 = col b2 := hca1.symm.trans hca2
    -- WLOG b1 is NW of b2 (b1.1 < b2.1 and b2.2 < b1.2)
    have hordered : ∃ p q : Pt t1 t2, p ∈ F ∧ q ∈ F ∧ col p = col q ∧
        p.1.val < q.1.val ∧ q.2.val < p.2.val ∧
        le2 p Z ∧ le2 q Z := by
      rcases inc2_cases hD.2.2.2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨b1, b2, hb1, hb2, hcb12, hx, hy, hD.2.2.1.1, hD.2.2.2.1.1⟩
      · exact ⟨b2, b1, hb2, hb1, hcb12.symm, hx, hy, hD.2.2.2.1.1, hD.2.2.1.1⟩
    obtain ⟨p, q, hpF, hqF, hpq_col, hp_lt_qx, hq_lt_py, hpZ, hqZ⟩ := hordered
    rcases hcol_eq_cases (col u) (col v) (col p) hcol_uv with hcp | hcp
    · -- col p = col q = col u: (q, v) beats (u, v)!
      have hcq : col q = col u := hpq_col.symm.trans hcp
      have hq_ne_v : col q ≠ col v := hcq.symm ▸ hcol_uv
      have ⟨hqx_ne, _⟩ := hcol_ne_xy q hqF v hvF hq_ne_v
      have hqx_lt_vx : q.1.val < v.1.val := by have := hqZ.1; dsimp [Z] at this; omega
      have hvy_lt_qy : v.2.val < q.2.val := by
        apply Classical.byContradiction; intro hle
        exact (hall_inc q hqF v hvF hq_ne_v).1 ⟨Nat.le_of_lt hqx_lt_vx, by omega⟩
      have hqy_lt_uy : q.2.val < u.2.val := Nat.lt_of_lt_of_le hq_lt_py hpZ.2
      have hle := hmin (q, v) ((mem_NW_iff (q, v)).mpr ⟨hqF, hvF, hq_ne_v, hqx_lt_vx, hvy_lt_qy⟩)
      dsimp [score] at hle
      omega
    · -- col p = col q = col v: (u, p) beats (u, v)!
      have hup_ne : col u ≠ col p := hcp.symm ▸ hcol_uv
      have ⟨_, hpy_ne⟩ := hcol_ne_xy u huF p hpF hup_ne
      have hpy_lt_uy : p.2.val < u.2.val := by have := hpZ.2; dsimp [Z] at this; omega
      have hux_lt_px : u.1.val < p.1.val := by
        apply Classical.byContradiction; intro hle
        exact (hall_inc p hpF u huF hup_ne.symm).1 ⟨by omega, Nat.le_of_lt hpy_lt_uy⟩
      have hpx_lt_vx : p.1.val < v.1.val := Nat.lt_of_lt_of_le hp_lt_qx hqZ.1
      have hle := hmin (u, p) ((mem_NW_iff (u, p)).mpr ⟨huF, hpF, hup_ne, hux_lt_px, hpy_lt_uy⟩)
      dsimp [score] at hle
      omega
  · -- Z is middle: u < Z < d and v < Z < d, impossible since col u ≠ col v!
    have hud : le2 u d := le2_trans huZ.1 hD.2.2.1.1
    have hvd : le2 v d := le2_trans hvZ.1 hD.2.2.1.1
    by_cases hdu : col d = col u
    · exact (hall_inc v hvF d hd (fun e => hcol_uv (hdu.symm.trans e.symm))).1 hvd
    · exact (hall_inc u huF d hd (fun e => hdu e.symm)).1 hud

theorem grid2_bipartite_connected {t1 t2 : Nat} (h2 : 1 ≤ t2)
    {F : List (Pt t1 t2)} (hsat : isGrid2D2Sat F)
    (p1 : Fin t1 → Bool) (p2 : Fin t2 → Bool)
    (h1T : ∃ x : Fin t1, p1 x = true) (h1F : ∃ x : Fin t1, p1 x = false) :
    ∃ r ∈ F, p1 r.1 ≠ p2 r.2 := by
  classical
  by_cases hex : ∃ r ∈ F, p1 r.1 ≠ p2 r.2
  · exact hex
  · exfalso
    have hmono : ∀ r ∈ F, p1 r.1 = p2 r.2 := fun r hr =>
      Classical.byContradiction (fun hne => hex ⟨r, hr, hne⟩)
    obtain ⟨xT, hxT⟩ := h1T
    obtain ⟨xF, hxF⟩ := h1F
    obtain ⟨u0, hu0, hu0x⟩ := grid2_hit_every_col h2 hsat xT
    obtain ⟨v0, hv0, hv0x⟩ := grid2_hit_every_col h2 hsat xF
    have hcol0 : p1 u0.1 ≠ p1 v0.1 := by rw [hu0x, hv0x, hxT, hxF]; decide
    by_cases hcomp : ∃ u ∈ F, ∃ v ∈ F, p1 u.1 ≠ p1 v.1 ∧ lt2 u v
    · obtain ⟨u, hu, v, hv, hcol, hlt⟩ := hcomp
      obtain ⟨z, hzm, hfreez⟩ := grid2_free_mixed_of_comp hsat.2.1 p1 p2 hmono hu hv hcol hlt
      exact hfreez (hsat.2.2 z (fun hm => hzm (hmono z hm)))
    · have hall_inc : ∀ u ∈ F, ∀ v ∈ F, p1 u.1 ≠ p1 v.1 → inc2 u v := by
        intro u hu v hv hne
        refine ⟨fun hle => ?_, fun hle => ?_⟩
        · have hne_uv : u ≠ v := fun e => hne (e ▸ rfl)
          exact hcomp ⟨u, hu, v, hv, hne, hle, hne_uv⟩
        · have hne_vu : v ≠ u := fun e => hne (e ▸ rfl)
          exact hcomp ⟨v, hv, u, hu, hne.symm, hle, hne_vu⟩
      obtain ⟨z, hzm, hfreez⟩ := grid2_free_mixed_of_all_inc hsat.2.1 p1 p2 hmono hall_inc hu0 hv0 hcol0
      exact hfreez (hsat.2.2 z (fun hm => hzm (hmono z hm)))

-- ============================================================================
-- Section 5: Elementary Connected Bipartite Graph Edge Bound
-- ============================================================================

theorem grow_spanning_edges {t1 t2 : Nat} {F : List (Pt t1 t2)}
    (hcross : ∀ (p1 : Fin t1 → Bool) (p2 : Fin t2 → Bool),
      ((∃ x : Fin t1, p1 x = true) ∨ (∃ y : Fin t2, p2 y = true)) →
      ((∃ x : Fin t1, p1 x = false) ∨ (∃ y : Fin t2, p2 y = false)) →
      ∃ r ∈ F, p1 r.1 ≠ p2 r.2) :
    ∀ (rem : Nat) (S1 : List (Fin t1)) (S2 : List (Fin t2)) (used : List (Pt t1 t2)),
      S1.Nodup → S2.Nodup → used.Nodup →
      (S1 ≠ [] ∨ S2 ≠ []) →
      (∀ r ∈ used, r ∈ F ∧ r.1 ∈ S1 ∧ r.2 ∈ S2) →
      used.length + 1 = S1.length + S2.length →
      (t1 + t2) - (S1.length + S2.length) ≤ rem →
      t1 + t2 - 1 ≤ F.length
  | 0, S1, S2, used, _, _, hused_nd, _, hused_sub, hcard, hrem => by
    have hle := length_le_of_subset_nodup hused_nd (fun r hr => (hused_sub r hr).1)
    omega
  | rem + 1, S1, S2, used, hS1_nd, hS2_nd, hused_nd, hne, hused_sub, hcard, hrem => by
    classical
    by_cases hfull : t1 + t2 ≤ S1.length + S2.length
    · have hle := length_le_of_subset_nodup hused_nd (fun r hr => (hused_sub r hr).1)
      omega
    · have hlt : S1.length + S2.length < t1 + t2 := by omega
      let p1 : Fin t1 → Bool := fun x => decide (x ∈ S1)
      let p2 : Fin t2 → Bool := fun y => decide (y ∈ S2)
      have hhasT : (∃ x : Fin t1, p1 x = true) ∨ (∃ y : Fin t2, p2 y = true) := by
        rcases hne with h1ne | h2ne
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S1 h1ne
          exact Or.inl ⟨x, decide_eq_true hx⟩
        · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil S2 h2ne
          exact Or.inr ⟨y, decide_eq_true hy⟩
      have hhasF : (∃ x : Fin t1, p1 x = false) ∨ (∃ y : Fin t2, p2 y = false) := by
        by_cases h1f : S1.length < t1
        · left
          by_cases hex : ∃ x : Fin t1, x ∉ S1
          · obtain ⟨x, hx⟩ := hex; exact ⟨x, decide_eq_false hx⟩
          · exfalso
            have hle := length_le_of_subset_nodup (List.nodup_finRange t1) (l2 := S1)
              (fun x _ => Classical.byContradiction (fun hn => hex ⟨x, hn⟩))
            rw [List.length_finRange] at hle; omega
        · right
          by_cases hex : ∃ y : Fin t2, y ∉ S2
          · obtain ⟨y, hy⟩ := hex; exact ⟨y, decide_eq_false hy⟩
          · exfalso
            have hle := length_le_of_subset_nodup (List.nodup_finRange t2) (l2 := S2)
              (fun y _ => Classical.byContradiction (fun hn => hex ⟨y, hn⟩))
            rw [List.length_finRange] at hle; omega
      obtain ⟨r, hrF, hdiff⟩ := hcross p1 p2 hhasT hhasF
      have hr_not_used : r ∉ used := fun hm => by
        have ⟨_, h1m, h2m⟩ := hused_sub r hm
        exact hdiff (by dsimp [p1, p2]; rw [decide_eq_true h1m, decide_eq_true h2m])
      by_cases hr1 : r.1 ∈ S1
      · have hr2 : r.2 ∉ S2 := fun hm =>
          hdiff (by dsimp [p1, p2]; rw [decide_eq_true hr1, decide_eq_true hm])
        exact grow_spanning_edges hcross rem S1 (r.2 :: S2) (r :: used)
          hS1_nd (List.nodup_cons.mpr ⟨hr2, hS2_nd⟩) (List.nodup_cons.mpr ⟨hr_not_used, hused_nd⟩)
          (Or.inr (by simp))
          (fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hrF, hr1, List.mem_cons_self ..⟩
            · have ⟨a, b, c⟩ := hused_sub e he'
              exact ⟨a, b, List.mem_cons_of_mem _ c⟩)
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)
      · have hr2 : r.2 ∈ S2 := by
          apply Classical.byContradiction; intro hn
          exact hdiff (by dsimp [p1, p2]; rw [decide_eq_false hr1, decide_eq_false hn])
        exact grow_spanning_edges hcross rem (r.1 :: S1) S2 (r :: used)
          (List.nodup_cons.mpr ⟨hr1, hS1_nd⟩) hS2_nd (List.nodup_cons.mpr ⟨hr_not_used, hused_nd⟩)
          (Or.inl (by simp))
          (fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hrF, List.mem_cons_self .., hr2⟩
            · have ⟨a, b, c⟩ := hused_sub e he'
              exact ⟨a, List.mem_cons_of_mem _ b, c⟩)
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)

-- ============================================================================
-- Section 6: Headline Exact Theorems
-- ============================================================================

theorem sat_grid2_D2_ge {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2)
    {F : List (Pt t1 t2)} (hsat : isGrid2D2Sat F) :
    t1 + t2 - 1 ≤ F.length := by
  have hcross : ∀ (p1 : Fin t1 → Bool) (p2 : Fin t2 → Bool),
      ((∃ x : Fin t1, p1 x = true) ∨ (∃ y : Fin t2, p2 y = true)) →
      ((∃ x : Fin t1, p1 x = false) ∨ (∃ y : Fin t2, p2 y = false)) →
      ∃ r ∈ F, p1 r.1 ≠ p2 r.2 := by
    intro p1 p2 hT hF
    by_cases h1T : ∃ x : Fin t1, p1 x = true
    · by_cases h1F : ∃ x : Fin t1, p1 x = false
      · exact grid2_bipartite_connected h2 hsat p1 p2 h1T h1F
      · -- p1 is constantly true! So some y has p2 y = false.
        have h2F : ∃ y : Fin t2, p2 y = false := by
          rcases hF with h | h
          · exact False.elim (h1F h)
          · exact h
        obtain ⟨y, hy⟩ := h2F
        obtain ⟨r, hr, hry⟩ := grid2_hit_every_row h1 hsat y
        have h1all : p1 r.1 = true := by
          cases hv : p1 r.1
          · exact False.elim (h1F ⟨r.1, hv⟩)
          · rfl
        exact ⟨r, hr, by rw [h1all, hry, hy]; decide⟩
    · -- p1 is constantly false! So some y has p2 y = true.
      have h2T : ∃ y : Fin t2, p2 y = true := by
        rcases hT with h | h
        · exact False.elim (h1T h)
        · exact h
      obtain ⟨y, hy⟩ := h2T
      obtain ⟨r, hr, hry⟩ := grid2_hit_every_row h1 hsat y
      have h1all : p1 r.1 = false := by
        cases hv : p1 r.1
        · rfl
        · exact False.elim (h1T ⟨r.1, hv⟩)
      exact ⟨r, hr, by rw [h1all, hry, hy]; decide⟩
  exact grow_spanning_edges hcross (t1 + t2) [⟨0, by omega⟩] [] []
    (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) List.nodup_nil List.nodup_nil
    (Or.inl (by simp)) (fun _ h => nomatch h) (by simp) (by simp)

/-- Exact induced saturation number of the diamond D_2 (K_{1,2,1}) in every
    2D hypergrid [t1] x [t2]: sat*([t1] x [t2], D_2) = t1 + t2 - 1 for all t1, t2 >= 1. -/
theorem sat_grid2_D2_exact {t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) :
    isGrid2D2Sat (canonChain2 t1 t2 h1 h2) ∧
    (canonChain2 t1 t2 h1 h2).length = t1 + t2 - 1 ∧
    ∀ F : List (Pt t1 t2), isGrid2D2Sat F → t1 + t2 - 1 ≤ F.length :=
  ⟨canonChain2_isGrid2D2Sat t1 t2 h1 h2,
   canonChain2_length t1 t2 h1 h2,
   fun _ hF => sat_grid2_D2_ge h1 h2 hF⟩

/-- Exact induced saturation number of the diamond D_2 (K_{1,2,1}) in every
    square hypergrid [t]^2: sat*([t]^2, D_2) = 2 * t - 1 for all t >= 1. -/
theorem sat_grid_sq_D2_exact {t : Nat} (ht : 1 ≤ t) :
    isGrid2D2Sat (canonChain2 t t ht ht) ∧
    (canonChain2 t t ht ht).length = 2 * t - 1 ∧
    ∀ F : List (Pt t t), isGrid2D2Sat F → 2 * t - 1 ≤ F.length := by
  have ⟨hs, hl, hlb⟩ := sat_grid2_D2_exact ht ht
  exact ⟨hs, by omega, fun F hF => by have := hlb F hF; omega⟩

end HypergridD2_2DExact
