module

public import Mathlib

/-!
# Independent finite sums in triangle-free graphs

For two nonempty sets of indices, read the indices in order, recording membership
in the left set only, the right set only, or both. Evaluate the edge relation
using a single idempotent ultrafilter, with earlier indices quantified first.
Idempotence lets us double any letter without changing the result.

Two different consecutive letters can be lifted to three coordinates so that
all three pairwise projections give the original word up to such repetitions.
For instance "left, both" lifts to increments on X, XY, XYZ in that order.
A triangle in the averaged relation would therefore give a triangle in the
original one. The proof below handles all word lengths by induction, then
takes a finite intersection over the pairs of subsets and passes to intervals.

The only role of the upstream conjecture is to supply the final statement.
-/

open Filter SimpleGraph

namespace Erdos895HindmanProof

/- A direct maximal-filter proof of the idempotent used below.
   Families contain predicates on the naturals. -/
private abbrev Family := Set (ℕ → Prop)

private structure Proper (F : Family) : Prop where
  tail (n : ℕ) : (fun i => n < i) ∈ F
  mono {p q : ℕ → Prop} : p ∈ F → (∀ i, p i → q i) → q ∈ F
  meet {p q : ℕ → Prop} : p ∈ F → q ∈ F → (fun i => p i ∧ q i) ∈ F
  pick {p : ℕ → Prop} : p ∈ F → ∃ i, p i

private def shift (F : Family) (p : ℕ → Prop) (x : ℕ) : Prop :=
  (fun y => p (x + y)) ∈ F

private def prodF (F G : Family) : Family := {p | shift G p ∈ F}

private def Stable (F : Family) : Prop := F ⊆ prodF F F

private theorem prod_mono {F G U V : Family} (h : Proper F) (h₁ : F ⊆ U) (h₂ : G ⊆ V) :
    prodF F G ⊆ prodF U V := by
  intro p hp
  exact h₁ (h.mono (p := shift G p) (q := shift V p) hp (fun _ hx => h₂ hx))

private theorem prod_assoc (F G H : Family) :
    prodF (prodF F G) H = prodF F (prodF G H) := by
  apply Set.ext
  intro p
  change (fun x => (fun y => (fun z => p ((x+y)+z)) ∈ H) ∈ G) ∈ F ↔
    (fun x => (fun y => (fun z => p (x+(y+z))) ∈ H) ∈ G) ∈ F
  simp only [add_assoc]

private theorem prod_proper {F G : Family} (hf : Proper F) (hg : Proper G) :
    Proper (prodF F G) where
  tail n := hf.mono (hf.tail n) (q := shift G (fun i => n < i)) fun x hx =>
    hg.mono (hg.tail 0) (q := fun y => n < x + y) (by intros; omega)
  mono {p q} hp h := hf.mono (p := shift G p) (q := shift G q) hp fun x hx =>
    hg.mono (p := fun y => p (x + y)) (q := fun y => q (x + y)) hx fun y => h (x + y)
  meet {p q} hp hq := hf.mono (hf.meet (p := shift G p) (q := shift G q) hp hq)
    (q := shift G (fun i => p i ∧ q i)) fun x hx =>
      hg.meet (p := fun y => p (x + y)) (q := fun y => q (x + y)) hx.1 hx.2
  pick {p} hp := by
    obtain ⟨x, hx⟩ := hf.pick (p := shift G p) hp
    obtain ⟨y, hy⟩ := hg.pick (p := fun y => p (x + y)) hx
    exact ⟨x + y, hy⟩

private theorem maximize (base : Family) (req : Prop) (hb : Proper base)
    (hs : req → Stable base) :
    ∃ F : Family, base ⊆ F ∧ Proper F ∧ (req → Stable F) ∧
      ∀ G : Family, F ⊆ G → Proper G → (req → Stable G) → G ⊆ F := by
  let S : Set Family := {F | base ⊆ F ∧ Proper F ∧ (req → Stable F)}
  have hz : ∃ F, Maximal (· ∈ S) F := by
    apply zorn_subset S
    intro C hC chain
    by_cases h : C.Nonempty
    · let F : Family := ⋃₀ C
      have sub : ∀ D ∈ C, D ⊆ F := by
        intro D hd p hp
        exact ⟨D, hd, hp⟩
      have prop : Proper F := by
        obtain ⟨D, hd⟩ := h
        refine ⟨fun n => sub D hd ((hC hd).2.1.tail n), ?_, ?_, ?_⟩
        · rintro p q ⟨A, ha, hp⟩ hpq
          exact sub A ha ((hC ha).2.1.mono hp hpq)
        · rintro p q ⟨A, ha, hp⟩ ⟨B, hb', hq⟩
          obtain ⟨D', hd', hA, hB⟩ := chain.directedOn A ha B hb'
          exact sub D' hd' ((hC hd').2.1.meet (hA hp) (hB hq))
        · rintro p ⟨A, ha, hp⟩
          exact (hC ha).2.1.pick hp
      obtain ⟨D, hd⟩ := h
      refine ⟨F, ⟨(hC hd).1.trans (sub D hd), prop, ?_⟩, sub⟩
      rintro hr p ⟨A, ha, hp⟩
      exact prod_mono (hC ha).2.1 (sub A ha) (sub A ha) ((hC ha).2.2 hr hp)
    · exact ⟨base, ⟨(Set.Subset.refl _), hb, hs⟩, fun A ha => (h ⟨A, ha⟩).elim⟩
  obtain ⟨F, ⟨hsub, hp, hst⟩, hmax⟩ := hz
  exact ⟨F, hsub, hp, hst, fun G hfg hg hs' => hmax ⟨hsub.trans hfg, hg, hs'⟩ hfg⟩

private structure Mean (U : Family) : Prop extends Proper U where
  neg {p : ℕ → Prop} : p ∉ U → (fun x => ¬p x) ∈ U
  idem : prodF U U = U

private theorem exists_mean : ∃ U, Mean U := by
  classical
  let B : Family := {p | ∃ n, ∀ i, n < i → p i}
  have hb : Proper B := by
    refine ⟨fun n => ⟨n, fun _ h => h⟩, ?_, ?_, ?_⟩
    · rintro p q ⟨n, hn⟩ h
      exact ⟨n, fun i hi => h i (hn i hi)⟩
    · rintro p q ⟨n, hn⟩ ⟨m, hm⟩
      exact ⟨max n m, fun i hi => ⟨hn i (by omega), hm i (by omega)⟩⟩
    · rintro p ⟨n, hn⟩
      exact ⟨n + 1, hn _ (by omega)⟩
  have bs : Stable B := by
    rintro p ⟨n, hn⟩
    exact ⟨n, fun i hi => ⟨0, fun j _ => hn (i+j) (by omega)⟩⟩
  obtain ⟨F, _, hf, sf, mf⟩ := maximize B True hb (fun _ => bs)
  obtain ⟨U, hfu, hu, _, mu⟩ := maximize F False hf False.elim
  have neg : ∀ p : ℕ → Prop, p ∉ U → (fun i => ¬p i) ∈ U := by
    intro p hp
    by_contra hn
    let V : Family := {q | ∃ a ∈ U, ∀ i, a i → p i → q i}
    have huv : U ⊆ V := fun a ha => ⟨a, ha, fun _ h _ => h⟩
    have hv : Proper V := by
      refine ⟨fun n => huv (hu.tail n), ?_, ?_, ?_⟩
      · rintro a b ⟨c, hc, h⟩ hab
        exact ⟨c, hc, fun i x y => hab i (h i x y)⟩
      · rintro a b ⟨c, hc, h⟩ ⟨d, hd, k⟩
        exact ⟨_, hu.meet hc hd, fun i x y => ⟨h i x.1 y, k i x.2 y⟩⟩
      · rintro a ⟨c, hc, h⟩
        by_contra he
        exact hn (hu.mono hc (fun i x y => he ⟨i, h i x y⟩))
    exact hp (mu V huv hv False.elim (show p ∈ V from ⟨_, hu.tail 0, fun _ _ y => y⟩))
  -- F * U is stable, so maximality makes it equal to F.
  have sf' : F ⊆ prodF F F := sf trivial
  have le : F ⊆ prodF F U :=
    sf'.trans (prod_mono hf (Set.Subset.refl _) hfu)
  have hle : F ⊆ prodF F (prodF U F) :=
    sf'.trans (prod_mono hf (Set.Subset.refl _)
      (sf'.trans (prod_mono hf hfu (Set.Subset.refl _))))
  have back : prodF F U ⊆ F := by
    apply mf _ le (prod_proper hf hu)
    intro _
    unfold Stable
    rw [← prod_assoc (prodF F U) F U, prod_assoc F U F]
    exact prod_mono hf hle (Set.Subset.refl _)
  -- Adjoin every shift of a U-large predicate. This preserves stability.
  let J : Family := {p | ∃ a ∈ F, ∃ q ∈ U, ∀ i, a i → shift U q i → p i}
  have fj : F ⊆ J := fun p hp => ⟨p, hp, _, hu.tail 0, fun _ h _ => h⟩
  have ju : U ⊆ prodF J U :=
    fun p hp => ⟨_, hf.tail 0, p, hp, fun _ _ h => h⟩
  have hj : Proper J := by
    refine ⟨fun n => fj (hf.tail n), ?_, ?_, ?_⟩
    · rintro p q ⟨a, ha, b, hb', h⟩ h'
      exact ⟨a, ha, b, hb', fun i x y => h' i (h i x y)⟩
    · rintro p q ⟨a, ha, b, hb', h⟩ ⟨c, hc, d, hd, g⟩
      refine ⟨_, hf.meet ha hc, _, hu.meet hb' hd, ?_⟩
      intro i hi hi'
      change (fun j => b (i+j) ∧ d (i+j)) ∈ U at hi'
      exact ⟨h i hi.1 (hu.mono hi' (q := fun j => b (i+j)) (fun _ => And.left)),
        g i hi.2 (hu.mono hi' (q := fun j => d (i+j)) (fun _ => And.right))⟩
    · rintro p ⟨a, ha, q, hq, h⟩
      by_contra he
      have hneg : (fun i => ¬ q i) ∈ F := by
        apply back
        exact hf.mono ha (q := shift U (fun j => ¬q j)) fun i hi =>
          neg (fun j => q (i+j)) fun hq' => he ⟨i, h i hi hq'⟩
      obtain ⟨_, ht, nh⟩ := hu.pick (hu.meet hq (hfu hneg))
      exact nh ht
  have jj := prod_proper hj hj
  have jf : J ⊆ F := by
    apply mf J fj hj
    rintro _ p ⟨a, ha, q, hq, h⟩
    have ha' : a ∈ prodF J J := prod_mono hf fj fj (sf trivial ha)
    have hq' : q ∈ prodF (prodF J J) U := by
      rw [prod_assoc]
      exact prod_mono hj (Set.Subset.refl _) ju (ju hq)
    exact jj.mono (jj.meet ha' (show shift U q ∈ prodF J J from hq'))
      fun i hi => h i hi.1 hi.2
  have uf : U ⊆ F := ju.trans ((prod_mono hj jf (Set.Subset.refl _)).trans back)
  have eq : F = U := Set.Subset.antisymm hfu uf
  have idF : prodF F U = F := Set.Subset.antisymm back le
  rw [eq] at idF
  exact ⟨U, hu, fun {p} => neg p, idF⟩

private abbrev Edge := ℕ → ℕ → Prop
private def Free (R : Edge) := ∀ x y z, R x y → R x z → R y z → False
private def rev (R : Edge) : Edge := fun x y => R y x
private theorem reverse_free {R : Edge} (h : Free R) : Free (rev R) :=
  fun x y z a b c => h z y x c b a

private def L (U : Family) (R : Edge) : Edge :=
  fun x y => (fun i => R (x+i) y) ∈ U
private def D (U : Family) (R : Edge) : Edge :=
  fun x y => (fun i => R x (y+i)) ∈ U
private def B (U : Family) (R : Edge) : Edge :=
  fun x y => (fun i => R (x+i) (y+i)) ∈ U

variable {U : Family}

private theorem twice (u : Mean U) (p : ℕ → Prop) :
    ((fun i => (fun j => p (i+j)) ∈ U) ∈ U) ↔ p ∈ U := by
  change p ∈ prodF U U ↔ p ∈ U
  rw [u.idem]

private theorem LL (u : Mean U) (R : Edge) : L U (L U R) = L U R := by
  funext x y
  apply propext
  simpa only [L, add_assoc] using twice u (fun i => R (x+i) y)

private theorem DD (u : Mean U) (R : Edge) : D U (D U R) = D U R := by
  funext x y
  apply propext
  simpa only [D, add_assoc] using twice u (fun i => R x (y+i))

private theorem BB (u : Mean U) (R : Edge) : B U (B U R) = B U R := by
  funext x y
  apply propext
  simpa only [B, add_assoc] using twice u (fun i => R (x+i) (y+i))

private theorem freeB (u : Mean U) {R : Edge} (h : Free R) : Free (B U R) := by
  intro x y z a b c
  unfold B at a b c
  obtain ⟨i, hi, hj, hk⟩ := u.pick (u.meet a (u.meet b c))
  exact h (x+i) (y+i) (z+i) hi hj hk

-- Increments on X, Y, Z.
private theorem freeLD (u : Mean U) {R : Edge} (h : Free R) : Free (L U (D U R)) := by
  intro x y z a b c
  simp only [L, D] at a b c
  obtain ⟨i, hi, hi'⟩ := u.pick (u.meet a b)
  obtain ⟨j, hj, hj'⟩ := u.pick (u.meet hi c)
  obtain ⟨k, hk, hk'⟩ := u.pick (u.meet hi' hj')
  exact h (x+i) (y+j) (z+k) hj hk hk'

-- Increments on X, XY, XYZ.
private theorem freeLB (u : Mean U) {R : Edge} (h : Free R) : Free (L U (B U R)) := by
  intro x y z a b c
  rw [← BB u R] at a
  rw [← LL u (B U R)] at b
  simp only [L, B] at a b c
  obtain ⟨i, hi, hi'⟩ := u.pick (u.meet a b)
  obtain ⟨j, hj, hj', hj''⟩ := u.pick (u.meet hi (u.meet hi' c))
  obtain ⟨k, hk, hk', hk''⟩ := u.pick (u.meet hj (u.meet hj' hj''))
  exact h (x+i+j+k) (y+j+k) (z+k) hk hk' hk''

-- Increments on XYZ, XY, X.
private theorem freeBL (u : Mean U) {R : Edge} (h : Free R) : Free (B U (L U R)) := by
  intro x y z a b c
  rw [← BB u (L U R)] at a
  rw [← LL u R] at b
  simp only [B, L] at a b c
  obtain ⟨i, hi, hi', hi''⟩ := u.pick (u.meet a (u.meet b c))
  obtain ⟨j, hj, hj', hj''⟩ := u.pick (u.meet hi (u.meet hi' hi''))
  obtain ⟨k, hk, hk'⟩ := u.pick (u.meet hj hj')
  exact h (x+i+j+k) (y+i+j) (z+i) hk hk' hj''

private theorem freeDL (u : Mean U) {R : Edge} (h : Free R) : Free (D U (L U R)) :=
  reverse_free (freeLD u (reverse_free h))

private theorem freeDB (u : Mean U) {R : Edge} (h : Free R) : Free (D U (B U R)) :=
  reverse_free (freeLB u (reverse_free h))

private theorem freeBD (u : Mean U) {R : Edge} (h : Free R) : Free (B U (D U R)) :=
  reverse_free (freeBL u (reverse_free h))

-- Once both sets occur, any next letter preserves this three-part invariant.
private def Ready (U : Family) (R : Edge) :=
  Free R ∧ Free (L U R) ∧ Free (D U R)

private theorem readyL (u : Mean U) {R : Edge} (h : Free (L U R)) : Ready U (L U R) :=
  ⟨h, by rw [LL u]; exact h, by rw [← LL u R]; exact freeDL u h⟩

private theorem readyD (u : Mean U) {R : Edge} (h : Free (D U R)) : Ready U (D U R) :=
  ⟨h, by rw [← DD u R]; exact freeLD u h, by rw [DD u]; exact h⟩

private theorem readyB (u : Mean U) {R : Edge} (h : Free (B U R)) : Ready U (B U R) :=
  ⟨h, by rw [← BB u R]; exact freeLB u h, by rw [← BB u R]; exact freeDB u h⟩

private def State (U : Family) (R : Edge) (p q : Prop) (T : Edge) :=
  (¬p ∧ ¬q ∧ T = R) ∨ (p ∧ ¬q ∧ T = L U R) ∨
  (¬p ∧ q ∧ T = D U R) ∨ (p ∧ q ∧ Ready U T)

private theorem stepL (u : Mean U) {R T : Edge} {p q : Prop} (hr : Free R)
    (s : State U R p q T) : State U R True q (L U T) := by
  rcases s with ⟨_, hq, rfl⟩ | ⟨_, hq, rfl⟩ | ⟨_, hq, rfl⟩ | ⟨_, hq, ht⟩
  · exact Or.inr (Or.inl ⟨trivial, hq, rfl⟩)
  · exact Or.inr (Or.inl ⟨trivial, hq, LL u R⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨trivial, hq, readyL u (freeLD u hr)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨trivial, hq, readyL u ht.2.1⟩))

private theorem stepD (u : Mean U) {R T : Edge} {p q : Prop} (hr : Free R)
    (s : State U R p q T) : State U R p True (D U T) := by
  rcases s with ⟨hp, _, rfl⟩ | ⟨hp, _, rfl⟩ | ⟨hp, _, rfl⟩ | ⟨hp, _, ht⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hp, trivial, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hp, trivial, readyD u (freeDL u hr)⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hp, trivial, DD u R⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hp, trivial, readyD u ht.2.2⟩))

private theorem stepB (u : Mean U) {R T : Edge} {p q : Prop} (hr : Free R)
    (s : State U R p q T) : State U R True True (B U T) := by
  refine Or.inr (Or.inr (Or.inr ⟨trivial, trivial, readyB u ?_⟩))
  rcases s with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, ht⟩
  · exact freeB u hr
  · exact freeBL u hr
  · exact freeBD u hr
  · exact freeB u ht.1

/- Finite iterated quantifiers. The head of a tuple is sampled first. -/
private def consN {k : ℕ} (x : ℕ) (a : Fin k → ℕ) : Fin (k+1) → ℕ := Fin.cons x a

private def draw (U : Family) : (k : ℕ) → ((Fin k → ℕ) → Prop) → Prop
  | 0, P => P (fun _ => 0)
  | k+1, P => (fun x => draw U k (fun a => P (consN x a))) ∈ U

private theorem const_mem (u : Mean U) (p : Prop) : ((fun _ => p) ∈ U) ↔ p := by
  constructor
  · intro hp
    obtain ⟨_, h⟩ := u.pick hp
    exact h
  · exact fun h => u.mono (u.tail 0) (fun _ _ => h)

private theorem draw_mono (u : Mean U) {k : ℕ} {P Q : (Fin k → ℕ) → Prop}
    (h : draw U k P) (f : ∀ a, P a → Q a) : draw U k Q := by
  induction k with
  | zero => exact f _ h
  | succ k ih =>
    rw [draw] at h ⊢
    exact u.mono h (fun x hx => ih hx (fun a => f (consN x a)))

private theorem draw_meet (u : Mean U) {k : ℕ} {P Q : (Fin k → ℕ) → Prop}
    (hp : draw U k P) (hq : draw U k Q) : draw U k (fun a => P a ∧ Q a) := by
  induction k with
  | zero => exact ⟨hp, hq⟩
  | succ k ih =>
    rw [draw] at hp hq ⊢
    exact u.mono (u.meet hp hq) (fun _ h => ih h.1 h.2)

private theorem draw_pick (u : Mean U) {k : ℕ} {P : (Fin k → ℕ) → Prop}
    (h : draw U k P) : ∃ a, P a := by
  induction k with
  | zero => exact ⟨fun _ => 0, h⟩
  | succ k ih =>
    rw [draw] at h
    obtain ⟨x, hx⟩ := u.pick h
    obtain ⟨a, ha⟩ := ih hx
    exact ⟨consN x a, ha⟩

private theorem draw_neg (u : Mean U) {k : ℕ} {P : (Fin k → ℕ) → Prop}
    (h : ¬draw U k P) : draw U k (fun a => ¬P a) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [draw] at h ⊢
    exact u.mono (u.neg h) (fun _ hx => ih hx)

private theorem draw_true (u : Mean U) (k : ℕ) : draw U k (fun _ => True) := by
  induction k with
  | zero => exact True.intro
  | succ k ih => rw [draw]; exact (const_mem u _).2 ih

private theorem draw_all (u : Mean U) {k : ℕ} {ι : Type} [Fintype ι]
    {P : ι → (Fin k → ℕ) → Prop} (h : ∀ i, draw U k (P i)) :
    draw U k (fun a => ∀ i, P i a) := by
  classical
  have aux (s : Finset ι) : draw U k (fun a => ∀ i ∈ s, P i a) := by
    induction s using Finset.induction_on with
    | empty => simpa using draw_true u k
    | @insert i s _ ih =>
      exact draw_mono u (draw_meet u (h i) ih) (by
        intro a ha j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact ha.1
        · exact ha.2 j hj')
  simpa using aux Finset.univ

private theorem draw_increasing (u : Mean U) (k m : ℕ) :
    draw U k (fun a => StrictMono a ∧ ∀ i, m < a i) := by
  induction k generalizing m with
  | zero =>
    rw [draw]
    exact ⟨by intro i; exact Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [draw]
    refine u.mono (u.tail m) ?_
    intro x hx
    refine draw_mono u (ih x) ?_
    rintro a ⟨inc, gt⟩
    constructor
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j => simpa [consN] using gt j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ hij).elim
        | succ j =>
          have lt : i < j := Fin.succ_lt_succ_iff.mp hij
          simpa [consN] using inc lt
    · intro i
      cases i using Fin.cases with
      | zero => simpa [consN] using hx
      | succ i => simpa [consN] using lt_trans hx (gt i)

private def wt {k : ℕ} (s : Fin k → Bool) (a : Fin k → ℕ) :=
  ∑ i, if s i then a i else 0

private def touched {k : ℕ} (s : Fin k → Bool) := ∃ i, s i = true

private def rest {k : ℕ} (s : Fin (k+1) → Bool) : Fin k → Bool := fun i => s i.succ

private theorem touched_succ {k : ℕ} (s : Fin (k+1) → Bool) :
    touched s ↔ s 0 = true ∨ touched (rest s) := by
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ i => exact Or.inr ⟨i, hi⟩
  · rintro (h | ⟨i, hi⟩)
    · exact ⟨0, h⟩
    · exact ⟨i.succ, hi⟩

private theorem wt_cons {k : ℕ} (s : Fin (k+1) → Bool) (x : ℕ) (a : Fin k → ℕ) :
    wt s (consN x a) = (if s 0 then x else 0) + wt (rest s) a := by
  unfold wt
  rw [Fin.sum_univ_succ]
  simp only [consN, rest, Fin.cons_zero, Fin.cons_succ]
  rfl

private def avg (U : Family) (R : Edge) {k : ℕ} (s t : Fin k → Bool) : Edge :=
  fun x y => draw U k (fun a => R (x + wt s a) (y + wt t a))

private theorem avg_state (u : Mean U) {R : Edge} (hr : Free R)
    {k : ℕ} (s t : Fin k → Bool) :
    State U R (touched s) (touched t) (avg U R s t) := by
  induction k with
  | zero =>
    refine Or.inl ⟨fun ⟨i, _⟩ => Fin.elim0 i, fun ⟨i, _⟩ => Fin.elim0 i, ?_⟩
    funext x y
    simp [avg, draw, wt]
  | succ k ih =>
    have prev := ih (rest s) (rest t)
    have eq : avg U R s t = fun x y =>
        (fun i => avg U R (rest s) (rest t)
          (x + if s 0 then i else 0) (y + if t 0 then i else 0)) ∈ U := by
      funext x y
      simp only [avg, draw, wt_cons, add_assoc]
    rw [touched_succ, touched_succ, eq]
    cases s 0 <;> cases t 0
    · simpa [const_mem u] using prev
    · simp only [Bool.false_eq_true, false_or, true_or, ite_false, ite_true, add_zero]
      exact stepD u hr prev
    · simp only [Bool.false_eq_true, false_or, true_or, ite_false, ite_true, add_zero]
      exact stepL u hr prev
    · simp only [true_or, ite_true]
      exact stepB u hr prev

private abbrev Idx (k : ℕ) := {s : Finset (Fin k) // s.Nonempty}

private def total {k : ℕ} (a : Fin k → ℕ) (s : Idx k) := ∑ i ∈ s.val, a i

private def mask {k : ℕ} (s : Idx k) : Fin k → Bool := fun i => decide (i ∈ s.val)

private theorem touched_mask {k : ℕ} (s : Idx k) : touched (mask s) := by
  obtain ⟨i, hi⟩ := s.property
  exact ⟨i, decide_eq_true hi⟩

private theorem wt_mask {k : ℕ} (s : Idx k) (a : Fin k → ℕ) :
    wt (mask s) a = total a s := by
  unfold wt mask total
  simp only [decide_eq_true_eq, ← Finset.sum_filter]
  have h : Finset.univ.filter (fun i => i ∈ s.val) = s.val := by ext; simp
  rw [h]

private theorem no_pair (u : Mean U) {R : Edge} (hr : Free R) {k : ℕ}
    (s t : Idx k) : draw U k (fun a => ¬R (total a s) (total a t)) := by
  apply draw_neg u
  have h : Free (avg U R (mask s) (mask t)) := by
    rcases avg_state u hr (mask s) (mask t) with
      ⟨hs, _, _⟩ | ⟨_, ht, _⟩ | ⟨hs, _, _⟩ | ⟨_, _, h⟩
    · exact (hs (touched_mask s)).elim
    · exact (ht (touched_mask t)).elim
    · exact (hs (touched_mask s)).elim
    · exact h.1
  intro he
  have h0 : avg U R (mask s) (mask t) 0 0 := by
    simpa only [avg, wt_mask, zero_add] using he
  exact h 0 0 0 h0 h0 h0

private theorem infinite_case (u : Mean U) {R : Edge} (hr : Free R) (k : ℕ) :
    ∃ a : Fin k → ℕ, (StrictMono a ∧ ∀ i, 0 < a i) ∧
      ∀ s t : Idx k, ¬R (total a s) (total a t) := by
  classical
  have hp : draw U k (fun a => ∀ s t : Idx k, ¬R (total a s) (total a t)) := by
    refine draw_all u (P := fun (s : Idx k) a => ∀ t : Idx k, ¬R (total a s) (total a t)) ?_
    intro s
    refine draw_all u (P := fun (t : Idx k) a => ¬R (total a s) (total a t)) ?_
    exact fun t => no_pair u hr s t
  exact draw_pick u (draw_meet u (draw_increasing u k 0) hp)

private def Fits (k n : ℕ) (R : Edge) :=
  ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ s : Idx k, total a s ∈ Set.Icc 1 n) ∧
    ∀ s t : Idx k, ¬R (total a s) (total a t)

-- A single bound works for every triangle-free relation. Otherwise take the
-- ultrafilter limit of counterexamples and transfer finitely many nonedges back.
private theorem uniform_bound (u : Mean U) (k : ℕ) :
    ∃ n, ∀ R : Edge, Free R → Fits k n R := by
  classical
  by_contra h
  have bad (n : ℕ) : ∃ R : Edge, Free R ∧ ¬Fits k n R := by
    by_contra no
    exact h ⟨n, fun R hr => Classical.byContradiction fun hn => no ⟨R, hr, hn⟩⟩
  choose R hr hn using bad
  let T : Edge := fun x y => (fun n => R n x y) ∈ U
  have ht : Free T := by
    intro x y z hxy hxz hyz
    change (fun n => R n x y) ∈ U at hxy
    change (fun n => R n x z) ∈ U at hxz
    change (fun n => R n y z) ∈ U at hyz
    obtain ⟨n, a, b, c⟩ := u.pick (u.meet hxy (u.meet hxz hyz))
    exact hr n x y z a b c
  obtain ⟨a, ⟨inc, pos⟩, good⟩ := infinite_case u ht k
  have allmem {ι : Type} [Fintype ι] {P : ι → ℕ → Prop} (hp : ∀ i, P i ∈ U) :
      (fun n => ∀ i, P i n) ∈ U := by
    have aux (s : Finset ι) : (fun n => ∀ i ∈ s, P i n) ∈ U := by
      induction s using Finset.induction_on with
      | empty => simpa using (const_mem u True).2 trivial
      | @insert i s _ ih =>
        refine u.mono (u.meet (hp i) ih) ?_
        intro n h' j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact h'.1
        · exact h'.2 j hj'
    simpa using aux Finset.univ
  have small : (fun n => ∀ s : Idx k, total a s < n) ∈ U :=
    allmem (P := fun s n => total a s < n) fun s => u.tail _
  have nonedges : (fun n => ∀ s t : Idx k, ¬R n (total a s) (total a t)) ∈ U := by
    refine allmem (P := fun s n => ∀ t : Idx k, ¬R n (total a s) (total a t)) ?_
    intro s
    refine allmem (P := fun t n => ¬R n (total a s) (total a t)) ?_
    exact fun t => u.neg (p := fun n => R n (total a s) (total a t)) (good s t)
  obtain ⟨n, hs, he⟩ := u.pick (u.meet small nonedges)
  refine hn n ⟨a, inc, fun s => ⟨?_, (hs s).le⟩, he⟩
  change 0 < ∑ i ∈ s.val, a i
  exact Finset.sum_pos (fun i _ => pos i) s.property

private def liftEdge {n : ℕ} (G : SimpleGraph (Set.Icc 1 n)) : Edge :=
  fun i j => ∃ x y : Set.Icc 1 n, x.val = i ∧ y.val = j ∧ G.Adj x y

private theorem lift_free {n : ℕ} {G : SimpleGraph (Set.Icc 1 n)}
    (h : G.CliqueFree 3) : Free (liftEdge G) := by
  rintro i j k ⟨x, y, rfl, rfl, a⟩ ⟨x', z, hx, rfl, b⟩ ⟨y', z', hy, hz, c⟩
  have ex : x' = x := Subtype.ext hx
  have ey : y' = y := Subtype.ext hy
  have ez : z' = z := Subtype.ext hz
  subst x' y' z'
  exact h {x, y, z} (is3Clique_iff.mpr ⟨x, y, z, a, b, c, rfl⟩)

theorem independent_finite_sums :
    ∀ k : ℕ, ∀ᶠ n in atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
      ∃ a : Fin k → ℕ, StrictMono a ∧ ∃ I : Set (Set.Icc 1 n), G.IsIndepSet I ∧
        Subtype.val '' I = {m | ∃ S : Finset (Fin k), S.Nonempty ∧ m = ∑ i ∈ S, a i} := by
  intro k
  obtain ⟨U, u⟩ := exists_mean
  obtain ⟨m, hm⟩ := uniform_bound u k
  refine eventually_atTop.2 ⟨m, ?_⟩
  intro n hn G hg
  obtain ⟨a, inc, bounds, good⟩ := hm (liftEdge G) (lift_free hg)
  let v : Idx k → Set.Icc 1 n := fun s =>
    ⟨total a s, (bounds s).1, (bounds s).2.trans hn⟩
  refine ⟨a, inc, Set.range v, (isIndepSet_iff G).2 ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _ hadj
    exact good s t ⟨v s, v t, rfl, rfl, hadj⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s.val, s.property, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨v ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, rfl⟩

end Erdos895HindmanProof

@[expose] public section

namespace Erdos895

theorem erdos_895.variants.hindman :
    ∀ k : ℕ, ∀ᶠ n in Filter.atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
      ∃ a : Fin k → ℕ, StrictMono a ∧ ∃ I : Set (Set.Icc 1 n), G.IsIndepSet I ∧
        Subtype.val '' I = {m | ∃ S : Finset (Fin k), S.Nonempty ∧ m = ∑ i ∈ S, a i} :=
  Erdos895HindmanProof.independent_finite_sums

end Erdos895

end
