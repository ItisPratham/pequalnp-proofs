import Mathlib
import WeightedLower

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.Represents

abbrev Cell := Fin 5 × Fin 5

def cellInput (p : Cell) := active p.1 p.2

def cellTarget (p : Cell) := supportTarget p.1 p.2

def projectedMono (S : Finset (Fin 10)) (f : Cell → Bool) : Prop :=
  ∀ p q : Cell, (∀ k ∈ S, cellInput p k = true → cellInput q k = true) →
    f p = true → f q = true

def forcedAt (z p : Cell) (a : Fin 10) : Prop :=
  ∀ k : Fin 10, k ≠ a → cellInput p k = true → cellInput z k = true

instance (z p : Cell) (a : Fin 10) : Decidable (forcedAt z p a) := by
  unfold forcedAt
  infer_instance

lemma forced_mem {p z : Cell} {a : Fin 10} {S : Finset (Fin 10)} {f : Cell → Bool}
    (mono : projectedMono S f) (hp : f p = true) (hz : f z = false) (hforce : forcedAt z p a) :
    a ∈ S := by
  by_contra h
  have := mono p z (fun k hk => hforce k (fun e => h (e ▸ hk))) hp
  rw [hz] at this
  contradiction

def pathVertex (k : Fin 9) : Fin 10 := ![0, 5, 2, 8, 3, 6, 1, 7, 4] k

set_option maxRecDepth 3000 in
set_option maxHeartbeats 400000 in
lemma path_edge_forced : ∀ i : Fin 8, ∃ p q r : Cell,
    cellTarget p = true ∧ cellTarget q = false ∧ cellTarget r = false ∧
    forcedAt q p (pathVertex i.castSucc) ∧ forcedAt r p (pathVertex i.succ) := by
  intro i
  let p : Fin 8 → Cell := ![(0,0), (2,0), (2,3), (3,3), (3,1), (1,1), (1,2), (4,2)]
  let q : Fin 8 → Cell := ![(1,0), (2,1), (0,3), (3,0), (0,1), (1,0), (2,2), (4,4)]
  let r : Fin 8 → Cell := ![(0,1), (1,0), (2,1), (0,3), (3,0), (0,1), (1,0), (2,2)]
  refine ⟨p i, q i, r i, ?_⟩
  revert i
  decide +kernel

lemma pathVertex_injective : Function.Injective pathVertex := by decide +kernel

lemma path_forces_nine {S : Finset (Fin 10)} (h : ∀ a : Fin 9, pathVertex a ∈ S) :
    9 ≤ S.card := by
  let e : Fin 9 ↪ Fin 10 := ⟨pathVertex, pathVertex_injective⟩
  have hs : (Finset.univ : Finset (Fin 9)).map e ⊆ S := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact h a
  simpa using Finset.card_le_card hs

lemma or_factor_large {A B : Finset (Fin 10)} {f g : Cell → Bool}
    (disj : Disjoint A B) (mf : projectedMono A f) (mg : projectedMono B g)
    (result : ∀ p, (f p || g p) = cellTarget p) : 9 ≤ A.card ∨ 9 ≤ B.card := by
  have edge : ∀ i : Fin 8,
      (pathVertex i.castSucc ∈ A ∧ pathVertex i.succ ∈ A) ∨
      (pathVertex i.castSucc ∈ B ∧ pathVertex i.succ ∈ B) := by
    intro i
    obtain ⟨p, q, r, hp, hq, hr, hforce1, hforce2⟩ := path_edge_forced i
    rw [← result, Bool.or_eq_true] at hp
    rw [← result, Bool.or_eq_false_iff] at hq hr
    exact hp.imp (fun hf => ⟨forced_mem mf hf hq.1 hforce1, forced_mem mf hf hr.1 hforce2⟩)
      (fun hg => ⟨forced_mem mg hg hq.2 hforce1, forced_mem mg hg hr.2 hforce2⟩)
  have links {X Y : Finset (Fin 10)} (hd : Disjoint X Y)
      (pairs : ∀ i : Fin 8,
        (pathVertex i.castSucc ∈ X ∧ pathVertex i.succ ∈ X) ∨
        (pathVertex i.castSucc ∈ Y ∧ pathVertex i.succ ∈ Y))
      (start : pathVertex 0 ∈ X) : ∀ a : Fin 9, pathVertex a ∈ X := by
    intro a
    induction a using Fin.induction with
    | zero => exact start
    | succ i ih =>
      rcases pairs i with hx | hy
      · exact hx.2
      · exact (Finset.disjoint_left.mp hd ih hy.1).elim
  rcases edge 0 with h | h
  · exact Or.inl (path_forces_nine (links disj edge h.1))
  · exact Or.inr (path_forces_nine (links disj.symm (fun i => (edge i).symm) h.1))

def firstZero : Cell := (0, 1)
def secondZero : Cell := (3, 0)

def firstNeeded : Finset (Fin 10) := {1, 3, 4, 5, 7}
def secondNeeded : Finset (Fin 10) := {0, 2, 4, 6, 8}

def zeroForces (z : Cell) (must : Finset (Fin 10)) : Prop :=
  cellTarget z = false ∧ ∀ a : Fin 10, a ∈ must →
    ∃ p : Cell, cellTarget p = true ∧ forcedAt z p a

lemma first_forces : zeroForces firstZero firstNeeded := by
  unfold zeroForces
  decide +kernel
lemma second_forces : zeroForces secondZero secondNeeded := by
  unfold zeroForces
  decide +kernel

lemma and_factor_large {A B : Finset (Fin 10)} {f g : Cell → Bool}
    (disj : Disjoint A B) (mf : projectedMono A f) (mg : projectedMono B g)
    (result : ∀ p, (f p && g p) = cellTarget p) : 9 ≤ A.card ∨ 9 ≤ B.card := by
  have forces {z : Cell} {must : Finset (Fin 10)} (h : zeroForces z must) :
      must ⊆ A ∨ must ⊆ B := by
    have hz : f z = false ∨ g z = false := by
      simpa only [Bool.and_eq_false_iff] using (result z).trans h.1
    apply hz.imp
    · intro hf a ha
      obtain ⟨p, hp, hforce⟩ := h.2 a ha
      have hboth : f p = true ∧ g p = true := by simpa only [Bool.and_eq_true] using (result p).trans hp
      exact forced_mem mf hboth.1 hf hforce
    · intro hg a ha
      obtain ⟨p, hp, hforce⟩ := h.2 a ha
      have hboth : f p = true ∧ g p = true := by simpa only [Bool.and_eq_true] using (result p).trans hp
      exact forced_mem mg hboth.2 hg hforce
  have htwo₁ : (4 : Fin 10) ∈ firstNeeded := by decide
  have htwo₂ : (4 : Fin 10) ∈ secondNeeded := by decide
  have h9 : (firstNeeded ∪ secondNeeded).card = 9 := by decide
  rcases forces first_forces with h₁ | h₁ <;> rcases forces second_forces with h₂ | h₂
  · exact Or.inl (h9 ▸ Finset.card_le_card (Finset.union_subset h₁ h₂))
  · exact (Finset.disjoint_left.mp disj (h₁ htwo₁) (h₂ htwo₂)).elim
  · exact (Finset.disjoint_left.mp disj (h₂ htwo₂) (h₁ htwo₁)).elim
  · exact Or.inr (h9 ▸ Finset.card_le_card (Finset.union_subset h₁ h₂))

end PEqualNP.Outside.LMeta123881Scratch
