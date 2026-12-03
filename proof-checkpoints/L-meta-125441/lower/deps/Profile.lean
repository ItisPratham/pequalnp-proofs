import Cut

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.Represents

def meaningful (i : Fin 8) : Fin 10 := ![0, 1, 2, 3, 5, 6, 7, 8] i

def usedInputs : Finset (Fin 10) := {0, 1, 2, 3, 5, 6, 7, 8}

def repair (a : Fin 10) (q : Cell) : Fin 10 → Bool :=
  fun i => if i = a then true else cellInput q i

instance (i : Fin 10) (a b : Fin 10 → Bool) : Decidable (increases i a b) := by
  unfold increases
  infer_instance

def pairOpposite (i j : Fin 10) (p q r s : Cell) : Prop :=
  increases j (cellInput p) (repair i q) ∧
  increases j (cellInput r) (repair i s) ∧
  cellTarget p = true ∧ cellTarget q = false ∧ cellTarget r = false ∧ cellTarget s = true

instance (i j : Fin 10) (p q r s : Cell) : Decidable (pairOpposite i j p q r s) := by
  unfold pairOpposite
  infer_instance

lemma useful_conflict (i : Fin 8) :
    ∃ j p q r s, pairOpposite (meaningful i) j p q r s := by
  let other : Fin 8 → Fin 10 := ![1, 0, 0, 0, 6, 5, 5, 5]
  let p : Fin 8 → Cell := ![(0,0), (1,1), (2,3), (3,1), (0,0), (1,1), (1,2), (3,3)]
  let q : Fin 8 → Cell := ![(1,0), (0,1), (0,3), (0,1), (0,1), (1,0), (1,0), (3,0)]
  let r : Fin 8 → Cell := ![(0,1), (1,0), (2,2), (3,0), (1,0), (0,1), (2,2), (0,3)]
  let s : Fin 8 → Cell := ![(1,1), (0,0), (0,2), (0,0), (1,1), (0,0), (2,0), (0,0)]
  refine ⟨other i, p i, q i, r i, s i, ?_⟩
  revert i
  decide +kernel

lemma usedInputs_range (k : Fin 10) : k ∈ usedInputs ↔ ∃ j, meaningful j = k := by
  revert k
  decide +kernel

lemma usedInputs_card : usedInputs.card = 8 := by decide

def sample (p : Cell) (k : Fin 10) : Bool :=
  if k ∈ usedInputs then cellInput p k else false

theorem wire_agrees {gs : List Gate} {w : ℕ} (x y : Fin 10 → Bool)
    (h : ∀ i ∈ (stock gs 10).getD w ∅, x i = y i) :
    wireValue gs w x = wireValue gs w y :=
  (agree_wiresFrom x y gs _ _ _ (agree_inputs _ _)).2.2 w h

theorem wire_on_cell {C : Circuit} (ev : Represents supportTarget C) (p : Cell) :
    wireValue C.gates C.output (cellInput p) = cellTarget p := by
  have hx := ev p.1 p.2
  rw [oneEach_eq] at hx
  exact hx

theorem useful_of_controlled (C : Circuit) (ev : Represents supportTarget C)
    (hu : ∀ k : Fin 10, controlled (wireValue C.gates C.output) k) :
    usedInputs ⊆ (stock C.gates 10).getD C.output ∅ := by
  intro k hk
  obtain ⟨i, rfl⟩ := (usedInputs_range k).mp hk
  by_contra hh
  obtain ⟨j, p, q, r, s, v₁, v₂, hp, hq, hr, hs⟩ := useful_conflict i
  obtain ⟨d, hd⟩ := hu j
  have corrected (t : Cell) :
      wireValue C.gates C.output (repair (meaningful i) t) = cellTarget t :=
    (wire_agrees (repair (meaningful i) t) (cellInput t) (fun k hk' =>
      by simp [repair, show k ≠ meaningful i from fun e => hh (e ▸ hk')])).trans (wire_on_cell ev t)
  cases d
  · have e := hd _ _ v₂
    rw [wire_on_cell ev r, corrected s, hr, hs] at e
    simp [signedLe] at e
  · have e := hd _ _ v₁
    rw [wire_on_cell ev p, corrected q, hp, hq] at e
    simp [signedLe] at e

theorem eval_sample {C : Circuit} (ev : Represents supportTarget C) (p : Cell)
    (hs : (stock C.gates 10).getD C.output ∅ ⊆ usedInputs) :
    wireValue C.gates C.output (sample p) = cellTarget p :=
  (wire_agrees (sample p) (cellInput p) (fun k hk => by simp [sample, hs hk])).trans
    (wire_on_cell ev p)

def firstRows : Finset (Fin 10) := {0, 1, 2, 3}
def firstCols : Finset (Fin 10) := {5, 6, 7, 8}

lemma usedInputs_union : usedInputs = firstRows ∪ firstCols := by decide

lemma row_drop (w : Fin 10) (hw : w ∈ firstRows) : ∃ p q : Cell,
    increases w (sample p) (sample q) ∧ cellTarget p = true ∧ cellTarget q = false := by
  revert w
  decide +kernel

lemma col_rise (w : Fin 10) (hw : w ∈ firstCols) : ∃ p q : Cell,
    increases w (sample p) (sample q) ∧ cellTarget p = false ∧ cellTarget q = true := by
  revert w
  decide +kernel

lemma samples_same_col (i i' j : Fin 5) :
    ∀ w ∈ firstCols, sample (i,j) w = sample (i',j) w := by
  revert i i' j
  decide +kernel

lemma samples_same_row (i j j' : Fin 5) :
    ∀ w ∈ firstRows, sample (i,j) w = sample (i,j') w := by
  revert i j j'
  decide +kernel

end PEqualNP.Outside.LMeta123881Scratch
