import Unate

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers

variable {n : ℕ}

def stock (gs : List Gate) (n : ℕ) := suppsFrom gs (inputSupps n)

def wireOrder (gs : List Gate) (W : Finset ℕ) (x y : Fin n → Bool) : Prop :=
  ∀ w ∈ W, wireValue gs w x = true → wireValue gs w y = true

theorem stock_snoc (gs : List Gate) (g : Gate) :
    stock (gs ++ [g]) n = stock gs n ++ [gateSupp (stock gs n) g] := by
  simp only [stock, suppsFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rank_snoc (gs : List Gate) (g : Gate) :
    binaryCount (gs ++ [g]) = binaryCount gs + binaryCount [g] := by
  simp only [binaryCount, List.filter_append, List.length_append]

theorem eval_snoc (gs : List Gate) (g : Gate) (x : Fin n → Bool) (w : ℕ) :
    wireValue (gs ++ [g]) w x =
      if w = (stock gs n).length then g.op.eval (g.inputs.map (fun a => wireValue gs a x))
      else wireValue gs w x := by
  let bank := wiresFrom gs (List.ofFn x)
  have hb : (stock gs n).length = bank.length :=
    (agree_wiresFrom x x gs _ _ _ (agree_inputs _ _)).1
  change (wiresFrom (gs ++ [g]) _).getD w false = _
  rw [wiresFrom_append]
  change (bank ++ [_]).getD w false = _
  by_cases hw : w = (stock gs n).length
  · rw [if_pos hw, hw, hb, getD_snoc_eq]
    rfl
  · rw [if_neg hw, getD_snoc_ne _ _ _ _ (by omega)]
    rfl

theorem mono_gate_step (g : Gate) (op : g.op = .and ∨ g.op = .or) (a b : ℕ → Bool)
    (agree : ∀ u ∈ g.inputs, a u = true → b u = true) :
    g.op.eval (g.inputs.map a) = true → g.op.eval (g.inputs.map b) = true := by
  rcases op with ha | hb
  · simp only [ha, GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro yes _ ⟨i, hi, rfl⟩
    exact agree i hi (yes _ ⟨i, hi, rfl⟩)
  · simp only [hb, GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨_, ⟨i, hi, rfl⟩, hv⟩
    exact ⟨_, ⟨i, hi, rfl⟩, agree i hi hv⟩

theorem descend_cut (pre suffix : List Gate) (W : Finset ℕ)
    (fit : ∀ g ∈ pre ++ suffix, Ok g)
    (mono : ∀ g ∈ suffix, g.op = .and ∨ g.op = .or)
    (sat : (front (stock (pre ++ suffix) n) W).card = binaryCount (pre ++ suffix) + W.card) :
    ∃ V : Finset ℕ,
      front (stock pre n) V = front (stock (pre ++ suffix) n) W ∧
      (front (stock pre n) V).card = binaryCount pre + V.card ∧
      ∀ x y : Fin n → Bool, wireOrder pre V x y → wireOrder (pre ++ suffix) W x y := by
  induction suffix using List.reverseRecOn generalizing W with
  | nil => exact ⟨W, by simp, by simpa using sat, by simp⟩
  | append_singleton gs g ih =>
    let L := stock (pre ++ gs) n
    have fit' : ∀ g' ∈ pre ++ gs, Ok g' := by
      intro g' hg'
      exact fit g' (by rw [← List.append_assoc]; exact List.mem_append_left _ hg')
    have hmono : ∀ g' ∈ gs, g'.op = .and ∨ g'.op = .or := fun g' hg' => mono g' (by simp [hg'])
    have hg := fit g (by simp)
    have hcnt : Cnt (binaryCount (pre ++ gs)) L := by
      simpa only [zero_add, L, stock] using
        weighted_support (pre ++ gs) fit' 0 (inputSupps n) cnt_inputs
    rw [← List.append_assoc, stock_snoc, rank_snoc] at sat
    let W' := if L.length ∈ W then predecessors L g W else W
    have hfront : front (L ++ [gateSupp L g]) W = front L W' := by
      by_cases hw : L.length ∈ W
      · simpa only [W', if_pos hw] using front_replace L g W hw
      · rw [show W' = W from if_neg hw]
        apply Finset.biUnion_congr rfl
        intro i hi
        exact getD_snoc_ne _ _ _ _ (fun e => hw (e ▸ hi))
    have hs : (front L W').card = binaryCount (pre ++ gs) + W'.card := by
      by_cases hw : L.length ∈ W
      · simpa only [W', if_pos hw] using (front_advance_weighted L g W _ hcnt hg.2 hw sat).1
      · rw [show W' = W from if_neg hw]
        have hle : (front L W).card ≤ binaryCount (pre ++ gs) + W.card := hcnt W
        rw [hfront, show W' = W from if_neg hw] at sat
        omega
    obtain ⟨V, hV, hSat, hOrder⟩ := ih W' fit' hmono hs
    refine ⟨V, ?_, hSat, ?_⟩
    · rw [← List.append_assoc, stock_snoc, hfront]
      exact hV
    · intro x y hxy w hw hv
      have hstep := hOrder x y hxy
      rw [← List.append_assoc, eval_snoc] at hv ⊢
      by_cases eq : w = L.length
      · subst w
        rw [if_pos rfl] at hv ⊢
        apply mono_gate_step g (mono g (by simp)) _ _ _ hv
        intro a ha
        apply hstep a
        rw [show W' = predecessors L g W from if_pos hw]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr ha)
      · rw [if_neg eq] at hv ⊢
        apply hstep w _ hv
        by_cases hW : L.length ∈ W
        · rw [show W' = predecessors L g W from if_pos hW]
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq, hw⟩)
        · rwa [show W' = W from if_neg hW]

end PEqualNP.Outside.LMeta123881Scratch
