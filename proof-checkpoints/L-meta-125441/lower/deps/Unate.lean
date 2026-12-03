import Mathlib
import MonotoneNine

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.LowMergeProof PEqualNP.Represents

variable {n : ℕ}

def increases (k : Fin n) (x y : Fin n → Bool) : Prop :=
  x k = false ∧ y k = true ∧ ∀ i, i ≠ k → x i = y i

def signedLe (sign x y : Bool) : Prop :=
  if sign then x = true → y = true else y = true → x = true

def controlled (f : (Fin n → Bool) → Bool) (k : Fin n) : Prop :=
  ∃ sign : Bool, ∀ x y, increases k x y → signedLe sign (f x) (f y)

def wireValue (gs : List Gate) (w : ℕ) (x : Fin n → Bool) : Bool :=
  (PEqualNP.MetaComplexity.Helpers.wiresFrom gs (List.ofFn x)).getD w false

lemma signed_same (sign x : Bool) : signedLe sign x x := by
  cases sign <;> simp [signedLe]

lemma signed_not (sign x y : Bool) (h : signedLe sign x y) :
    signedLe (!sign) (!x) (!y) := by
  cases sign <;> cases x <;> cases y <;> simp_all [signedLe]

lemma eval_signed (g : Gate) (ok : Ok g) (sign : Bool) (a b : ℕ → Bool)
    (h : ∀ w ∈ g.inputs, signedLe sign (a w) (b w)) :
    signedLe (if isNot g.op then !sign else sign) (g.op.eval (g.inputs.map a))
      (g.op.eval (g.inputs.map b)) := by
  have hop : g.op = .and ∨ g.op = .or ∨ g.op = .not := by simpa [Ok] using ok.1
  rcases g with ⟨op, ins⟩
  change op = .and ∨ op = .or ∨ op = .not at hop
  have step (a b : ℕ → Bool) (hop' : op = .and ∨ op = .or)
      (cmp : ∀ w ∈ ins, a w = true → b w = true) :
      op.eval (ins.map a) = true → op.eval (ins.map b) = true := by
    rcases hop' with rfl | rfl
    · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
      rintro haa _ ⟨w, hw, rfl⟩
      exact cmp w hw (haa _ ⟨w, hw, rfl⟩)
    · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
      rintro ⟨_, ⟨w, hw, rfl⟩, ht⟩
      exact ⟨_, ⟨w, hw, rfl⟩, cmp w hw ht⟩
  have mono (hop' : op = .and ∨ op = .or) :
      signedLe sign (op.eval (ins.map a)) (op.eval (ins.map b)) := by
    cases sign
    · exact step b a hop' h
    · exact step a b hop' h
  rcases hop with rfl | rfl | rfl
  · exact mono (Or.inl rfl)
  · exact mono (Or.inr rfl)
  · cases ins with
    | nil => exact signed_same (!sign) true
    | cons a0 rest => exact signed_not sign (a a0) (b a0) (h a0 List.mem_cons_self)

lemma front_advance_weighted (L : List (Finset (Fin n))) (g : Gate) (W : Finset ℕ)
    (t : ℕ) (hc : Cnt t L) (hg : g.inputs.length ≤ 2) (hW : L.length ∈ W)
    (hs : (front (L ++ [gateSupp L g]) W).card = t + binaryCount [g] + W.card) :
    (front L (predecessors L g W)).card = t + (predecessors L g W).card ∧
    Disjoint (W.erase L.length) g.inputs.toFinset := by
  have hup : g.inputs.toFinset.card ≤ binaryCount [g] + 1 := by
    have hj := List.toFinset_card_le g.inputs
    by_cases he : g.inputs.length = 2 <;> simp [binaryCount, he] <;> omega
  rw [front_replace L g W hW] at hs
  have hcnt : (front L (predecessors L g W)).card ≤ t + (predecessors L g W).card :=
    hc (predecessors L g W)
  have hus := Finset.card_union_add_card_inter (W.erase L.length) g.inputs.toFinset
  change (predecessors L g W).card + _ = _ at hus
  have herase := Finset.card_erase_add_one hW
  refine ⟨by omega, ?_⟩
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  omega

lemma initial_controlled (w : ℕ) (k : Fin n) : controlled (wireValue [] w) k := by
  refine ⟨true, fun x y h => ?_⟩
  change (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true
  by_cases hw : w < n
  · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hw), List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hw), List.getElem_ofFn]
    by_cases e : (⟨w,hw⟩ : Fin n) = k
    · simp [e, h.2.1]
    · rw [h.2.2 _ e]
      exact id
  · simp [hw]

theorem weighted_full (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) (W : Finset ℕ)
    (hs : (front (suppsFrom gs (inputSupps n)) W).card = binaryCount gs + W.card) :
    separated (suppsFrom gs (inputSupps n)) W ∧
      ∀ w ∈ W, ∀ k : Fin n, controlled (wireValue gs w) k := by
  induction gs using List.reverseRecOn generalizing W with
  | nil => exact ⟨input_separated W, fun w _ k => initial_controlled w k⟩
  | append_singleton gs g ih =>
    let L := suppsFrom gs (inputSupps n)
    have ho := hok g (by simp)
    have hok' : ∀ g' ∈ gs, Ok g' := fun g' hg' => hok g' (by simp [hg'])
    have hc : Cnt (binaryCount gs) L := by
      simpa only [zero_add, L] using weighted_support gs hok' 0 (inputSupps n) cnt_inputs
    have s : (front (L ++ [gateSupp L g]) W).card =
        binaryCount gs + binaryCount [g] + W.card := by
      have he : binaryCount (gs ++ [g]) = binaryCount gs + binaryCount [g] := by
        simp only [binaryCount, List.filter_append, List.length_append]
      rw [he] at hs
      simpa only [L, suppsFrom, List.foldl_append, List.foldl_cons, List.foldl_nil] using hs
    have ev (x : Fin n → Bool) (w : ℕ) :
        wireValue (gs ++ [g]) w x =
          if w = L.length then g.op.eval (g.inputs.map (fun a => wireValue gs a x))
          else wireValue gs w x := by
      let v := PEqualNP.MetaComplexity.Helpers.wiresFrom gs (List.ofFn x)
      have hv : L.length = v.length := (agree_wiresFrom x x gs _ _ _ (agree_inputs _ _)).1
      unfold wireValue
      rw [wiresFrom_append]
      change (v ++ [_]).getD w false = _
      by_cases h : w = L.length
      · subst w
        rw [if_pos rfl, hv, getD_snoc_eq]
      · rw [if_neg h, getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hW : L.length ∈ W
    · obtain ⟨spred, hd⟩ := front_advance_weighted L g W _ hc ho.2 hW s
      let V := predecessors L g W
      obtain ⟨hsep, hctl⟩ := ih hok' V spred
      refine ⟨by simpa only [L, suppsFrom, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        separated_step L g W hsep hd, ?_⟩
      intro w hw k
      have iv : ∀ a ∈ g.inputs, a ∈ V := fun a ha =>
        Finset.mem_union_right _ (List.mem_toFinset.mpr ha)
      by_cases e : w = L.length
      · subst w
        have independent (a : ℕ) (ha : k ∉ L.getD a ∅) (x y : Fin n → Bool)
            (variation : increases k x y) : wireValue gs a x = wireValue gs a y :=
          (agree_wiresFrom x y gs _ _ _ (agree_inputs _ _)).2.2 a
            (fun j hj => variation.2.2 j (fun he => ha (he ▸ hj)))
        by_cases hit : ∃ a ∈ g.inputs, k ∈ L.getD a ∅
        · obtain ⟨a, ha, hak⟩ := hit
          obtain ⟨d, hd'⟩ := hctl a (iv a ha) k
          refine ⟨if isNot g.op then !d else d, fun x y xy => ?_⟩
          rw [ev, ev, if_pos rfl, if_pos rfl]
          apply eval_signed g ho d
          intro b hb
          by_cases e : a = b
          · subst b
            exact hd' x y xy
          · have hbk := fun hk => Finset.disjoint_left.mp (hsep a (iv a ha) b (iv b hb) e) hak hk
            rw [independent b hbk x y xy]
            exact signed_same _ _
        · refine ⟨if isNot g.op then false else true, fun x y xy => ?_⟩
          rw [ev, ev, if_pos rfl, if_pos rfl]
          exact eval_signed g ho true _ _ (fun b hb => by
            rw [independent b (fun hk => hit ⟨b, hb, hk⟩) x y xy]
            exact signed_same _ _)
      · obtain ⟨d, hd'⟩ := hctl w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hw⟩)) k
        exact ⟨d, fun x y xy => by simpa only [ev, if_neg e] using hd' x y xy⟩
    · have eq : ∀ w ∈ W, (L ++ [gateSupp L g]).getD w ∅ = L.getD w ∅ :=
        fun w hw => getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hw))
      have hf : front (L ++ [gateSupp L g]) W = front L W :=
        Finset.biUnion_congr rfl eq
      rw [hf] at s
      have hle : (front L W).card ≤ binaryCount gs + W.card := hc W
      obtain ⟨hsep, hctl⟩ := ih hok' W (show (front L W).card = binaryCount gs + W.card by omega)
      refine ⟨?_, ?_⟩
      · rw [show suppsFrom (gs ++ [g]) (inputSupps n) = L ++ [gateSupp L g] by
          simp only [L, suppsFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]]
        intro a ha b hb hab
        rw [eq a ha, eq b hb]
        exact hsep a ha b hb hab
      · intro w hw k
        have hne : w ≠ L.length := fun e => hW (e ▸ hw)
        obtain ⟨d, hd⟩ := hctl w hw k
        exact ⟨d, fun x y xy => by simpa only [ev, if_neg hne] using hd x y xy⟩

end PEqualNP.Outside.LMeta123881Scratch
