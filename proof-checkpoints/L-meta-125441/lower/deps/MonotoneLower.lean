import Mathlib
import Shape
import SupportLower
import PEqualNP.MetaComplexity.Helpers.LowMergeWires

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.LowMergeProof PEqualNP.Represents

def effective (g : Gate) : Gate :=
  match g.op with
  | .not => ⟨.not, g.inputs.take 1⟩
  | _ => g

lemma effective_isOk (g : Gate) (h : Ok g) : Ok (effective g) := by
  obtain ⟨op, ins⟩ := g
  cases op <;> simp only [effective] <;> try exact h
  exact ⟨h.1, (List.length_take_le _ _).trans (by decide)⟩

lemma effective_value (g : Gate) (f : ℕ → Bool) :
    (effective g).op.eval ((effective g).inputs.map f) = g.op.eval (g.inputs.map f) := by
  obtain ⟨op, ins⟩ := g
  cases op <;> try rfl
  cases ins <;> rfl

lemma effective_wires (gs : List Gate) (w : List Bool) :
    PEqualNP.MetaComplexity.Helpers.wiresFrom (gs.map effective) w =
    PEqualNP.MetaComplexity.Helpers.wiresFrom gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, PEqualNP.MetaComplexity.Helpers.wiresFrom, List.foldl_cons]
    rw [effective_value]
    exact ih _

lemma effective_no_not (g : Gate) (h : Ok g) (hfull : (effective g).inputs.length = 2) :
    (effective g).op = .and ∨ (effective g).op = .or := by
  obtain ⟨op, ins⟩ := g
  have hop : op = GateOp.and ∨ op = .or ∨ op = .not := by simpa [Ok] using h.1
  rcases hop with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · change (ins.take 1).length = 2 at hfull
    have := List.length_take_le 1 ins
    omega

set_option maxRecDepth 2500 in
set_option maxHeartbeats 400000 in
lemma mono_need : ∀ a : Fin 9, ∃ i j i' j' : Fin 5,
    supportTarget i j = true ∧ supportTarget i' j' = false ∧
      ∀ k : Fin 10, k ≠ a.castSucc → (active i j k = true → active i' j' k = true) := by
  decide +kernel

lemma mono_support_count (C : Circuit) (hmono : IsMonotoneCircuit C)
    (computes : Represents supportTarget C) :
    9 ≤ ((suppsFrom C.gates (inputSupps 10)).getD C.output ∅).card := by
  classical
  let S := (suppsFrom C.gates (inputSupps 10)).getD C.output ∅
  let emb : Fin 9 ↪ Fin 10 := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have subset : (Finset.univ : Finset (Fin 9)).map emb ⊆ S := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
    change b.castSucc ∈ S
    by_contra hn
    obtain ⟨i, j, i', j', hpos, hneg, hsep⟩ := mono_need b
    let q : Fin 10 → Bool := fun k => if k ∈ S then active i j k else false
    have hsame : C.eval (List.ofFn (active i j)) = C.eval (List.ofFn q) :=
      (agree_wiresFrom (active i j) q C.gates _ _ _
        (agree_inputs _ _)).2.2 C.output (fun k hk => by
          change k ∈ S at hk
          simp [q, hk])
    have hle : ∀ k : Fin 10, q k = true → active i' j' k = true := by
      intro k hk
      by_cases hks : k ∈ S
      · apply hsep k (fun e => hn (e ▸ hks))
        simpa [q, hks] using hk
      · simp [q, hks] at hk
    have hleList : LeL (List.ofFn q) (List.ofFn (active i' j')) := by
      intro k hk
      by_cases hkn : k < 10
      · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hkn),
          List.getElem_ofFn] at hk
        rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hkn),
          List.getElem_ofFn]
        exact hle ⟨k,hkn⟩ hk
      · simp [hkn] at hk
    have hp : C.eval (List.ofFn q) = true := by rw [← hsame, ← oneEach_eq, computes, hpos]
    have htrue := wires_mono C hmono _ _ (by simp) hleList C.output hp
    change C.eval (List.ofFn (active i' j')) = true at htrue
    rw [← oneEach_eq, computes, hneg] at htrue
    contradiction
  change 9 ≤ S.card
  simpa using Finset.card_le_card subset

theorem lower_eight (C : Circuit) (ok : FanInTwo C)
    (computes : Represents supportTarget C) : 8 ≤ C.size := by
  let D : Circuit := ⟨C.gates.map effective, C.output⟩
  have hsz : D.size = C.size := List.length_map effective
  have hfit : FanInTwo D := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact effective_isOk g' (ok g' hg')
  have hev : Represents supportTarget D := by
    intro i j
    change (PEqualNP.MetaComplexity.Helpers.wiresFrom _ _).getD C.output false = _
    rw [effective_wires]
    exact computes i j
  by_contra hlt
  have h7 : D.size = 7 := by
    have := support_lower D hfit hev
    omega
  let S := (suppsFrom D.gates (inputSupps 10)).getD D.output ∅
  have hs8 : 8 ≤ S.card := support_at_least_eight S (by
    intro i j i' j' agree
    rw [← hev i j, ← hev i' j', oneEach_eq, oneEach_eq]
    exact (agree_wiresFrom (active i j) (active i' j') D.gates _ _ _
      (agree_inputs _ _)).2.2 D.output agree)
  have hsle := cnt_suppsFrom D.gates 0 (inputSupps 10) hfit cnt_inputs {D.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hsle
  change S.card ≤ D.size + 1 at hsle
  have hsat : (front (suppsFrom D.gates (inputSupps 10)) {D.output}).card =
      D.gates.length + ({D.output} : Finset ℕ).card := by
    simp only [front, Finset.singleton_biUnion, Finset.card_singleton]
    change S.card = D.size + 1
    omega
  have hfull := (front_full D.gates hfit {D.output} hsat).2
  have hm : IsMonotoneCircuit D := by
    intro g hg
    obtain ⟨g', hg', he⟩ := List.mem_map.mp hg
    exact he ▸ effective_no_not g' (ok g' hg') (he.symm ▸ hfull g hg)
  have h9 : 9 ≤ S.card := mono_support_count D hm hev
  omega

end PEqualNP.Outside.LMeta123881Scratch
