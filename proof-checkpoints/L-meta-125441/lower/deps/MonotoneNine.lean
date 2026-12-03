import Mathlib
import FactorLower

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.LowMergeProof PEqualNP.Represents

lemma projection_mono (C : Circuit) (mono : IsMonotoneCircuit C) :
    projectedMono ((suppsFrom C.gates (inputSupps 10)).getD C.output ∅)
      (fun p => C.eval (List.ofFn (cellInput p))) := by
  classical
  intro p q h hp
  let S := (suppsFrom C.gates (inputSupps 10)).getD C.output ∅
  let z : Fin 10 → Bool := fun k => if k ∈ S then cellInput p k else false
  have same : C.eval (List.ofFn (cellInput p)) = C.eval (List.ofFn z) :=
    (agree_wiresFrom (cellInput p) z C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (fun k hk => by
        change k ∈ S at hk
        simp [z, hk])
  change C.eval (List.ofFn (cellInput p)) = true at hp
  rw [same] at hp
  have le : LeL (List.ofFn z) (List.ofFn (cellInput q)) := by
    intro k hk
    by_cases kb : k < 10
    · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using kb), List.getElem_ofFn] at hk
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using kb), List.getElem_ofFn]
      by_cases ks : (⟨k,kb⟩ : Fin 10) ∈ S
      · exact h _ ks (by simpa [z, ks] using hk)
      · simp [z, ks] at hk
    · simp [kb] at hk
  exact wires_mono C mono _ _ (by simp) le C.output hp

lemma splitLast {α : Type} (l : List α) (hn : l ≠ []) :
    ∃ p a, l = p ++ [a] := by
  induction l using List.reverseRecOn with
  | nil => exact (hn rfl).elim
  | append_singleton p a _ => exact ⟨p, a, rfl⟩

theorem monotone_lower_nine (C : Circuit) (fit : FanInTwo C) (mono : IsMonotoneCircuit C)
    (ev : Represents supportTarget C) : 9 ≤ C.size := by
  by_contra hsmall
  have hn : C.gates ≠ [] := by
    intro he
    have h8 := lower_eight C fit ev
    have hz : C.size = 0 := by simp [Circuit.size, he]
    omega
  obtain ⟨gs, g, he⟩ := splitLast C.gates hn
  let L := suppsFrom gs (inputSupps 10)
  have hg : Ok g := fit g (by simp [he])
  have hgs : ∀ g' ∈ gs, Ok g' := fun g' hg' => fit g' (by simp [he, hg'])
  have hmono : IsMonotoneCircuit ⟨gs, 0⟩ := fun g' hg' => mono g' (by simp [he, hg'])
  have h8 : gs.length ≤ 7 := by
    have hlen : C.size = gs.length + 1 := by simp [Circuit.size, he]
    omega
  have hS := mono_support_count C mono ev
  have hc : Cnt gs.length L := by
    simpa only [L, zero_add] using cnt_suppsFrom gs 0 (inputSupps 10) hgs cnt_inputs
  have hcnt := cnt_step _ _ _ hg.2 hc {C.output}
  change (front (L ++ [gateSupp L g]) {C.output}).card ≤ _ at hcnt
  have hfull : (front (L ++ [gateSupp L g]) {C.output}).card = gs.length + 1 + 1 := by
    have h9 : 9 ≤ (front (L ++ [gateSupp L g]) {C.output}).card := by
      simpa only [he, suppsFrom, List.foldl_append, List.foldl_cons, List.foldl_nil,
        front, L, Finset.singleton_biUnion] using hS
    simp only [Finset.card_singleton] at hcnt
    omega
  obtain ⟨hout, hp, htwo, _⟩ := front_full_step L g {C.output} gs.length hc hg.2
    (by simpa only [Finset.card_singleton] using hfull)
  have ho : L.length = C.output := Finset.mem_singleton.mp hout
  have hlen : g.inputs.length = 2 := by
    have hlow := List.toFinset_card_le g.inputs
    have hhi := hg.2
    omega
  obtain ⟨a, b, hab⟩ : ∃ a b, g.inputs = [a, b] := by
    rcases hi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp_all
  have distinct : a ≠ b := by
    intro h
    simp [hab, h] at htwo
  have hfront : predecessors L g {C.output} = {a, b} := by
    simp [predecessors, ho, hab]
  rw [hfront] at hp
  have separatedInputs := (front_full gs hgs {a, b} hp).1
  have disj := separatedInputs a (by simp) b (by simp) distinct
  let f (p : Cell) := Circuit.eval ⟨gs,a⟩ (List.ofFn (cellInput p))
  let e (p : Cell) := Circuit.eval ⟨gs,b⟩ (List.ofFn (cellInput p))
  have mf : projectedMono (L.getD a ∅) f := projection_mono ⟨gs, a⟩ hmono
  have me : projectedMono (L.getD b ∅) e := projection_mono ⟨gs, b⟩ hmono
  have result (p : Cell) : g.op.eval [f p, e p] = cellTarget p := by
    have hh := ev p.1 p.2
    rw [oneEach_eq] at hh
    change (PEqualNP.MetaComplexity.Helpers.wiresFrom C.gates
      (List.ofFn (cellInput p))).getD C.output false = cellTarget p at hh
    let w := PEqualNP.MetaComplexity.Helpers.wiresFrom gs (List.ofFn (cellInput p))
    have hw : L.length = w.length :=
      (agree_wiresFrom (cellInput p) (cellInput p) gs _ _ _
        (agree_inputs _ _)).1
    have hshape : (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).getD
        C.output false = cellTarget p := by
      rw [he, wiresFrom_append] at hh
      exact hh
    rw [← ho, hw, getD_snoc_eq, hab] at hshape
    exact hshape
  have tooLarge : 9 ≤ (L.getD a ∅).card ∨ 9 ≤ (L.getD b ∅).card := by
    rcases mono g (by simp [he]) with ha | hb
    · exact and_factor_large disj mf me (fun p => by simpa [ha, GateOp.eval] using result p)
    · exact or_factor_large disj mf me (fun p => by simpa [hb, GateOp.eval] using result p)
  have ha := hc {a}
  have hb := hc {b}
  simp only [Finset.singleton_biUnion, Finset.card_singleton] at ha hb
  omega

end PEqualNP.Outside.LMeta123881Scratch
