import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_118129

open PEqualNP.CircuitLowerBounds

def readInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def gateCost (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 1

def budget (gs : List Gate) : ℕ := (gs.map gateCost).sum

lemma readInputs_length (g : Gate) (h : g.inputs.length ≤ 2) :
    (readInputs g).length ≤ gateCost g + 1 := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp_all [readInputs, gateCost, List.length_take]

lemma gateCost_le (g : Gate) : gateCost g ≤ 1 := by
  cases h : g.op <;> simp [gateCost, h]

lemma budget_le (gs : List Gate) : budget gs ≤ gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    have hg := gateCost_le g
    simp only [budget, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

lemma budget_lt (gs : List Gate) (g : Gate) (hg : g ∈ gs) (hn : g.op = .not) :
    budget gs < gs.length := by
  induction gs with
  | nil => simp at hg
  | cons a gs ih =>
    rcases List.mem_cons.mp hg with hga | hg
    · subst a
      have h := budget_le gs
      have hzero : gateCost g = 0 := by simp [gateCost, hn]
      simp only [budget, List.map_cons, List.sum_cons, List.length_cons] at *
      omega
    · have h := ih hg
      have ha := gateCost_le a
      simp only [budget, List.map_cons, List.sum_cons, List.length_cons] at *
      omega

lemma gateEval_eq (g : Gate) (x y : List Bool)
    (h : ∀ j ∈ readInputs g, x.getD j false = y.getD j false) :
    g.op.eval (g.inputs.map fun j => x.getD j false) =
      g.op.eval (g.inputs.map fun j => y.getD j false) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> try
    exact congrArg _ (List.map_congr_left h)
  case not =>
    cases inputs with
    | nil => rfl
    | cons j rest =>
      have hj := h j (by simp [readInputs])
      simpa [GateOp.eval] using congrArg Bool.not hj

def wires (gs : List Gate) (x : List Bool) : List Bool :=
  (⟨gs, 0⟩ : Circuit).wires x

lemma wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wires (gs ++ [g]) x =
      wires gs x ++ [g.op.eval (g.inputs.map fun j => (wires gs x).getD j false)] := by
  simp [wires, Circuit.wires, List.foldl_append]

lemma wires_length (gs : List Gate) (x : List Bool) :
    (wires gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires, Circuit.wires]
  | append_singleton gs g ih => simp [wires_snoc, ih, Nat.add_assoc]

lemma getD_snoc_eq (x : List Bool) (b : Bool) (j : ℕ) (h : j = x.length) :
    (x ++ [b]).getD j false = b := by
  subst j
  simp

lemma getD_snoc_ne (x : List Bool) (b : Bool) (j : ℕ) (h : j ≠ x.length) :
    (x ++ [b]).getD j false = x.getD j false := by
  by_cases hj : j < x.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

lemma jointSupport (n : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.inputs.length ≤ 2) (W : Finset ℕ) :
    ∃ S : Finset ℕ, S.card ≤ budget gs + W.card ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ S, x.getD i false = y.getD i false) →
        ∀ j ∈ W, (wires gs x).getD j false = (wires gs y).getD j false := by
  induction gs using List.reverseRecOn generalizing W with
  | nil =>
    refine ⟨W, by simp [budget], ?_⟩
    intro x y _ _ h j hj
    exact h j hj
  | append_singleton gs g ih =>
    let k := n + gs.length
    have hprefix : ∀ a ∈ gs, a.inputs.length ≤ 2 :=
      fun a ha => hgs a (List.mem_append_left _ ha)
    have hbudget : budget (gs ++ [g]) = budget gs + gateCost g := by simp [budget]
    by_cases hk : k ∈ W
    · let W' := W.erase k ∪ (readInputs g).toFinset
      have hW' : W'.card ≤ W.card + gateCost g := by
        have har := readInputs_length g (hgs g (by simp))
        have hc := (readInputs g).toFinset_card_le
        have hpos := Finset.card_pos.mpr ⟨k, hk⟩
        have hu := Finset.card_union_le (W.erase k) (readInputs g).toFinset
        rw [Finset.card_erase_of_mem hk] at hu
        change W'.card ≤ _ at hu
        omega
      obtain ⟨S, hS, hEval⟩ := ih hprefix W'
      refine ⟨S, by omega, ?_⟩
      intro x y hx hy hs j hj
      have hxk : (wires gs x).length = k := by simp [wires_length, hx, k]
      have hyk : (wires gs y).length = k := by simp [wires_length, hy, k]
      rw [wires_snoc, wires_snoc]
      by_cases h : j = k
      · subst j
        have he := gateEval_eq g (wires gs x) (wires gs y)
          (fun i hi => hEval x y hx hy hs i (Finset.mem_union_right _ (List.mem_toFinset.mpr hi)))
        rw [getD_snoc_eq _ _ _ hxk.symm, getD_snoc_eq _ _ _ hyk.symm]
        exact he
      · rw [getD_snoc_ne _ _ _ (by rwa [hxk]), getD_snoc_ne _ _ _ (by rwa [hyk])]
        exact hEval x y hx hy hs j (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hj⟩))
    · obtain ⟨S, hS, hEval⟩ := ih hprefix W
      refine ⟨S, by omega, ?_⟩
      intro x y hx hy hs j hj
      have h : j ≠ k := fun he => hk (he ▸ hj)
      rw [wires_snoc, wires_snoc, getD_snoc_ne _ _ _ (by simpa [wires_length, hx, k]),
        getD_snoc_ne _ _ _ (by simpa [wires_length, hy, k])]
      exact hEval x y hx hy hs j hj

def edges : List ℕ :=
  [0, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7]

def graph (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edges.length / 2,
    (List.ofFn x).getD (edges.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2 * i + 1) 0) false = true)

def partner (i : Fin 8) : Fin 8 := if i.val < 4 then 5 else 0

def before (i : Fin 8) (j : Fin 8) : Bool := decide (j = partner i)

def after (i : Fin 8) (j : Fin 8) : Bool := decide (j = partner i ∨ j = i)

lemma getD_ofFn {n : ℕ} (f : Fin n → Bool) (j : ℕ) (hj : j < n) :
    (List.ofFn f).getD j false = f ⟨j, hj⟩ := by
  simp [List.getD_eq_getElem?_getD, hj]

lemma inputs_agree (i : Fin 8) (j : ℕ) (h : j ≠ i.val) :
    (List.ofFn (before i)).getD j false = (List.ofFn (after i)).getD j false := by
  by_cases hj : j < 8
  · have hne : (⟨j, hj⟩ : Fin 8) ≠ i := fun he => h (congrArg Fin.val he)
    rw [getD_ofFn _ _ hj, getD_ofFn _ _ hj]
    simp [before, after, hne]
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hj),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hj)]

lemma budget_lower (gs : List Gate) (o : ℕ) (hgs : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (he : ∀ x : Fin 8 → Bool, (⟨gs, o⟩ : Circuit).eval (List.ofFn x) = graph x) :
    8 ≤ budget gs + 1 := by
  obtain ⟨S, hS, hagree⟩ := jointSupport 8 gs hgs {o}
  have hchange : ∀ i : Fin 8, graph (before i) ≠ graph (after i) := by decide +kernel
  have hsub : Finset.range 8 ⊆ S := by
    intro i hi
    have hi8 := Finset.mem_range.mp hi
    by_contra hn
    apply hchange ⟨i, hi8⟩
    rw [← he, ← he]
    exact hagree _ _ (by simp) (by simp)
      (fun j hj => inputs_agree ⟨i, hi8⟩ j (fun h => by
        have hji : j = i := h
        exact hn (hji ▸ hj))) o (by simp)
  have hc := Finset.card_le_card hsub
  simp at hc hS
  omega

def witness : List Gate :=
  [⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 9]⟩,
   ⟨.or, [5, 6]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [10, 12]⟩,
   ⟨.and, [0, 4]⟩, ⟨.or, [13, 14]⟩]

lemma witness_ops :
    ∀ g ∈ witness, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma witness_eval : ∀ x : Fin 8 → Bool, (⟨witness, 15⟩ : Circuit).eval (List.ofFn x) = graph x := by
  decide +kernel

lemma solve (gates : List Gate) (o : ℕ)
    (h : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (he : ∀ x : Fin 8 → Bool, (⟨gates, o⟩ : Circuit).eval (List.ofFn x) = graph x) :
    ∃ (gates' : List Gate) (o' : ℕ),
      (∀ g ∈ gates', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gates'.length ≤ gates.length ∧
      ∀ x : Fin 8 → Bool, (⟨gates', o'⟩ : Circuit).eval (List.ofFn x) = graph x := by
  by_cases hl : 8 ≤ gates.length
  · exact ⟨witness, 15, witness_ops, hl, witness_eval⟩
  · refine ⟨gates, o, ?_, le_rfl, he⟩
    have hb := budget_lower gates o (fun g hg => (h g hg).2) he
    intro g hg
    obtain ⟨hop, har⟩ := h g hg
    refine ⟨?_, har⟩
    rcases hop with ha | ho | hn
    · exact Or.inl ha
    · exact Or.inr ho
    · have hlt := budget_lt gates g hg hn
      omega

end PEqualNP.Outside.L_meta_118129

theorem PEqualNP.Outside.L_meta_118129 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o h _ he
  exact PEqualNP.Outside.L_meta_118129.solve gates o h he
