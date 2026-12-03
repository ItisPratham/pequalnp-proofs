import Partition

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.Represents

def combine (pol x y : Bool) : Bool := if pol then x && y else x || y

def dichotomy (gs : List Gate) (w : ℕ) : Prop :=
  ∃ A B : Finset (Fin 10), ∃ f g : (Fin 10 → Bool) → Bool, ∃ pol : Bool,
    A ∪ B = (stock gs 10).getD w ∅ ∧
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ dependsOn A f ∧ dependsOn B g ∧
    ∀ x, wireValue gs w x = combine pol (f x) (g x)

lemma flip_combine (b x y : Bool) :
    Bool.not (combine b x y) = combine (Bool.not b) (Bool.not x) (Bool.not y) := by
  cases b <;> cases x <;> cases y <;> decide

lemma saturated_dichotomy (gs : List Gate) (fit : ∀ g ∈ gs, Ok g)
    (normal : ∀ g ∈ gs, g.op = .not → g.inputs.length ≤ 1)
    (rank : 0 < binaryCount gs) (w : ℕ)
    (sat : ((stock gs 10).getD w ∅).card = binaryCount gs + 1) :
    dichotomy gs w := by
  induction gs using List.reverseRecOn generalizing w with
  | nil => simp [binaryCount] at rank
  | append_singleton gs g ih =>
    let L := stock gs 10
    have gg := fit g (by simp)
    have fit' : ∀ a ∈ gs, Ok a := fun a ha => fit a (by simp [ha])
    have nor' : ∀ a ∈ gs, a.op = .not → a.inputs.length ≤ 1 :=
      fun a ha => normal a (by simp [ha])
    have hc : Cnt (binaryCount gs) L := by
      simpa only [stock, L, zero_add] using weighted_support gs fit' 0 (inputSupps 10) cnt_inputs
    have sw := stock_snoc (n:=10) gs g
    have rankAdd := rank_snoc gs g
    by_cases out : w = L.length
    · subst w
      have ps : (front (L ++ [gateSupp L g]) {L.length}).card =
          binaryCount gs + binaryCount [g] + ({L.length} : Finset ℕ).card := by
        simpa only [front, Finset.singleton_biUnion, Finset.card_singleton, rankAdd, sw, L] using sat
      have hp : predecessors L g {L.length} = g.inputs.toFinset := by simp [predecessors]
      have sp := (front_advance_weighted L g {L.length} _ hc gg.2 (by simp) ps).1
      rw [hp] at sp
      have same : (stock (gs ++ [g]) 10).getD L.length ∅ = front L g.inputs.toFinset := by
        rw [sw]
        have he := front_replace L g {L.length} (by simp)
        simpa only [L, front, Finset.singleton_biUnion, hp] using he
      have sbig : (front L g.inputs.toFinset).card =
          binaryCount gs + binaryCount [g] + 1 := by rwa [← same, ← rankAdd]
      have ev (x : Fin 10 → Bool) :
          wireValue (gs ++ [g]) L.length x =
            g.op.eval (g.inputs.map (fun a => wireValue gs a x)) := by
        rw [eval_snoc, if_pos rfl]
      cases hlist : g.inputs with
      | nil => simp [hlist, front] at sbig
      | cons a rest =>
        cases rest with
        | nil =>
          have rg : binaryCount [g] = 0 := by simp [binaryCount, hlist]
          have hbit : g.op = .and ∨ g.op = .or ∨ g.op = .not := by simpa [Ok] using gg.1
          have sa : (L.getD a ∅).card = binaryCount gs + 1 := by
            simpa only [hlist, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
              front, Finset.singleton_biUnion, rg, Nat.add_zero] using sbig
          have rp : 0 < binaryCount gs := by omega
          obtain ⟨A,B,f,h,pol,ab,ha,hb,sep,af,bh,out'⟩ := ih fit' nor' rp a sa
          have AB : A ∪ B = (stock (gs ++ [g]) 10).getD L.length ∅ := by
            rw [same, hlist]
            simpa [front, L] using ab
          rcases hbit with hop | hop | hop
          · exact ⟨A,B,f,h,pol,AB,ha,hb,sep,af,bh,fun x => by
              simpa [ev, hlist, hop, GateOp.eval] using out' x⟩
          · exact ⟨A,B,f,h,pol,AB,ha,hb,sep,af,bh,fun x => by
              simpa [ev, hlist, hop, GateOp.eval] using out' x⟩
          · refine ⟨A,B,(fun x => !f x),(fun x => !h x),!pol,AB,ha,hb,sep,
              (fun x y hn => congrArg Bool.not (af x y hn)),
              (fun x y hn => congrArg Bool.not (bh x y hn)), ?_⟩
            intro x
            rw [ev, hlist, hop]
            change Bool.not (wireValue gs a x) = _
            rw [out', flip_combine]
        | cons b tail =>
          have ht : tail = [] := by
            have hle := gg.2
            simpa [hlist] using hle
          subst tail
          have rg : binaryCount [g] = 1 := by simp [binaryCount, hlist]
          have hop : g.op = .and ∨ g.op = .or := by
            have allowed : g.op = .and ∨ g.op = .or ∨ g.op = .not := by simpa [Ok] using gg.1
            rcases allowed with ha | hb | hn
            · exact Or.inl ha
            · exact Or.inr hb
            · have hle := normal g (by simp) hn
              simp [hlist] at hle
          let A := L.getD a ∅
          let B := L.getD b ∅
          have u : front L g.inputs.toFinset = A ∪ B := by simp [front, A, B, hlist]
          have ac : A.card ≤ binaryCount gs + 1 := by simpa [A] using hc {a}
          have bc : B.card ≤ binaryCount gs + 1 := by simpa [B] using hc {b}
          have rankUnion : (A ∪ B).card = binaryCount gs + 2 := by
            rw [u, rg] at sbig
            omega
          have distinct : a ≠ b := by
            intro h
            subst b
            have hh : (A ∪ B).card = A.card := by simp [A, B]
            omega
          have na : A.Nonempty := by
            by_contra h
            have hA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
            simp [hA] at rankUnion
            omega
          have nb : B.Nonempty := by
            by_contra h
            have hB : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
            simp [hB] at rankUnion
            omega
          have sp' : (front L {a,b}).card = binaryCount gs + ({a,b} : Finset ℕ).card := by
            simpa [hlist] using sp
          have pairs := (weighted_full gs fit' {a,b} sp').1
          have disj : Disjoint A B := pairs a (by simp) b (by simp) distinct
          have ab := (same.trans u).symm
          let f := wireValue (n := 10) gs a
          let h := wireValue (n := 10) gs b
          have af : dependsOn A f := fun x y he => wire_agrees x y he
          have bh : dependsOn B h := fun x y he => wire_agrees x y he
          rcases hop with hop | hop
          · exact ⟨A,B,f,h,true,ab,na,nb,disj,af,bh,fun x => by simp [combine, ev, hlist, hop, GateOp.eval, f, h]⟩
          · exact ⟨A,B,f,h,false,ab,na,nb,disj,af,bh,fun x => by simp [combine, ev, hlist, hop, GateOp.eval, f, h]⟩
    · have same : (stock (gs ++ [g]) 10).getD w ∅ = L.getD w ∅ := by
        rw [sw, getD_snoc_ne _ _ _ _ out]
      have cw : (L.getD w ∅).card ≤ binaryCount gs + 1 := by simpa using hc {w}
      rw [same, rankAdd] at sat
      have sb : (L.getD w ∅).card = binaryCount gs + 1 := by omega
      obtain ⟨A,B,f,h,pol,ab,ha,hb,sep,af,bh,out'⟩ := ih fit' nor' (by omega) w sb
      exact ⟨A,B,f,h,pol,ab.trans same.symm,ha,hb,sep,af,bh,
        fun x => by rw [eval_snoc, if_neg out, out']⟩

end PEqualNP.Outside.LMeta123881Scratch
