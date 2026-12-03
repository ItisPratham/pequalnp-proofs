import StrictLower

/-! Lower bound `10 + #NOT ≤ size` for table 15088035712 (6x6, 12 wires).
Ported from L-meta-123881 / L-meta-124005: normalize NOTs to unary, count binary gates,
a saturated count forces unateness, unateness forces the ten wires `F = {1,…,10}`,
and no two-way split of `F` represents the table. -/

namespace PEqualNP.Outside.LMeta125441Scratch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.Represents
open PEqualNP.Outside.LMeta123881Scratch

def tgt (i j : Fin 6) : Bool := Nat.testBit 15088035712 (6 * i.val + j.val)

def act (i j : Fin 6) : Fin (6 + 6) → Bool :=
  Fin.addCases (fun a => decide (a = i)) (fun b => decide (b = j))

lemma oneEach_act (i j : Fin 6) : oneEach i j = List.ofFn (act i j) := by
  rw [List.ofFn_add]
  rfl

abbrev Cell6 := Fin 6 × Fin 6

def cin (p : Cell6) (k : Fin 12) : Bool := k.val == p.1.val || k.val == p.2.val + 6

lemma act_eq (i j : Fin 6) (k : Fin (6 + 6)) : act i j k = cin (i, j) k := by
  induction k using Fin.addCases with
  | left a =>
    simp only [act, Fin.addCases_left, cin, Fin.val_castAdd]
    have := a.isLt
    by_cases h : a = i
    · subst h
      simp
    · have h' : a.val ≠ i.val := fun e => h (Fin.ext e)
      simp [h, h'] <;> omega
  | right b =>
    simp only [act, Fin.addCases_right, cin, Fin.val_natAdd]
    have := b.isLt
    by_cases h : b = j
    · subst h
      simp [Nat.add_comm]
    · have h' : b.val ≠ j.val := fun e => h (Fin.ext e)
      simp [h, h'] <;> omega

lemma oneEach_cin (i j : Fin 6) : oneEach i j = List.ofFn (cin (i, j)) := by
  rw [oneEach_act]
  congr 1
  funext k
  exact act_eq i j k

def ctgt (p : Cell6) : Bool := tgt p.1 p.2

lemma row_distinct6 : ∀ i i' : Fin 6, i ≠ i' → ∃ j : Fin 6, tgt i j ≠ tgt i' j := by
  decide +kernel

lemma col_distinct6 : ∀ j j' : Fin 6, j ≠ j' → ∃ i : Fin 6, tgt i j ≠ tgt i j' := by
  decide +kernel

lemma support_ten (S : Finset (Fin (6 + 6)))
    (h : ∀ i j i' j' : Fin 6, (∀ k ∈ S, act i j k = act i' j' k) → tgt i j = tgt i' j') :
    10 ≤ S.card := by
  classical
  let rows := Finset.univ.filter (fun i : Fin 6 => i.castAdd 6 ∉ S)
  let cols := Finset.univ.filter (fun j : Fin 6 => j.natAdd 6 ∉ S)
  have hrows : rows.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi i' hi'
    by_contra hne
    obtain ⟨j, hj⟩ := row_distinct6 i i' hne
    apply hj (h i j i' j ?_)
    intro k hk
    induction k using Fin.addCases with
    | left a =>
      have h₁ : a ≠ i := fun eq => (Finset.mem_filter.mp hi).2 (eq ▸ hk)
      have h₂ : a ≠ i' := fun eq => (Finset.mem_filter.mp hi').2 (eq ▸ hk)
      simp [act, h₁, h₂]
    | right b => simp only [act, Fin.addCases_right])
  have hcols : cols.card ≤ 1 := Finset.card_le_one.mpr (by
    intro j hj j' hj'
    by_contra hne
    obtain ⟨i, hi⟩ := col_distinct6 j j' hne
    apply hi (h i j i j' ?_)
    intro k hk
    induction k using Fin.addCases with
    | left a => simp [act]
    | right b =>
      have h₁ : b ≠ j := fun eq => (Finset.mem_filter.mp hj).2 (eq ▸ hk)
      have h₂ : b ≠ j' := fun eq => (Finset.mem_filter.mp hj').2 (eq ▸ hk)
      simp only [act, Fin.addCases_right, h₁, h₂, decide_false])
  have hsub : Sᶜ ⊆ rows.map (Fin.castAddEmb 6) ∪ cols.map (Fin.natAddEmb 6) := by
    intro k hk
    induction k using Fin.addCases with
    | left a =>
      apply Finset.mem_union_left
      exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩, rfl⟩
    | right b =>
      apply Finset.mem_union_right
      exact Finset.mem_map.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩, rfl⟩
  have hbound : Sᶜ.card ≤ 2 := by
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ rows.card + cols.card := by
        simpa using (Finset.card_union_le (rows.map (Fin.castAddEmb 6))
          (cols.map (Fin.natAddEmb 6)))
      _ ≤ 2 := by omega
  rw [Finset.card_compl] at hbound
  simp only [Fintype.card_fin] at hbound
  omega

/-! Generic-`n` versions of the 123881 helpers that were stated for ten wires. -/

def dependsOnN {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem wire_agreesN {n : ℕ} {gs : List Gate} {w : ℕ} (x y : Fin n → Bool)
    (h : ∀ i ∈ (stock gs n).getD w ∅, x i = y i) :
    wireValue gs w x = wireValue gs w y :=
  (agree_wiresFrom x y gs _ _ _ (agree_inputs _ _)).2.2 w h

def dichotomyN (n : ℕ) (gs : List Gate) (w : ℕ) : Prop :=
  ∃ A B : Finset (Fin n), ∃ f g : (Fin n → Bool) → Bool, ∃ pol : Bool,
    A ∪ B = (stock gs n).getD w ∅ ∧
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ dependsOnN A f ∧ dependsOnN B g ∧
    ∀ x, wireValue gs w x = combine pol (f x) (g x)

lemma saturated_dichotomyN {n : ℕ} (gs : List Gate) (fit : ∀ g ∈ gs, Ok g)
    (normal : ∀ g ∈ gs, g.op = .not → g.inputs.length ≤ 1)
    (rank : 0 < binaryCount gs) (w : ℕ)
    (sat : ((stock gs n).getD w ∅).card = binaryCount gs + 1) :
    dichotomyN n gs w := by
  induction gs using List.reverseRecOn generalizing w with
  | nil => simp [binaryCount] at rank
  | append_singleton gs g ih =>
    let L := stock gs n
    have gg := fit g (by simp)
    have fit' : ∀ a ∈ gs, Ok a := fun a ha => fit a (by simp [ha])
    have nor' : ∀ a ∈ gs, a.op = .not → a.inputs.length ≤ 1 :=
      fun a ha => normal a (by simp [ha])
    have hc : Cnt (binaryCount gs) L := by
      simpa only [stock, L, zero_add] using weighted_support gs fit' 0 (inputSupps n) cnt_inputs
    have sw := stock_snoc (n:=n) gs g
    have rankAdd := rank_snoc gs g
    by_cases out : w = L.length
    · subst w
      have ps : (front (L ++ [gateSupp L g]) {L.length}).card =
          binaryCount gs + binaryCount [g] + ({L.length} : Finset ℕ).card := by
        simpa only [front, Finset.singleton_biUnion, Finset.card_singleton, rankAdd, sw, L] using sat
      have hp : predecessors L g {L.length} = g.inputs.toFinset := by simp [predecessors]
      have sp := (front_advance_weighted L g {L.length} _ hc gg.2 (by simp) ps).1
      rw [hp] at sp
      have same : (stock (gs ++ [g]) n).getD L.length ∅ = front L g.inputs.toFinset := by
        rw [sw]
        have he := front_replace L g {L.length} (by simp)
        simpa only [L, front, Finset.singleton_biUnion, hp] using he
      have sbig : (front L g.inputs.toFinset).card =
          binaryCount gs + binaryCount [g] + 1 := by rwa [← same, ← rankAdd]
      have ev (x : Fin n → Bool) :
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
          have AB : A ∪ B = (stock (gs ++ [g]) n).getD L.length ∅ := by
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
          let f := wireValue (n := n) gs a
          let h := wireValue (n := n) gs b
          have af : dependsOnN A f := fun x y he => wire_agreesN x y he
          have bh : dependsOnN B h := fun x y he => wire_agreesN x y he
          rcases hop with hop | hop
          · exact ⟨A,B,f,h,true,ab,na,nb,disj,af,bh,fun x => by simp [combine, ev, hlist, hop, GateOp.eval, f, h]⟩
          · exact ⟨A,B,f,h,false,ab,na,nb,disj,af,bh,fun x => by simp [combine, ev, hlist, hop, GateOp.eval, f, h]⟩
    · have same : (stock (gs ++ [g]) n).getD w ∅ = L.getD w ∅ := by
        rw [sw, getD_snoc_ne _ _ _ _ out]
      have cw : (L.getD w ∅).card ≤ binaryCount gs + 1 := by simpa using hc {w}
      rw [same, rankAdd] at sat
      have sb : (L.getD w ∅).card = binaryCount gs + 1 := by omega
      obtain ⟨A,B,f,h,pol,ab,ha,hb,sep,af,bh,out'⟩ := ih fit' nor' (by omega) w sb
      exact ⟨A,B,f,h,pol,ab.trans same.symm,ha,hb,sep,af,bh,
        fun x => by rw [eval_snoc, if_neg out, out']⟩

/-! Table-specific facts. -/

def meaning (i : Fin 10) : Fin 12 := ⟨i.val + 1, by omega⟩

def usedF : Finset (Fin 12) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

lemma usedF_range (k : Fin 12) : k ∈ usedF ↔ ∃ j, meaning j = k := by
  revert k
  decide +kernel

lemma usedF_card : usedF.card = 10 := by decide

def repair6 (a : Fin 12) (q : Cell6) : Fin 12 → Bool :=
  fun i => if i = a then true else cin q i

instance (i : Fin 12) (a b : Fin 12 → Bool) : Decidable (increases i a b) := by
  unfold increases
  infer_instance

def pairOpp (i j : Fin 12) (p q r s : Cell6) : Prop :=
  increases j (cin p) (repair6 i q) ∧
  increases j (cin r) (repair6 i s) ∧
  ctgt p = true ∧ ctgt q = false ∧ ctgt r = false ∧ ctgt s = true

instance (i j : Fin 12) (p q r s : Cell6) : Decidable (pairOpp i j p q r s) := by
  unfold pairOpp
  infer_instance

lemma useful_conflict6 (i : Fin 10) :
    ∃ j p q r s, pairOpp (meaning i) j p q r s := by
  let other : Fin 10 → Fin 12 := ![4, 3, 2, 1, 2, 8, 8, 6, 6, 6]
  let p : Fin 10 → Cell6 := ![(1,2), (2,1), (3,2), (4,0), (5,2), (4,0), (2,1), (1,2), (1,3), (1,4)]
  let q : Fin 10 → Cell6 := ![(4,2), (3,1), (2,2), (1,0), (2,2), (4,2), (2,2), (1,0), (1,0), (1,0)]
  let r : Fin 10 → Cell6 := ![(1,0), (2,2), (3,1), (4,2), (5,4), (1,0), (3,1), (4,2), (4,3), (4,4)]
  let s : Fin 10 → Cell6 := ![(4,0), (3,2), (2,1), (1,2), (2,4), (1,2), (3,2), (4,0), (4,0), (4,0)]
  refine ⟨other i, p i, q i, r i, s i, ?_⟩
  revert i
  decide +kernel

theorem wire_on_cell6 {C : Circuit} (ev : Represents tgt C) (p : Cell6) :
    wireValue C.gates C.output (cin p) = ctgt p := by
  have hx := ev p.1 p.2
  rw [oneEach_cin] at hx
  exact hx

theorem useful_of_controlled6 (C : Circuit) (ev : Represents tgt C)
    (hu : ∀ k : Fin 12, controlled (wireValue C.gates C.output) k) :
    usedF ⊆ (stock C.gates 12).getD C.output ∅ := by
  intro k hk
  obtain ⟨i, rfl⟩ := (usedF_range k).mp hk
  by_contra hh
  obtain ⟨j, p, q, r, s, v₁, v₂, hp, hq, hr, hs⟩ := useful_conflict6 i
  obtain ⟨d, hd⟩ := hu j
  have corrected (t : Cell6) :
      wireValue C.gates C.output (repair6 (meaning i) t) = ctgt t :=
    (wire_agreesN (repair6 (meaning i) t) (cin t) (fun k hk' =>
      by simp [repair6, show k ≠ meaning i from fun e => hh (e ▸ hk')])).trans (wire_on_cell6 ev t)
  cases d
  · have e := hd _ _ v₂
    rw [wire_on_cell6 ev r, corrected s, hr, hs] at e
    simp [signedLe] at e
  · have e := hd _ _ v₁
    rw [wire_on_cell6 ev p, corrected q, hp, hq] at e
    simp [signedLe] at e

def sample6 (p : Cell6) (k : Fin 12) : Bool :=
  if k ∈ usedF then cin p k else false

theorem eval_sample6 {C : Circuit} (ev : Represents tgt C) (p : Cell6)
    (hs : (stock C.gates 12).getD C.output ∅ ⊆ usedF) :
    wireValue C.gates C.output (sample6 p) = ctgt p :=
  (wire_agreesN (sample6 p) (cin p) (fun k hk => by simp [sample6, hs hk])).trans
    (wire_on_cell6 ev p)

def cellOf6 (i : Nat) : Cell6 := (Fin.ofNat 6 (i / 6), Fin.ofNat 6 (i % 6))

def tgtN (c : Nat) : Bool := Nat.testBit 15088035712 c

def cinN (c k : Nat) : Bool := k == c / 6 || k == c % 6 + 6

lemma ctgt_cellOf (c : Nat) (hc : c < 36) : ctgt (cellOf6 c) = tgtN c := by
  simp only [ctgt, tgt, cellOf6, tgtN, Fin.val_ofNat]
  congr 1
  rw [Nat.mod_eq_of_lt (by omega : c / 6 < 6), Nat.mod_mod]
  omega

lemma cin_cellOf (c : Nat) (hc : c < 36) (k : Fin 12) : cin (cellOf6 c) k = cinN c k.val := by
  simp only [cin, cellOf6, cinN, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : c / 6 < 6), Nat.mod_mod]

def orCerts : List Nat := [9119, 9469, 10451, 10766, 11783, 12063, 13115, 13360, 16898, 17353,
  26011, 26606, 31133, 32148, 32462, 33337, 40242, 41257]

def andCerts : List Nat := [1561, 1771, 1573, 2203, 1579, 2419, 2900, 3320, 14516, 14551,
  14517, 14587, 14518, 14623, 18445, 18620, 37860, 38455]

/-- `cert = 1296 p + 36 q + r` refutes `pol`-combination over the split `m` (bit `i` set iff
wire `i+1` is on the `A` side): `p` is wrong-valued, `q` agrees with `p` on `A`, `r` on `B`. -/
def certOK (m : Nat) (pol : Bool) (cert : Nat) : Bool :=
  let p := cert / 1296
  let q := cert / 36 % 36
  let r := cert % 36
  decide (p < 36) && decide (q < 36) && decide (r < 36) &&
  tgtN p == !pol && tgtN q == pol && tgtN r == pol &&
  (List.range 10).all (fun i => if m.testBit i then cinN p (i+1) == cinN q (i+1)
    else cinN p (i+1) == cinN r (i+1))

def checkMark (m : Nat) (pol : Bool) : Bool :=
  (if pol then andCerts else orCerts).any (certOK m pol)

lemma all_marks_ok :
    (List.range 1022).all (fun m => checkMark (m+1) true && checkMark (m+1) false) = true := by
  decide +kernel

def markIndex (m : Fin 10 → Bool) : Nat :=
  (m 0).toNat + 2 * (m 1).toNat + 4 * (m 2).toNat + 8 * (m 3).toNat + 16 * (m 4).toNat +
  32 * (m 5).toNat + 64 * (m 6).toNat + 128 * (m 7).toNat + 256 * (m 8).toNat +
  512 * (m 9).toNat

set_option maxRecDepth 100000 in
lemma bits_of_index : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, ∀ i : Fin 10,
    (markIndex ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]).testBit i.val =
      ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] i := by
  decide +kernel

lemma markIndex_bit (mark : Fin 10 → Bool) (i : Fin 10) :
    (markIndex mark).testBit i.val = mark i := by
  have e : mark = ![mark 0, mark 1, mark 2, mark 3, mark 4, mark 5, mark 6, mark 7,
      mark 8, mark 9] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact bits_of_index _ _ _ _ _ _ _ _ _ _ i

lemma markIndex_range (mark : Fin 10 → Bool) (t : ∃ i, mark i = true)
    (u : ∃ i, mark i = false) : 1 ≤ markIndex mark ∧ markIndex mark ≤ 1022 := by
  obtain ⟨i, hi⟩ := t
  obtain ⟨j, hj⟩ := u
  have bi := markIndex_bit mark i
  have bj := markIndex_bit mark j
  have le : markIndex mark ≤ 1023 := by
    simp only [markIndex]
    have hle := fun k => Bool.toNat_le (mark k)
    have := hle 0; have := hle 1; have := hle 2; have := hle 3; have := hle 4
    have := hle 5; have := hle 6; have := hle 7; have := hle 8; have := hle 9
    omega
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [show markIndex mark = 0 by omega, hi] at bi
    simp at bi
  · by_contra h
    have key : ∀ k : Fin 10, Nat.testBit 1023 k.val = true := by decide
    rw [show markIndex mark = 1023 by omega, hj, key j] at bj
    simp at bj

lemma obstruction_checked6 (mark : Fin 10 → Bool) (t : ∃ i, mark i = true)
    (u : ∃ i, mark i = false) (pol : Bool) :
    ∃ p q r : Cell6, ctgt p = !pol ∧ ctgt q = pol ∧ ctgt r = pol ∧
    (∀ i, mark i = true → cin p (meaning i) = cin q (meaning i)) ∧
    (∀ i, mark i = false → cin p (meaning i) = cin r (meaning i)) := by
  obtain ⟨lo, hi⟩ := markIndex_range mark t u
  have ok : checkMark (markIndex mark) pol = true := by
    have h := List.all_eq_true.mp all_marks_ok (markIndex mark - 1)
      (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel lo, Bool.and_eq_true] at h
    cases pol
    · exact h.2
    · exact h.1
  obtain ⟨cert, -, hc⟩ := List.any_eq_true.mp ok
  simp only [certOK, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, tp⟩, tq⟩, tr⟩, agree⟩ := hc
  have hp := of_decide_eq_true hp
  have hq := of_decide_eq_true hq
  have hr := of_decide_eq_true hr
  have agree := List.all_eq_true.mp agree
  refine ⟨cellOf6 (cert / 1296), cellOf6 (cert / 36 % 36), cellOf6 (cert % 36),
    (ctgt_cellOf _ hp).trans (beq_iff_eq.mp tp), (ctgt_cellOf _ hq).trans (beq_iff_eq.mp tq),
    (ctgt_cellOf _ hr).trans (beq_iff_eq.mp tr), ?_, ?_⟩
  · intro i hm
    have a := agree i.val (List.mem_range.mpr i.isLt)
    rw [markIndex_bit, hm, if_pos rfl] at a
    rw [cin_cellOf _ hp, cin_cellOf _ hq]
    exact beq_iff_eq.mp a
  · intro i hm
    have a := agree i.val (List.mem_range.mpr i.isLt)
    rw [markIndex_bit, hm, if_neg (by simp)] at a
    rw [cin_cellOf _ hp, cin_cellOf _ hr]
    exact beq_iff_eq.mp a

theorem partition_conflict6 (A B : Finset (Fin 12)) (f g : (Fin 12 → Bool) → Bool)
    (subA : A ⊆ usedF) (subB : B ⊆ usedF)
    (nA : A.Nonempty) (nB : B.Nonempty) (apart : Disjoint A B)
    (fa : dependsOnN A f) (gb : dependsOnN B g) (pol : Bool) :
    ¬ ∀ p : Cell6, combine pol (f (sample6 p)) (g (sample6 p)) = ctgt p := by
  intro out
  classical
  let mark (i : Fin 10) := decide (meaning i ∈ A)
  have t : ∃ i, mark i = true := by
    obtain ⟨a, ha⟩ := nA
    obtain ⟨i, rfl⟩ := (usedF_range a).mp (subA ha)
    exact ⟨i, by simp [mark, ha]⟩
  have u : ∃ i, mark i = false := by
    obtain ⟨b, hb⟩ := nB
    obtain ⟨i, rfl⟩ := (usedF_range b).mp (subB hb)
    exact ⟨i, by simp [mark, show meaning i ∉ A from fun ha => Finset.disjoint_left.mp apart ha hb]⟩
  obtain ⟨p, q, r, hp, hq, hr, eqA, eqB⟩ := obstruction_checked6 mark t u pol
  have uf : f (sample6 p) = f (sample6 q) := by
    apply fa
    intro i hi
    obtain ⟨j, rfl⟩ := (usedF_range i).mp (subA hi)
    simp only [sample6, subA hi, if_true]
    exact eqA j (by simp [mark, hi])
  have ug : g (sample6 p) = g (sample6 r) := by
    apply gb
    intro i hi
    obtain ⟨j, rfl⟩ := (usedF_range i).mp (subB hi)
    simp only [sample6, subB hi, if_true]
    exact eqB j (by simp [mark, show meaning j ∉ A from fun ha => Finset.disjoint_left.mp apart ha hi])
  have ep := out p
  have eq := out q
  have er := out r
  rw [hp, uf, ug] at ep
  rw [hq] at eq
  rw [hr] at er
  cases pol
  · simp only [combine, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, Bool.not_false] at ep eq er
    simp [eq.1, er.2] at ep
  · simp only [combine, ↓reduceIte, Bool.and_eq_true, Bool.not_true] at ep eq er
    simp [eq.1, er.2] at ep

/-! Main bound. -/

lemma normalized_binary_bound6 (D : Circuit) (fit : FanInTwo D)
    (normal : ∀ g ∈ D.gates, g.op = .not → g.inputs.length ≤ 1)
    (ev : Represents tgt D) : 10 ≤ binaryCount D.gates := by
  let S := (stock D.gates 12).getD D.output ∅
  have h10 : 10 ≤ S.card := support_ten S (by
    intro i j i' j' agree
    rw [← ev i j, ← ev i' j', oneEach_act, oneEach_act]
    exact (agree_wiresFrom (act i j) (act i' j') D.gates _ _ _
      (agree_inputs _ _)).2.2 D.output agree)
  have hb := weighted_support D.gates fit 0 (inputSupps 12) cnt_inputs {D.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hb
  change S.card ≤ _ at hb
  by_contra small
  have eq : S.card = binaryCount D.gates + 1 := by omega
  have se : (front (stock D.gates 12) {D.output}).card =
      binaryCount D.gates + ({D.output} : Finset ℕ).card := by
    simpa only [front, Finset.singleton_biUnion, Finset.card_singleton] using eq
  have sat := (weighted_full D.gates fit {D.output} se).2 D.output (by simp)
  have sub : usedF ⊆ S := useful_of_controlled6 D ev sat
  have sEq : S = usedF := by
    apply (Finset.eq_of_subset_of_card_le sub _).symm
    rw [usedF_card]
    omega
  obtain ⟨A,B,f,g,pol,hab,ha,hb,sep,fa,fb,out⟩ :=
    saturated_dichotomyN (n := 12) D.gates fit normal (by omega) D.output eq
  have ab : A ∪ B = usedF := hab.trans sEq
  have sa : A ⊆ usedF := ab ▸ Finset.subset_union_left
  have sb : B ⊆ usedF := ab ▸ Finset.subset_union_right
  apply partition_conflict6 A B f g sa sb ha hb sep fa fb pol
  intro p
  rw [← out]
  exact eval_sample6 ev p sEq.le

theorem binary_and_not_lower6 (C : Circuit) (ok : FanInTwo C)
    (computes : Represents tgt C) : 10 + notCount C.gates ≤ C.size := by
  let D : Circuit := ⟨C.gates.map effective, C.output⟩
  have fit : FanInTwo D := by
    intro g hg
    obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
    exact effective_isOk g' (ok g' hg')
  have normal : ∀ g ∈ D.gates, g.op = .not → g.inputs.length ≤ 1 := by
    intro g hg hn
    obtain ⟨g',_,rfl⟩ := List.mem_map.mp hg
    exact effective_not_small g' hn
  have ev : Represents tgt D := by
    intro i j
    change (PEqualNP.MetaComplexity.Helpers.wiresFrom _ _).getD C.output false = _
    rw [effective_wires]
    exact computes i j
  have rank := normalized_binary_bound6 D fit normal ev
  have hops := counted_ops C.gates
  change 10 ≤ binaryCount (C.gates.map effective) at rank
  change _ ≤ C.gates.length
  omega

theorem table_lower_ten (C : Circuit) (ok : FanInTwo C)
    (computes : Represents tgt C) : 10 ≤ C.size := by
  have := binary_and_not_lower6 C ok computes
  omega

end PEqualNP.Outside.LMeta125441Scratch
