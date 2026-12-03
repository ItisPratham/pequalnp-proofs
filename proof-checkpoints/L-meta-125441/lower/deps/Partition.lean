import Profile

namespace PEqualNP.Outside.LMeta123881Scratch

open PEqualNP.MetaComplexity

def zeroCases : Array Nat := #[
  0, 13726, 13105, 105, 13736, 1362, 3986, 105, 13115, 115, 4617, 115, 6615, 115, 3986, 115,
  379, 6639, 379, 3976, 379, 1362, 379, 1362, 129, 1367, 4617, 1367, 129, 1367, 3986, 1367,
  4034, 4034, 10294, 105, 3784, 1362, 4612, 105, 4034, 115, 4617, 115, 3784, 115, 4617, 115,
  379, 4034, 379, 6639, 379, 1362, 379, 1362, 129, 1367, 4617, 1367, 129, 1367, 4617, 1367,
  1679, 4809, 1679, 105, 1679, 4809, 1679, 105, 1554, 115, 1554, 115, 6615, 115, 3986, 115,
  379, 4809, 379, 3976, 379, 4809, 379, 3986, 129, 4684, 1554, 3976, 129, 8478, 3986, 3986,
  1679, 4034, 1679, 105, 1679, 4809, 1679, 105, 1554, 115, 1554, 115, 3784, 115, 6615, 115,
  379, 4034, 379, 6639, 379, 4809, 379, 8483, 129, 4034, 1554, 11733, 129, 8478, 8483, 8483,
  8339, 8339, 8214, 105, 11469, 1362, 3986, 105, 8339, 115, 4617, 115, 6615, 115, 3986, 115,
  379, 6639, 379, 3976, 379, 1362, 379, 1362, 129, 1367, 4617, 1367, 129, 1367, 3986, 1367,
  4034, 4034, 8214, 105, 3784, 1362, 4612, 105, 4034, 115, 4617, 115, 3784, 115, 4617, 115,
  379, 4034, 379, 6639, 379, 1362, 379, 1362, 129, 1367, 4617, 1367, 129, 1367, 4617, 1367,
  1679, 4809, 1679, 105, 1679, 4809, 1679, 105, 1554, 115, 1554, 115, 6615, 115, 3986, 115,
  379, 4809, 379, 3976, 379, 4809, 379, 3986, 129, 4684, 1554, 3976, 129, 10486, 3986, 3986,
  1679, 4034, 1679, 105, 1679, 4809, 1679, 105, 1554, 115, 1554, 115, 3784, 115, 6615, 115,
  379, 4034, 379, 6639, 379, 4809, 379, 12899, 129, 4034, 1554, 13424, 129, 12649, 13174, 0]

def oneCases : Array Nat := #[
  0, 696, 3320, 696, 7221, 696, 3320, 696, 9845, 696, 3320, 696, 7221, 696, 3320, 696,
  3075, 696, 3075, 696, 3075, 696, 3075, 696, 3075, 696, 3075, 696, 3075, 696, 3075, 696,
  6206, 1948, 3320, 1948, 6206, 1948, 3320, 1948, 6206, 1948, 3320, 1948, 6206, 1948, 3320, 1948,
  1150, 1948, 1150, 1948, 1150, 1948, 1150, 1948, 1150, 1948, 1150, 1948, 1150, 1948, 1150, 1948,
  3077, 646, 3077, 646, 3077, 646, 3077, 646, 3077, 646, 3077, 646, 3077, 646, 3077, 646,
  3077, 3632, 3077, 5173, 3077, 3632, 3077, 5173, 3077, 3632, 3077, 5173, 3077, 3632, 3077, 5173,
  1152, 1898, 1152, 1898, 1152, 1898, 1152, 1898, 1152, 1898, 1152, 1898, 1152, 1898, 1152, 1898,
  1152, 3632, 1152, 7410, 1152, 3632, 1152, 9097, 1152, 3632, 1152, 7410, 1152, 3632, 1152, 9097,
  9313, 696, 3320, 696, 7146, 696, 3320, 696, 9313, 696, 3320, 696, 7146, 696, 3320, 696,
  2450, 696, 2450, 696, 2450, 696, 2450, 696, 2450, 696, 2450, 696, 2450, 696, 2450, 696,
  5581, 2573, 3320, 2573, 5581, 2573, 3320, 2573, 5581, 2573, 3320, 2573, 5581, 2573, 3320, 2573,
  1150, 2573, 1150, 2573, 1150, 2573, 1150, 2573, 1150, 2573, 1150, 2573, 1150, 2573, 1150, 2573,
  2452, 646, 2452, 646, 2452, 646, 2452, 646, 2452, 646, 2452, 646, 2452, 646, 2452, 646,
  2452, 3632, 2452, 5798, 2452, 3632, 2452, 5798, 2452, 3632, 2452, 5798, 2452, 3632, 2452, 5798,
  1152, 2523, 1152, 2523, 1152, 2523, 1152, 2523, 1152, 2523, 1152, 2523, 1152, 2523, 1152, 2523,
  1152, 3632, 1152, 7413, 1152, 3632, 1152, 9893, 1152, 3632, 1152, 7413, 1152, 3632, 1152, 0]

def cellOf (i : Nat) : Cell :=
  (Fin.ofNat 5 (i / 5), Fin.ofNat 5 (i % 5))

def obstruction (mark : Fin 8 → Bool) (pol : Bool) : Nat :=
  (if pol then oneCases else zeroCases)[tableIndex mark]?.getD 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obstruction_checked : ∀ (mark : Fin 8 → Bool), (∃ i, mark i = true) →
    (∃ i, mark i = false) → ∀ pol : Bool,
    let cert := obstruction mark pol
    let p := cellOf (cert / 625)
    let q := cellOf ((cert / 25) % 25)
    let r := cellOf (cert % 25)
    cellTarget p = !pol ∧ cellTarget q = pol ∧ cellTarget r = pol ∧
      (∀ i, mark i = true → sample p (meaningful i) = sample q (meaningful i)) ∧
      (∀ i, mark i = false → sample p (meaningful i) = sample r (meaningful i)) := by
  decide +kernel

def dependsOn (S : Finset (Fin 10)) (f : (Fin 10 → Bool) → Bool) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem partition_conflict (A B : Finset (Fin 10)) (f g : (Fin 10 → Bool) → Bool)
    (subA : A ⊆ usedInputs) (subB : B ⊆ usedInputs)
    (nA : A.Nonempty) (nB : B.Nonempty) (apart : Disjoint A B)
    (fa : dependsOn A f) (gb : dependsOn B g) (pol : Bool) :
    ¬ ∀ p : Cell, (if pol then f (sample p) && g (sample p)
                  else f (sample p) || g (sample p)) = cellTarget p := by
  intro out
  classical
  let mark (i : Fin 8) := decide (meaningful i ∈ A)
  have t : ∃ i, mark i = true := by
    obtain ⟨a, ha⟩ := nA
    obtain ⟨i, rfl⟩ := (usedInputs_range a).mp (subA ha)
    exact ⟨i, by simp [mark, ha]⟩
  have u : ∃ i, mark i = false := by
    obtain ⟨b, hb⟩ := nB
    obtain ⟨i, rfl⟩ := (usedInputs_range b).mp (subB hb)
    exact ⟨i, by simp [mark, show meaningful i ∉ A from fun ha => Finset.disjoint_left.mp apart ha hb]⟩
  obtain ⟨hp, hq, hr, eqA, eqB⟩ := obstruction_checked mark t u pol
  let cert := obstruction mark pol
  let p := cellOf (cert / 625)
  let q := cellOf ((cert / 25) % 25)
  let r := cellOf (cert % 25)
  have uf : f (sample p) = f (sample q) := by
    apply fa
    intro i hi
    obtain ⟨j, rfl⟩ := (usedInputs_range i).mp (subA hi)
    exact eqA j (by simp [mark, hi])
  have ug : g (sample p) = g (sample r) := by
    apply gb
    intro i hi
    obtain ⟨j, rfl⟩ := (usedInputs_range i).mp (subB hi)
    exact eqB j (by simp [mark, show meaningful j ∉ A from fun ha => Finset.disjoint_left.mp apart ha hi])
  have ep := out p
  have eq := out q
  have er := out r
  change cellTarget p = !pol at hp
  change cellTarget q = pol at hq
  change cellTarget r = pol at hr
  rw [hp, uf, ug] at ep
  rw [hq] at eq
  rw [hr] at er
  cases pol
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, Bool.not_false] at ep eq er
    simp [eq.1, er.2] at ep
  · simp only [↓reduceIte, Bool.and_eq_true, Bool.not_true] at ep eq er
    simp [eq.1, er.2] at ep

end PEqualNP.Outside.LMeta123881Scratch
