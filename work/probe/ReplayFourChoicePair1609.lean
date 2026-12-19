import ResidualFourChoicePairLearning

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.PairLearning.Tests

def colour (c : Fin 3) : Choice := fromIndex ⟨c.val,c.isLt.trans (by decide)⟩
def fourth : Choice := (true,true)

def undirected (i j : Fin 7) (edges : List (Fin 7 × Fin 7)) : Bool :=
  edges.contains (i,j) || edges.contains (j,i)

def linked (overlap : Bool) (i j : Fin 7) : Bool :=
  undirected i j ([(2,3),(3,4),(4,5),(5,6),(2,6),(0,2),(0,3),(0,4),(1,5),(1,6)] ++
    (if overlap then [(1,4)] else []))

def splitRim (overlap : Bool) : Edges 7 := fun i j a b =>
  if i = j then a != fourth && b != fourth
  else if linked overlap i j then a != b else true

private def seed (i : Fin 7) : Vector (Fin 3) 7 :=
  if i = 0 ∨ i = 5 then #v[0,1,1,2,1,0,2]
  else if i = 3 then #v[1,2,2,0,2,0,1]
  else if i = 6 then #v[0,1,1,2,1,2,0]
  else #v[1,0,0,2,0,1,2]

def rigid (i : Fin 7) (s : Fin 3) (j : Fin 7) : Choice := colour ((seed i).get j + s)

theorem rigid_model : ∀ (i : Fin 7) (s : Fin 3) (j k : Fin 7),
    splitRim false j k (rigid i s j) (rigid i s k) = true := by decide +kernel

theorem rigid_selection : ∀ (i : Fin 7) (s : Fin 3), rigid i s i = colour s := by decide +kernel

theorem rigid_blocks : ∀ (i : Fin 7) (s : Fin 3) (alt : Choice),
    alt ≠ fourth → alt ≠ colour s →
    ∃ j : Fin 7, j ≠ i ∧ splitRim false i j alt (rigid i s j) = false := by decide +kernel

private theorem available_colour : ∀ a : Choice, a ≠ fourth → ∃ s : Fin 3, colour s = a := by
  decide +kernel

private theorem initial_not_fourth (i : Fin 7) (a : Choice)
    (live : (i,a) ∈ initial (splitRim false)) : a ≠ fourth := by
  have legal := initial_viable (splitRim false) (i,a) live
  intro equal
  simp [splitRim,equal] at legal

theorem no_one_block_replacement (old : Tag 7)
    (live : old ∈ initial (splitRim false)) :
    ¬ CoversModels (splitRim false) (initial (splitRim false)) old := by
  rcases old with ⟨i,a⟩
  obtain ⟨s,rfl⟩ := available_colour a (initial_not_fourth i a live)
  intro covers
  have model : modelWith (splitRim false) (initial (splitRim false)) (rigid i s) :=
    (initial_exact ..).mpr (rigid_model i s)
  obtain ⟨alt,used,works⟩ := covers (rigid i s) model (rigid_selection i s)
  obtain ⟨different,allowed⟩ := (options_exact ..).mp used
  obtain ⟨j,apart,clash⟩ := rigid_blocks i s alt (initial_not_fourth i alt allowed) different
  have both := works j apart
  simp [agrees,Ne.symm apart,clash] at both

private theorem pick_none_of_no_covers {n : Nat} (edges : Edges n) (live : List (Tag n))
    (cache : JointRefutation.Cache n) (sound : JointRefutation.CacheSound edges cache)
    (blocked : ∀ old ∈ live, ¬ CoversModels edges live old) :
    (JointRefutation.pick edges live cache).1 = none := by
  cases hit : (JointRefutation.pick edges live cache).1 with
  | none => rfl
  | some old =>
      obtain ⟨used,covers⟩ := (JointRefutation.pick_sound edges live cache sound).2 old hit
      exact (blocked old used covers).elim

theorem old_round_no_drop (cache : JointRefutation.Cache 7)
    (sound : JointRefutation.CacheSound (splitRim false) cache) :
    (JointRefutation.pick (splitRim false) (initial (splitRim false)) cache).1 = none :=
  pick_none_of_no_covers _ _ cache sound no_one_block_replacement

theorem both_terminals_individually_extend (s : Fin 3) :
    (∃ w, original (splitRim false) w ∧ w 0 = colour s) ∧
      ∃ w, original (splitRim false) w ∧ w 1 = colour s :=
  ⟨⟨rigid 0 s,rigid_model 0 s,rigid_selection 0 s⟩,
    ⟨rigid 1 s,rigid_model 1 s,rigid_selection 1 s⟩⟩

def sameTerminal : Cell 7 := ((0,colour 0),(1,colour 0))
def diffTerminal : Cell 7 := ((0,colour 0),(1,colour 1))

theorem same_pair_listed : cellValue (splitRim false) sameTerminal = true := by decide +kernel

def terminalVerdicts (overlap : Bool) : Option Bool × Option Bool :=
  let edges := splitRim overlap
  let live := initial edges
  (probe edges live sameTerminal,probe edges live diffTerminal)

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.PairLearning.Tests
