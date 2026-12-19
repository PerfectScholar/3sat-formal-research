import ResidualWidePairCapacity
import ResidualWidePairSupportReplay

namespace CanonicalResidual.WidePairSupport.Capacity.Replay

open Cslib.Logic.PL
open TwoWideBinaryClosure.Cached (Family)

abbrev Offer (m n : Nat) := Fin m × Fin n

private def name {m n : Nat} (a : Offer m n) : Nat := a.1.val * n + a.2.val

private def row {m n : Nat} (openAt : Offer m n → Bool) (i : Fin m) : Clause Nat :=
  ((List.finRange n).filter fun c => openAt (i,c)).map fun c => (name (i,c),true)

private def ban {m n : Nat} (u v : Offer m n) : Clause Nat := [(name u,false),(name v,false)]

private def board {m n : Nat} (openAt : Offer m n → Bool) (blocked : Offer m n → Offer m n → Bool) : CNF Nat :=
  let offers : List (Offer m n) := (List.finRange m).flatMap fun i => (List.finRange n).map (i,·)
  let negative := offers.flatMap fun u => (offers.filter (blocked u)).map (ban u)
  negative ++ (List.finRange m).map (row openAt)

private theorem board_choice {m n : Nat} {openAt : Offer m n → Bool}
    {blocked : Offer m n → Offer m n → Bool} {a : Nat → Bool}
    (model : (board openAt blocked).eval a = true) (i : Fin m) :
    ∃ c : Fin n, a (name (i,c)) = true := by
  have inBoard : row openAt i ∈ board openAt blocked :=
    List.mem_append_right _ (List.mem_map_of_mem (by simp))
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ inBoard)
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hl
  exact ⟨c,yes⟩

private theorem board_bans {m n : Nat} {openAt : Offer m n → Bool}
    {blocked : Offer m n → Offer m n → Bool} {a : Nat → Bool}
    (model : (board openAt blocked).eval a = true) {u v : Offer m n}
    (no : blocked u v = true) (atU : a (name u) = true) (atV : a (name v) = true) : False := by
  let offers : List (Offer m n) := (List.finRange m).flatMap fun i => (List.finRange n).map (i,·)
  have present (x : Offer m n) : x ∈ offers :=
    List.mem_flatMap.mpr ⟨x.1,by simp,List.mem_map.mpr ⟨x.2,by simp,by simp⟩⟩
  have inBoard : ban u v ∈ board openAt blocked := List.mem_append_left _
    (List.mem_flatMap.mpr ⟨u,present u,List.mem_map_of_mem (List.mem_filter.mpr ⟨present v,no⟩)⟩)
  have noBoth := (CNF.eval_eq_true_iff ..).mp model _ inBoard
  simp [ban,Clause.eval,Literal.eval,atU,atV] at noBoth

private def oneGap (guard : Bool) (a b : Offer 5 3) : Bool :=
  let lo := min (name a) (name b)
  let hi := max (name a) (name b)
  (a.1.val < 4 && b.1.val < 4 && a.1 != b.1 && a.2 == b.2 && !(lo == 0 && hi == 3)) ||
    (guard && ((lo == 0 && hi == 14) || (lo == 3 && (hi == 12 || hi == 13))))

/-- Four three-colour rows allow one exception. A fifth row rules out that
exception, although it leaves a common third-row offer for all surviving pairs. -/
def guarded : CNF Nat := board (fun _ => true) (oneGap true)

def unguarded : CNF Nat := board (fun _ => true) (oneGap false)

theorem unguarded_sat : unguarded.Satisfiable := by
  refine ⟨fun v => [0,3,7,11,12].contains v,?_⟩
  decide +kernel

def fourColors : CNF Nat :=
  board (fun (a : Offer 4 4) => a.1 != a.2) (fun a b => a.1 != b.1 && a.2 == b.2)

private def spokesAndRim (i j : Fin 6) : Bool :=
  i != j && (i == 5 || j == 5 || (i.val + 1) % 5 == j.val || (j.val + 1) % 5 == i.val)

private def wheelBlock (a b : Offer 6 3) : Bool := spokesAndRim a.1 b.1 && a.2 == b.2

def wheel : CNF Nat := board (fun _ => true) wheelBlock

/-- The centre leaves only two colours on a cycle of length five. -/
theorem wheel_unsat : ¬ wheel.Satisfiable := by
  rintro ⟨a,model⟩
  have each (i : Fin 6) : ∃ c : Fin 3, a (name (i,c)) = true :=
    board_choice (openAt := fun _ => true) (blocked := wheelBlock) model i
  choose c chosen using each
  have adjacent (i j : Fin 6) (edge : spokesAndRim i j = true) : (c i).val ≠ (c j).val := by
    intro same
    have eq : c i = c j := Fin.ext same
    have bad : wheelBlock (i,c i) (j,c j) = true := by simp [wheelBlock,edge,eq]
    exact board_bans (openAt := fun _ => true) (blocked := wheelBlock) model bad (chosen i) (chosen j)
  let hub := (c 5).val
  have avoid (i : Fin 6) (hi : i ≠ 5) : (c i).val ≠ hub := by
    apply adjacent i 5
    simp [spokesAndRim,hi]
  have twoColors (i j k : Fin 6) (hi : i ≠ 5) (hj : j ≠ 5) (hk : k ≠ 5)
      (ij : (c i).val ≠ (c j).val) (jk : (c j).val ≠ (c k).val) : (c i).val = (c k).val := by
    have iNot := avoid i hi
    have jNot := avoid j hj
    have kNot := avoid k hk
    have iBound := (c i).isLt
    have jBound := (c j).isLt
    have kBound := (c k).isLt
    have hBound : hub < 3 := (c 5).isLt
    omega
  have r01 := adjacent 0 1 (by decide)
  have r12 := adjacent 1 2 (by decide)
  have r23 := adjacent 2 3 (by decide)
  have r34 := adjacent 3 4 (by decide)
  have r40 := adjacent 4 0 (by decide)
  exact r40 ((twoColors 0 1 2 (by decide) (by decide) (by decide) r01 r12).trans
    (twoColors 2 3 4 (by decide) (by decide) (by decide) r23 r34)).symm

private def report (f : CNF Nat) : Nat × Nat × Bool × Option Bool × Option Bool :=
  let p := WidePairSupport.prepare f
  let g := WidePairSupport.close p.2.1 p.2.2
  (p.2.2.length,g.length,WidePairSupport.misses p.2.1.1 g,tryAlloc p.2.1.1 p.2.2,tryAlloc p.2.1.1 g)

def verify : IO Unit := do
  let guardedResult := report guarded
  if guardedResult != (185,183,false,none,some false) || decideCNF 0 0 guarded != some false then
    throw (IO.userError s!"Guarded capacity synergy failed: {repr guardedResult}")
  IO.println s!"Guarded five-row case: {repr guardedResult}, raw answer some false"
  let positive := report fourColors
  if inspect fourColors != some true || decideCNF 0 0 fourColors != some true then
    throw (IO.userError s!"Four-colour SAT control failed: {repr positive}")
  IO.println s!"Four-row SAT control: {repr positive}, raw answer some true"
  let old := report WidePairSupport.Replay.fourChoices
  if inspect WidePairSupport.Replay.fourChoices != some false then
    throw (IO.userError s!"#1706 capacity failure was not detected: {repr old}")
  IO.println s!"#1706 four-row UNSAT: {repr old}, raw capacity answer some false"
  let remaining := report wheel
  if remaining.2.2.1 || inspect wheel != none then
    throw (IO.userError s!"Odd wheel should survive the local attempts: {repr remaining}")
  IO.println s!"Odd wheel UNSAT with capacity undecided: {repr remaining}"
  let openGap := report unguarded
  if openGap.1 != openGap.2.1 || openGap.2.2.2.2 != none then
    throw (IO.userError s!"Removing the guard should keep the gap and permit a relaxed matching: {repr openGap}")
  IO.println s!"Removing the three guard exclusions: {repr openGap}"

#eval verify

end CanonicalResidual.WidePairSupport.Capacity.Replay
