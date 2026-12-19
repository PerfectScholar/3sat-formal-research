import ResidualWidePairReificationConditioning

/-! A forbidden pair emits a unit exactly when one endpoint is pinned true
and the other is unassigned. Read these pairs in the old compilation order. -/
namespace CanonicalResidual.WidePairSupport.Reification.Conditioning.UnitIndex

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoClauseConsequences (denial)
open TwoWideBinaryClosure.Cached (Lit Family Support)
open OneRowAbsorption (ready)
open TrailRestriction (list_distribute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18500

def value (pins : Clause Nat) (v : Nat) : Option Bool := (pins.find? fun l => l.1 == v).map Prod.snd

def pinned (pins : Clause Nat) (l : Lit) : Bool := value pins l.1 == some l.2

def free (pins : Clause Nat) (l : Lit) : Bool := (value pins l.1).isNone

def trueNames (scope pins : Clause Nat) : Clause Nat := scope.filter (pinned pins)

def freeNames (scope pins : Clause Nat) : Clause Nat := scope.filter (free pins)

abbrev Cache := Clause Nat × GuardImplicationTable.Rows

def cache (f : CNF Nat) : Cache :=
  let prepared := prepare f
  let names := prepared.2.1.2
  (names,adjacency names (close prepared.2.1 prepared.2.2))

def fresh (neighbors names : Clause Nat) : Clause Nat := names.filter fun l => !neighbors.contains l

def scanRow (pins on off neighbors : Clause Nat) (l : Lit) : Clause Nat :=
  if pinned pins l then (fresh neighbors off).map Std.Sat.Literal.negate
  else if free pins l then (fresh neighbors on).map (fun _ => l.negate)
  else []

def scan (table : Cache) (pins : Clause Nat) : Clause Nat :=
  let on := trueNames table.1 pins
  let off := freeNames table.1 pins
  table.2.flatMap fun row => scanRow pins on off row.2 row.1

def pairTests (scope pins : Clause Nat) : Nat :=
  let on := trueNames scope pins
  let off := freeNames scope pins
  (scope.map fun l => if pinned pins l then off.length else if free pins l then on.length else 0).sum

private theorem value_cons (p : Lit) (ps : Clause Nat) (v : Nat) :
    value (p :: ps) v = if p.1 = v then some p.2 else value ps v := by
  by_cases h : p.1 = v
  · simp [value,h]
  · have no : (p.1 == v) = false := Bool.eq_false_iff.mpr fun yes => h (beq_iff_eq.mp yes)
    simp [value,h,no]

private theorem pinned_not_free {pins : Clause Nat} {l : Lit} (on : pinned pins l = true) :
    free pins l = false := by
  have chosen : value pins l.1 = some l.2 := beq_iff_eq.mp on
  simp [free,chosen]

private theorem sum_filter_counts {α : Type} (xs : List α) (p q : α → Bool) (a b : Nat)
    (apart : ∀ x, p x = true → q x = false) :
    (xs.map fun x => if p x then b else if q x then a else 0).sum =
      (xs.filter p).length * b + (xs.filter q).length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x with
    | false => cases hq : q x <;> simp [hp,hq,ih,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]
    | true => simp [hp,apart x hp,ih,Nat.add_mul,Nat.add_comm,Nat.add_assoc]

theorem pairTests_exact (scope pins : Clause Nat) :
    pairTests scope pins = 2 * (trueNames scope pins).length * (freeNames scope pins).length := by
  unfold pairTests
  rw [sum_filter_counts _ _ _ _ _ (fun _ => pinned_not_free)]
  change (trueNames scope pins).length * (freeNames scope pins).length +
    (freeNames scope pins).length * (trueNames scope pins).length = _
  ring

private theorem pinned_mem {pins : Clause Nat} {l : Lit} (on : pinned pins l = true) : l ∈ pins := by
  have used (ps : Clause Nat) : value ps l.1 = some l.2 → l ∈ ps := by
    induction ps with
    | nil => simp [value]
    | cons p ps ih =>
      intro chosen
      by_cases same : p.1 = l.1
      · rw [value_cons,ite_eq_left same] at chosen
        exact List.mem_cons.mpr (.inl (Prod.ext same (Option.some.inj chosen)).symm)
      · rw [value_cons,ite_eq_right same] at chosen
        exact List.mem_cons_of_mem _ (ih chosen)
  exact used pins (beq_iff_eq.mp on)

theorem pairTests_bound {scope pins : Clause Nat} (unique : scope.Nodup) :
    pairTests scope pins ≤ 2 * pins.length * scope.length := by
  have trueUnique : (trueNames scope pins).Nodup := List.filter_sublist.nodup unique
  have atMostPins := trueUnique.length_le_of_subset (l₂ := pins) fun _ used =>
    pinned_mem (List.mem_filter.mp used).2
  have atMostScope : (freeNames scope pins).length ≤ scope.length := List.filter_sublist.length_le
  rw [pairTests_exact]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 atMostPins) atMostScope

private theorem same_var_true {p l : Lit} {ps : Clause Nat}
    (same : l.1 = p.1) (on : pinned (p :: ps) l = true) : l = p := by
  have eq : value (p :: ps) l.1 = some l.2 := beq_iff_eq.mp on
  rw [value_cons,ite_eq_left same.symm] at eq
  exact Prod.ext same (Option.some.inj eq).symm

theorem singleton_restriction (row pins : Clause Nat) :
    CNF.restrictList [row] pins =
      if row.any (pinned pins) then [] else [row.filter (free pins)] := by
  induction pins generalizing row with
  | nil =>
    have none : row.any (pinned []) = false := List.any_eq_false.mpr fun l _ => by simp [pinned,value]
    have all : row.filter (free []) = row := List.filter_eq_self.mpr fun l _ => by simp [free,value]
    rw [CNF.restrictList_nil,none,all]
    rfl
  | cons p ps ih =>
    rw [CNF.restrictList_cons]
    by_cases satisfied : p ∈ row
    · have paid : row.any (pinned (p :: ps)) = true := List.any_eq_true.mpr
        ⟨p,satisfied,by simp [pinned,value_cons]⟩
      have gone : CNF.restrict [row] p.1 p.2 = [] := by simp [CNF.restrict,satisfied]
      rw [gone,paid]
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (CNF.length_restrictList_le [] ps))
    · let strip := row.filter fun l => decide (l.1 ≠ p.1)
      have trimmed : row.filter (fun l => decide (l ≠ (p.1,!p.2))) = strip := by
        apply List.filter_congr
        intro l used
        by_cases same : l.1 = p.1
        · have opposite : l.2 = !p.2 := by
            have distinct : l.2 ≠ p.2 := fun eq => satisfied (Prod.ext same eq ▸ used)
            cases h : p.2 <;> simpa [h] using distinct
          have isOpposite : l = (p.1,!p.2) := Prod.ext same opposite
          simp [isOpposite]
        · have distinct : l ≠ (p.1,!p.2) := fun eq =>
            same (show l.1 = ((p.1,!p.2) : Lit).1 from congrArg Prod.fst eq)
          simp [same,distinct]
      have kept : CNF.restrict [row] p.1 p.2 = [strip] := by
        simp [CNF.restrict,satisfied]
        simpa only [ne_eq,decide_not] using trimmed
      have sameTest : strip.any (pinned ps) = row.any (pinned (p :: ps)) := by
        rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
        constructor
        · rintro ⟨l,used,yes⟩
          obtain ⟨inRow,apart⟩ := List.mem_filter.mp used
          have diff : p.1 ≠ l.1 := (of_decide_eq_true apart).symm
          exact ⟨l,inRow,by simpa [pinned,value_cons,diff] using yes⟩
        · rintro ⟨l,inRow,yes⟩
          have apart : l.1 ≠ p.1 := fun same => satisfied (same_var_true same yes ▸ inRow)
          exact ⟨l,List.mem_filter.mpr ⟨inRow,decide_eq_true apart⟩,
            by simpa [pinned,value_cons,apart.symm] using yes⟩
      have sameFree : strip.filter (free ps) = row.filter (free (p :: ps)) := by
        change (row.filter fun l => decide (l.1 ≠ p.1)).filter (free ps) = _
        rw [List.filter_filter]
        apply List.filter_congr
        intro l _
        by_cases same : l.1 = p.1
        · simp [same,free,value_cons]
        · have reversed : p.1 ≠ l.1 := fun eq => same eq.symm
          simp [same,free,value_cons,reversed]
      rw [kept,ih,sameTest,sameFree]

private theorem sourceUnits_append (f g : CNF Nat) : sourceUnits (f ++ g) = sourceUnits f ++ sourceUnits g := by
  simp [sourceUnits,List.filter_append,List.map_append]

private def fromPair (pins : Clause Nat) (e : Support) : Clause Nat :=
  if pinned pins e.1 && free pins e.2 then [e.2.negate]
  else if free pins e.1 && pinned pins e.2 then [e.1.negate]
  else []

theorem singleton_ban_units (pins : Clause Nat) (e : Support) :
    sourceUnits (CNF.restrictList [ban e] pins) = fromPair pins e := by
  obtain ⟨⟨v,b⟩,⟨w,c⟩⟩ := e
  rw [singleton_restriction]
  cases b <;> cases c <;> rcases x : value pins v with _ | (_ | _) <;> rcases y : value pins w with _ | (_ | _) <;>
    simp [ban,fromPair,pinned,free,Std.Sat.Literal.negate,sourceUnits,x,y]

private theorem units_from_bans (pins : Clause Nat) (pairs : Family) :
    sourceUnits (CNF.restrictList (pairs.map ban) pins) = pairs.flatMap (fromPair pins) := by
  induction pairs with
  | nil =>
    have empty := CNF.length_restrictList_le ([] : CNF Nat) pins
    simp [sourceUnits,List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero empty)]
  | cons e rest ih =>
    change sourceUnits (CNF.restrictList ([ban e] ++ rest.map ban) pins) = _
    rw [list_distribute,sourceUnits_append,singleton_ban_units,ih]
    rfl

private theorem filtered_flatMap {α β : Type} (xs : List α) (keep : α → Bool) (emit : α → List β) :
    (xs.filter keep).flatMap emit = xs.flatMap (fun x => if keep x then emit x else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases tested : keep x <;> simp [tested,ih]

private theorem scanRow_exact (scope pins : Clause Nat) (edges : Family) (l : Lit) (used : l ∈ scope) :
    scanRow pins (trueNames scope pins) (freeNames scope pins)
        ((edges.filter fun e => e.1 == l).map Prod.snd) l =
      (scope.map (l,·)).flatMap (fun e => if !edges.contains e then fromPair pins e else []) := by
  let related := (edges.filter fun e => e.1 == l).map Prod.snd
  have rowEq : GuardImplicationTable.read (adjacency scope edges) l = related := by
    simp [adjacency,GuardImplicationTable.read_records,used,related]
  have contains_eq (r : Lit) : related.contains r = edges.contains (l,r) := by
    rw [← rowEq,Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
    exact read_adjacency used
  rw [List.flatMap_map]
  by_cases yes : pinned pins l = true
  · have no := pinned_not_free yes
    simp only [scanRow,yes,ite_true,fresh,freeNames,List.filter_filter]
    change ((scope.filter fun r => !related.contains r && free pins r).map Std.Sat.Literal.negate) = _
    rw [List.map_eq_flatMap,filtered_flatMap]
    apply List.flatMap_congr
    intro r _
    rw [contains_eq r]
    cases edges.contains (l,r) <;> cases j : free pins r <;> simp [fromPair,yes,no,j]
  · by_cases unassigned : free pins l = true
    · simp only [scanRow,yes,unassigned,ite_true,ite_false,Bool.false_eq_true,fresh,trueNames,List.filter_filter]
      change ((scope.filter fun r => !related.contains r && pinned pins r).map fun _ => l.negate) = _
      rw [List.map_eq_flatMap,filtered_flatMap]
      apply List.flatMap_congr
      intro r _
      rw [contains_eq r]
      cases edges.contains (l,r) <;> cases j : pinned pins r <;> simp [fromPair,yes,unassigned,j]
    · simp only [scanRow,yes,unassigned,ite_false,Bool.false_eq_true]
      symm
      exact List.flatMap_eq_nil_iff.mpr fun r _ => by simp [fromPair,yes,unassigned]

theorem scan_exact (scope pins : Clause Nat) (edges : Family) :
    scan (scope,adjacency scope edges) pins = sourceUnits ((blocks scope edges).restrictList pins) := by
  rw [blocks,units_from_bans,filtered_flatMap]
  unfold scan allPairs adjacency GuardImplicationTable.recordRows
  rw [List.flatMap_map,List.flatMap_assoc]
  exact List.flatMap_congr fun l used => scanRow_exact scope pins edges l used

theorem sourceUnits_exact (f : CNF Nat) (pins : Clause Nat) :
    sourceUnits ((compile f).restrictList pins) = sourceUnits (f.restrictList pins) ++ scan (cache f) pins := by
  rw [compile,attach,list_distribute,sourceUnits_append,cache,scan_exact]
  rfl

def replay (table : Cache) (p : CNF Nat × Clause Nat) : CNF Nat :=
  let pins := denial p.2
  let sub := p.1.restrictList pins
  sub.restrictList (sourceUnits sub ++ scan table pins)

theorem replay_exact (f : CNF Nat) (q : Clause Nat) : replay (cache f) (f,q) = replayUnits (f,q) := by
  simp [replay,replayUnits,sourceUnits_exact]

def inspectWith (table : Cache) (p : CNF Nat × Clause Nat) : Option Bool :=
  (Capacity.inspect (ConditionalCapacity.residual p.1 p.2)).orElse fun _ => Capacity.inspect (replay table p)

def inspectFromCache (p : (Cache × CNF Nat) × CNF Nat) : List (Option Bool) :=
  p.2.map fun q => inspectWith p.1.1 (p.1.2,q)

def inspectBatch (f : CNF Nat) (qs : CNF Nat) : List (Option Bool) := inspectFromCache ((cache f,f),qs)

theorem inspectWith_exact (f : CNF Nat) (q : Clause Nat) :
    inspectWith (cache f) (f,q) = inspectBranch (f,q) := by
  simp [inspectWith,inspectBranch,replay_exact]

theorem inspectBatch_exact (f : CNF Nat) (qs : CNF Nat) : inspectBatch f qs = qs.map (fun q => inspectBranch (f,q)) := by
  simp only [inspectBatch,inspectFromCache,inspectWith_exact]

end CanonicalResidual.WidePairSupport.Reification.Conditioning.UnitIndex
