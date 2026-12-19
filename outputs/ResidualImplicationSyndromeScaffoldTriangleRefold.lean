import ResidualImplicationSyndromeScaffoldTriangleCell
import ResidualImplicationSyndromeScaffoldZeroSums

/-! Recover isolated matching cells from oriented triples. Check that their private
labels can be filled independently before replacing each cell by its port relation. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Refold

open Cslib.Logic.PL
open Barrier (Triple render)
open ModThreeDense (F)

set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

abbrev Cell := Triple × (Triple × (Triple × Triple))

abbrev ports (c : Cell) : Triple := c.1
abbrev spokes (c : Cell) : Triple := c.2.1
abbrev stems (c : Cell) : Triple := c.2.2.1
abbrev rim (c : Cell) : Triple := c.2.2.2

def wire (c : Cell) (j : Fin 9) : Nat :=
  ![(spokes c).1,(spokes c).2.1,(spokes c).2.2,(stems c).1,(stems c).2.1,(stems c).2.2,
    (rim c).1,(rim c).2.1,(rim c).2.2] j

def privateNames (c : Cell) : List Nat := List.ofFn (wire c)

theorem privateNames_fields (c : Cell) :
    privateNames c = Barrier.names (spokes c) ++ Barrier.names (stems c) ++ Barrier.names (rim c) := by
  simp [privateNames,wire,List.ofFn_succ,Barrier.names]

def rows (c : Cell) : List Triple :=
  let e := wire c
  let t := ports c
  [(e 0,e 1,e 2),(t.1,e 0,e 3),(t.2.1,e 1,e 4),(t.2.2,e 2,e 5),
    (e 3,e 6,e 8),(e 4,e 6,e 7),(e 5,e 7,e 8)]

def secondAt (ts : List Triple) (center : Triple) (v : Nat) : Triple :=
  (ts.find? fun r => r != center && r.2.1 == v).getD (0,0,0)

def firstAt (ts : List Triple) (v : Nat) : Triple :=
  (ts.find? fun r => r.1 == v).getD (0,0,0)

def propose (ts : List Triple) (center : Triple) : Cell :=
  let a := secondAt ts center center.1
  let b := secondAt ts center center.2.1
  let c := secondAt ts center center.2.2
  let lowerA := firstAt ts a.2.2
  let lowerB := firstAt ts b.2.2
  ((a.1,b.1,c.1),center,(a.2.2,b.2.2,c.2.2),(lowerA.2.1,lowerB.2.2,lowerA.2.2))

def nodupTest (vs : List Nat) : Bool := vs.dedup.length == vs.length

theorem nodupTest_exact (vs : List Nat) : nodupTest vs = true ↔ vs.Nodup := by
  rw [nodupTest,beq_iff_eq]
  constructor
  · intro same
    have eq := (List.dedup_sublist vs).eq_of_length same
    exact eq ▸ List.nodup_dedup vs
  · intro nd
    rw [List.dedup_eq_self.mpr nd]

def avoids (privateVars publicVars : List Nat) : Bool :=
  publicVars.all fun v => !privateVars.contains v

theorem avoids_exact (hide openNames : List Nat) :
    avoids hide openNames = true ↔ ∀ v ∈ openNames,v ∉ hide := by
  simp [avoids,List.all_eq_true]

def subsetRows (left right : List Triple) : Bool := left.all right.contains

theorem subsetRows_exact (left right : List Triple) :
    subsetRows left right = true ↔ left ⊆ right := by
  simp [subsetRows,List.all_eq_true,List.subset_def]

def plausible (ts : List Triple) (c : Cell) : Bool :=
  nodupTest (privateNames c) && avoids (privateNames c) (Barrier.names (ports c)) && subsetRows (rows c) ts

def collect (ts : List Triple) : List Cell :=
  (ts.map (propose ts)).filter (plausible ts)

def allPrivate (cs : List Cell) : List Nat := cs.flatMap privateNames
def allPorts (cs : List Cell) : List Nat := cs.flatMap fun c => Barrier.names (ports c)
def allRows (cs : List Cell) : List Triple := cs.flatMap rows

def verified (ts : List Triple) (cs : List Cell) : Bool :=
  (nodupTest (allPrivate cs) && avoids (allPrivate cs) (allPorts cs)) &&
    (subsetRows ts (allRows cs) && subsetRows (allRows cs) ts)

def refold (ts : List Triple) : Option (List Triple) :=
  let cs := collect ts
  if verified ts cs then some (cs.map ports) else none

theorem models_rows (c : Cell) (a : Nat → F) :
    Models (rows c) a ↔ Holds (a (ports c).1) (a (ports c).2.1) (a (ports c).2.2) (a ∘ wire c) := by
  simp [Models,rows,Holds,sumAt]

private theorem extend_bank (cs : List Cell) (nd : (allPrivate cs).Nodup) (a : Nat → Bool) :
    ∃ b : Nat → Bool, (∀ v ∉ allPrivate cs,b v = a v) ∧
      ∀ c ∈ cs, ∀ j : Fin 9,b (wire c j) = matching (a (ports c).1) (a (ports c).2.1) j := by
  classical
  induction cs with
  | nil => exact ⟨a,by simp,by simp⟩
  | cons head tail ih =>
    change (privateNames head ++ allPrivate tail).Nodup at nd
    obtain ⟨hd,tl,disjoint⟩ := List.nodup_append.mp nd
    obtain ⟨base,untouched,done⟩ := ih tl
    let bits := matching (a (ports head).1) (a (ports head).2.1)
    let fill := Function.extend (wire head) bits base
    have headExact (j : Fin 9) : fill (wire head j) = bits j :=
      (List.nodup_ofFn.mp hd).extend_apply _ _ j
    have unchanged (v : Nat) (away : v ∉ privateNames head) : fill v = base v :=
      Function.extend_apply' _ _ _ (fun h => away (List.mem_ofFn.mpr h))
    refine ⟨fill,?_,?_⟩
    · intro v away
      have separated : v ∉ privateNames head ∧ v ∉ allPrivate tail := by
        simpa [allPrivate] using away
      exact (unchanged v separated.1).trans (untouched v separated.2)
    · intro c used j
      rcases List.mem_cons.mp used with rfl | lower
      · exact headExact j
      · have present : wire c j ∈ allPrivate tail := List.mem_flatMap.mpr
          ⟨c,lower,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
        have away : wire c j ∉ privateNames head :=
          fun h => disjoint _ h _ present rfl
        exact (unchanged _ away).trans (done c lower j)

theorem bank_exact {cs : List Cell} (nd : (allPrivate cs).Nodup)
    (exposed : ∀ v ∈ allPorts cs,v ∉ allPrivate cs) :
    (render (cs.map ports)).Satisfiable ↔ (render (allRows cs)).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,keep,fill⟩ := extend_bank cs nd a
    refine ⟨b,(boolean_exact _ _).mpr ?_⟩
    intro t used
    obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp used
    have portEq (v : Nat) (hv : v ∈ Barrier.names (ports c)) : b v = a v :=
      keep v (exposed _ (List.mem_flatMap.mpr ⟨c,hc,hv⟩))
    have first := portEq (ports c).1 (by simp [Barrier.names])
    have second := portEq (ports c).2.1 (by simp [Barrier.names])
    have third := portEq (ports c).2.2 (by simp [Barrier.names])
    have wires : (fromBool ∘ b) ∘ wire c = fromBool ∘ matching (a (ports c).1) (a (ports c).2.1) :=
      funext fun j => congrArg fromBool (fill c hc j)
    have accepted := (boolean_exact _ _).mp model (ports c) (List.mem_map_of_mem hc)
    have solved := matching_valid (a (ports c).1) (a (ports c).2.1) (a (ports c).2.2) accepted
    apply ((models_rows c _).mpr ?_) t ht
    simpa only [Function.comp_apply,first,second,third,wires] using solved
  · rintro ⟨a,model⟩
    refine ⟨a,(boolean_exact _ _).mpr ?_⟩
    intro t used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    have fit : Models (rows c) (fromBool ∘ a) := fun v hv =>
      (boolean_exact _ _).mp model v (List.mem_flatMap.mpr ⟨c,hc,hv⟩)
    exact boolean_sound (e := a ∘ wire c) ((models_rows c _).mp fit)

theorem refold_exact {ts out : List Triple} (hit : refold ts = some out) :
    (render out).Satisfiable ↔ (render ts).Satisfiable := by
  let cs := collect ts
  change (if verified ts cs then some (cs.map ports) else none) = some out at hit
  split at hit
  · rename_i ok
    cases hit
    have ⟨⟨nd,apart⟩,into,back⟩ : ((allPrivate cs).Nodup ∧ ∀ v ∈ allPorts cs,v ∉ allPrivate cs) ∧
        ts ⊆ allRows cs ∧ allRows cs ⊆ ts := by
      simpa only [verified,Bool.and_eq_true,nodupTest_exact,avoids_exact,subsetRows_exact] using ok
    apply (bank_exact nd apart).trans
    apply exists_congr
    intro a
    rw [boolean_exact,boolean_exact]
    exact ⟨fun h t ht => h t (into ht),fun h t ht => h t (back ht)⟩
  · simp at hit

def coversRaw (f : CNF Nat) (ts : List Triple) : Bool := f.all (render ts).contains

def rawFold (f : CNF Nat) : Option (CNF Nat) :=
  let ts := recover f
  if coversRaw f ts then (refold ts).map render else none

theorem rawFold_exact {f g : CNF Nat} (hit : rawFold f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  let ts := recover f
  change (if coversRaw f ts then (refold ts).map render else none) = some g at hit
  split at hit
  · rename_i covered
    obtain ⟨out,ready,rfl⟩ := Option.map_eq_some_iff.mp hit
    apply (refold_exact ready).trans
    apply exists_congr
    intro a
    rw [boolean_exact]
    constructor
    · intro h
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      exact (CNF.eval_eq_true_iff ..).mp ((boolean_exact _ _).mpr h) r
        (List.contains_iff_mem.mp (List.all_eq_true.mp covered _ hr))
    · exact fun h => recover_sound h
  · simp at hit

def finish (k cap : Nat) (f g : CNF Nat) : Option Bool :=
  (Differences.ZeroSums.decideCNF k cap g).orElse fun _ => Differences.ZeroSums.decideCNF k cap f

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (rawFold f).elim (Differences.ZeroSums.decideCNF k cap f) (finish k cap f)

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases folding : rawFold f with
  | none => exact Differences.ZeroSums.decideCNF_exact (by simpa [decideCNF,folding] using hit)
  | some g =>
    cases fresh : Differences.ZeroSums.decideCNF k cap g with
    | none => exact Differences.ZeroSums.decideCNF_exact (by simpa [decideCNF,folding,finish,fresh] using hit)
    | some c =>
      have same : c = b := by simpa [decideCNF,folding,finish,fresh] using hit
      subst b
      exact (Differences.ZeroSums.decideCNF_exact fresh).trans (rawFold_exact folding)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Differences.ZeroSums.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases folding : rawFold f with
  | none => simpa [decideCNF,folding] using old
  | some g =>
    cases fresh : Differences.ZeroSums.decideCNF k cap g with
    | none => simpa [decideCNF,folding,finish,fresh] using old
    | some c =>
      have eq : c = b := Bool.eq_iff_iff.mpr (((Differences.ZeroSums.decideCNF_exact fresh).trans
        (rawFold_exact folding)).trans (Differences.ZeroSums.decideCNF_exact old).symm)
      simp [decideCNF,folding,finish,fresh,eq]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Refold
