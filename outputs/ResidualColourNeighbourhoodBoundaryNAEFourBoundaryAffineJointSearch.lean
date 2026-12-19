import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJoint

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows mem_local)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open SameScopeTrim (value)

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

abbrev Arm := Board × Names

def reference (p : Pins) (anchor : Bool) (b : Phase) (x : Nat) : Bool :=
  if x == p.1 then anchor else if x == p.2.1 then anchor ^^ b.1
  else if x == p.2.2.1 then anchor ^^ b.2.1 else anchor ^^ b.2.2

theorem reference_at_pins {p : Pins} (sorted : ordered p = true) (a : Nat → Bool)
    {x : Nat} (inPins : x ∈ pinNames p) : reference p (a p.1) (phase p a) x = a x := by
  obtain ⟨ab,bc,cd⟩ := (ordered_iff p).mp sorted
  rcases (by simpa [pinNames] using inPins :
    x = p.1 ∨ x = p.2.1 ∨ x = p.2.2.1 ∨ x = p.2.2.2) with rfl | rfl | rfl | rfl <;>
    cases h : a p.1 <;> simp [reference,phase,beq_iff_eq,h,Nat.ne_of_gt ab,Nat.ne_of_gt bc,Nat.ne_of_gt cd,
      Nat.ne_of_gt (ab.trans bc),Nat.ne_of_gt (bc.trans cd),Nat.ne_of_gt (ab.trans (bc.trans cd))]

def assignment (p : Pins) (xs : Names) (anchor : Bool) (b : Phase) (word : List Bool) (x : Nat) : Bool :=
  if (pinNames p).contains x then reference p anchor b x else value xs word x

def evalBoard (s : Board) (a : Nat → Bool) : Bool :=
  (s.1.all (fun e => decide (e.Holds a))) && s.2.evalNAE a

theorem evalBoard_exact (s : Board) (a : Nat → Bool) : evalBoard s a = true ↔ Holds s a := by
  simp only [evalBoard,Holds,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,AffineSystem.Holds]

def wordAccepts (p : Pins) (arm : Arm) (anchor : Bool) (b : Phase) (w : List Bool) : Bool :=
  evalBoard arm.1 (assignment p arm.2 anchor b w)

def armAccepts (p : Pins) (arm : Arm) (anchor : Bool) (b : Phase) : Bool :=
  (assignments 8 arm.2).any (wordAccepts p arm anchor b)

theorem arm_accepts_exact {j : Job} {xs : Names} (seen : xs ∈ selected (qry j)) (anchor : Bool) (b : Phase) :
    armAccepts j.2 (localBoard j.1 xs,xs) anchor b = true ↔
      ∃ a : Nat → Bool, Holds (localBoard j.1 xs) a ∧
        ∀ x ∈ pinNames j.2, a x = reference j.2 anchor b x := by
  have region := (List.mem_filter.mp seen).1
  have small := (List.mem_filter.mp seen).2
  constructor
  · intro yes
    obtain ⟨word,_,valid⟩ := List.any_eq_true.mp yes
    exact ⟨_,(evalBoard_exact ..).mp valid,fun x atPin => by simp [assignment,atPin]⟩
  · rintro ⟨a,model,align⟩
    have agrees (x : Nat) (hit : x ∈ pinNames j.2 ∨ x ∈ xs) :
        assignment j.2 xs anchor b (xs.map a) x = a x := by
      rcases hit with atPin | inside
      · simp [assignment,atPin,← align x atPin]
      · have off : x ∉ pinNames j.2 := (region_private region inside).2
        simp [assignment,off,value,List.idxOf_lt_length_iff.mpr inside]
    apply List.any_eq_true.mpr
    refine ⟨xs.map a,?_,(evalBoard_exact ..).mpr ⟨?_,?_⟩⟩
    · rw [assignments_of_fits (of_decide_eq_true small),mem_bitWords,List.length_map]
    · exact (eqs_agree (fun r used x hit => agrees x (local_eq_names region used hit))).mpr model.1
    · exact (CNF.evalNAE_congr (fun x used => agrees x (local_raw_names region used))).trans model.2

def prepare (j : Job) (ns : List Names) : List Arm :=
  ns.map (fun s => (localBoard j.1 s,s))

def permits (p : Pins) (arms : List Arm) (anchor : Bool) (b : Phase) : Bool :=
  arms.all (fun arm => armAccepts p arm anchor b)

def table (p : Pins) (arms : List Arm) (anchor : Bool) : List Phase :=
  phases.filter (permits p arms anchor)

def matchedRows (p : Pins) (arms : List Arm) : Option (List Spec) :=
  let low := table p arms false
  let high := table p arms true
  if low = high then decode low else none

theorem table_projects {j : Job} (sorted : ordered j.2 = true) (a : Nat → Bool) :
    phase j.2 a ∈ table j.2 (prepare j (selected (qry j))) (a j.2.1) ↔
      ∃ b : Nat → Bool, (∀ x ∉ privateNames (selected (qry j)), b x = a x) ∧
        Holds (localBoard j.1 (privateNames (selected (qry j)))) b := by
  rw [table,List.mem_filter,and_iff_right (mem_phases _),permits,List.all_eq_true,prepare,List.forall_mem_map]
  have same (x : Nat) (atPin : x ∈ pinNames j.2) := reference_at_pins sorted a atPin
  have check (s : Names) (seen : s ∈ selected (qry j)) :
      armAccepts j.2 (localBoard j.1 s,s) (a j.2.1) (phase j.2 a) = true ↔
        ∃ b : Nat → Bool, Holds (localBoard j.1 s) b ∧ ∀ x ∈ pinNames j.2, b x = a x := by
    rw [arm_accepts_exact seen]
    constructor
    · rintro ⟨b,model,off⟩
      exact ⟨b,model,fun x atPin => (off x atPin).trans (same x atPin)⟩
    · rintro ⟨b,model,off⟩
      exact ⟨b,model,fun x atPin => (off x atPin).trans (same x atPin).symm⟩
  exact (forall_congr' (fun s => forall_congr' (fun seen => check s seen))).trans
    (local_glue j _ (fun _ seen => (List.mem_filter.mp seen).1) a)

theorem matchedRows_semantics {p : Pins} {arms : List Arm} {rows : List Spec}
    (found : matchedRows p arms = some rows) (anchor : Bool) (b : Phase) :
    permitsAll rows b = true ↔ b ∈ table p arms anchor := by
  by_cases eq : table p arms false = table p arms true
  · have decoded : decode (table p arms false) = some rows := by simpa only [matchedRows,eq,ite_true] using found
    cases anchor
    · exact decode_exact decoded b
    · exact (decode_exact decoded b).trans (by rw [eq])
  · simp only [matchedRows,eq,ite_false,reduceCtorEq] at found

theorem matchedRows_size {p : Pins} {arms : List Arm} {rows : List Spec}
    (found : matchedRows p arms = some rows) : rows.length ≤ 16 := by
  by_cases eq : table p arms false = table p arms true
  · exact decode_rows_le (by simpa only [matchedRows,eq,ite_true] using found)
  · simp only [matchedRows,eq,ite_false,reduceCtorEq] at found

def replace (j : Job) (xs : Names) (rows : List Spec) : Board :=
  let remaining := outsideBoard j.1 xs
  (remaining.1 ++ render j.2 rows,remaining.2)

def inspectChosen (j : Job) (ns : List Names) : Option Board :=
  let xs := privateNames ns
  if ordered j.2 && !(localRows j.1.2 xs).isEmpty then
    (matchedRows j.2 (prepare j ns)).map (replace j xs)
  else none

def inspect (j : Job) : Option Board := inspectChosen j (selected (qry j))

def prioritized (wantBinary : Bool) (j : Job) : Option Board :=
  let ns := selected (qry j)
  if binaryInput (TwoTerminal.outsideRows j.1.2 (privateNames ns)) = wantBinary then inspectChosen j ns else none

theorem prioritized_inspect {wantBinary : Bool} {j : Job} {t : Board}
    (found : prioritized wantBinary j = some t) : inspect j = some t := by
  by_cases h : binaryInput (TwoTerminal.outsideRows j.1.2 (privateNames (selected (qry j)))) = wantBinary
  · simpa only [prioritized,inspect,h,ite_true] using found
  · simp only [prioritized,h,ite_false,reduceCtorEq] at found

theorem inspect_data {j : Job} {t : Board} (found : inspect j = some t) :
    let xs := privateNames (selected (qry j))
    ordered j.2 = true ∧ localRows j.1.2 xs ≠ [] ∧
      ∃ rows, matchedRows j.2 (prepare j (selected (qry j))) = some rows ∧ t = replace j xs rows := by
  dsimp
  by_cases ok : (ordered j.2 && !(localRows j.1.2 (privateNames (selected (qry j)))).isEmpty) = true
  · have gate : ordered j.2 = true ∧ localRows j.1.2 (privateNames (selected (qry j))) ≠ [] := by
      simpa using ok
    have mapped : ((matchedRows j.2 (prepare j (selected (qry j)))).map
      (replace j (privateNames (selected (qry j))))) = some t := by
        simpa only [inspect,inspectChosen,ok,ite_true] using found
    obtain ⟨rows,valid,output⟩ := Option.map_eq_some_iff.mp mapped
    exact ⟨gate.1,gate.2,rows,valid,output.symm⟩
  · simp only [inspect,inspectChosen,ok,ite_false,reduceCtorEq] at found

theorem inspect_exact {j : Job} {t : Board} (found : inspect j = some t) (a : Nat → Bool) :
    Holds t a ↔ ∃ b : Nat → Bool, (∀ x ∉ privateNames (selected (qry j)), b x = a x) ∧ Holds j.1 b := by
  obtain ⟨sorted,_,rows,valid,rfl⟩ := inspect_data found
  let xs := privateNames (selected (qry j))
  have part : (render j.2 rows).Holds a ↔
      ∃ b : Nat → Bool, (∀ x ∉ xs, b x = a x) ∧ Holds (localBoard j.1 xs) b :=
    (render_exact j.2 rows a).trans ((matchedRows_semantics valid (a j.2.1) _).trans (table_projects sorted a))
  have split : Holds (replace j xs rows) a ↔ Holds (outsideBoard j.1 xs) a ∧ (render j.2 rows).Holds a := by
    simp only [Holds,replace,AffineSystem.Holds,List.forall_mem_append]
    tauto
  rw [split,part]
  constructor
  · rintro ⟨outer,b,off,inner⟩
    exact ⟨b,off,(board_split ..).mpr ⟨inner,(outside_agrees off).mpr outer⟩⟩
  · rintro ⟨b,off,model⟩
    obtain ⟨inside,outside⟩ := (board_split j.1 xs b).mp model
    exact ⟨(outside_agrees off).mp outside,b,off,inside⟩

theorem inspect_sat {j : Job} {t : Board} (found : inspect j = some t) : BoardSat t ↔ BoardSat j.1 := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,source⟩ := (inspect_exact found a).mp model
    exact ⟨b,source⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(inspect_exact found a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem inspect_size {j : Job} {t : Board} (found : inspect j = some t) :
    List.Sublist t.2 j.1.2 ∧ t.2.length < j.1.2.length ∧
      ∃ kept added : XORSAT.System, t.1 = kept ++ added ∧ List.Sublist kept j.1.1 ∧ added.length ≤ 16 ∧
        ∀ e ∈ added,e.vars.length ≤ 4 ∧ e.vars ⊆ pinNames j.2 := by
  obtain ⟨_,nonempty,rows,valid,rfl⟩ := inspect_data found
  let xs := privateNames (selected (qry j))
  obtain ⟨r,seen⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨listed,l,inRow,touch⟩ := mem_local.mp seen
  have hit : TwoTerminal.touches (privateNames (selected (qry j))) r = true :=
    (TwoTerminal.touches_iff ..).mpr ⟨l,inRow,touch⟩
  refine ⟨List.filter_sublist,?_,outsideEqs j.1.1 xs,render j.2 rows,rfl,List.filter_sublist,?_,fun e h => render_local h⟩
  · exact List.length_filter_lt_length_iff_exists.mpr ⟨r,listed,by simp [hit]⟩
  · simpa [render] using matchedRows_size valid

#print axioms reference_at_pins
#print axioms arm_accepts_exact
#print axioms table_projects
#print axioms matchedRows_semantics
#print axioms inspect_exact
#print axioms inspect_sat
#print axioms inspect_size

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint
