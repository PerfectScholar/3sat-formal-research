import ResidualColourPaletteBoundaryCompactControls
import BinaryCoreBarrier

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.TernaryRelation

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open CrownSideRepair (boundary mem_boundary)
open CompactControls (independentClause trace ternaryPiece mem_ternary_piece mem_free_ternary_piece)
open SAT (literalVertex gadgetVertex)
open GuardedCoreProjection (Projects)
open BoundaryStates (MajorityClosed majority)

set_option maxRecDepth 6000
set_option maxHeartbeats 650000

private abbrev p : Input := compactInput independentClause
private abbrev left (j : Nat) : Nat := gadgetVertex 0 j 0
private abbrev right (j : Nat) : Nat := gadgetVertex 0 j 1
private abbrev out (j : Nat) : Nat := gadgetVertex 0 j 2
def port (i : Nat) : Nat := literalVertex independentClause (i,true)

private theorem extends_congr {q : Input} {r s : List Nat} (members : ∀ x,x ∈ r ↔ x ∈ s)
    (paint : Nat → Colour) : Extends q r paint ↔ Extends q s paint := by
  have border (x : Nat) : x ∈ boundary q.1 r ↔ x ∈ boundary q.1 s := by
    simp only [mem_boundary]
    constructor
    · rintro ⟨live,outside,y,inside,edge⟩
      exact ⟨live,(fun h => outside ((members x).mpr h)),y,(members y).mp inside,edge⟩
    · rintro ⟨live,outside,y,inside,edge⟩
      exact ⟨live,(fun h => outside ((members x).mp h)),y,(members y).mpr inside,edge⟩
  have nodes (x : Nat) : x ∈ (localGraph q r).1 ↔ x ∈ (localGraph q s).1 :=
    List.mem_append.trans ((or_congr (members x) (border x)).trans List.mem_append.symm)
  have transfer {fill : Nat → Colour} : Proper (localGraph q r) fill ↔ Proper (localGraph q s) fill := by
    constructor
    · intro good x hx y hy e
      have xr := (nodes x).mpr hx
      have yr := (nodes y).mpr hy
      exact good x xr y yr ((induced_adjacent xr yr).trans ((induced_adjacent hx hy).symm.trans e))
    · intro good x hx y hy e
      have xs := (nodes x).mp hx
      have ys := (nodes y).mp hy
      exact good x xs y ys ((induced_adjacent xs ys).trans ((induced_adjacent hx hy).symm.trans e))
  exact ⟨fun ⟨f,good,fit⟩ => ⟨f,transfer.mp good,fun x hx => fit x ((border x).mpr hx)⟩,
    fun ⟨f,good,fit⟩ => ⟨f,transfer.mpr good,fun x hx => fit x ((border x).mp hx)⟩⟩

private def borderNames : List Nat := [out 0,out 3,port 0,port 1,port 2]

private theorem border_spec (x : Nat) : x ∈ boundary p.1 trace ↔ x ∈ borderNames := by
  have forward : (boundary p.1 trace).all borderNames.contains = true := by decide +kernel
  have back : borderNames.all (boundary p.1 trace).contains = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp forward x h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp back x h)⟩

private def bitColour (flag : Bool) : Colour := if flag then 1 else 0

private theorem start_pin : pinned p (out 0) = some 1 := by decide +kernel
private theorem end_pin : pinned p (out 3) = some 0 := by decide +kernel
private theorem port_pins (i : Fin 3) : pinned p (port i.val) = none := by
  have checked : ∀ k : Fin 3,pinned p (port k.val) = none := by decide +kernel
  exact checked i

private theorem read_start (σ : Nat → Bool) : readPaint p σ (out 0) = 1 := by
  simp [readPaint,colourNumber,start_pin,tint]

private theorem read_end (σ : Nat → Bool) : readPaint p σ (out 3) = 0 := by
  simp [readPaint,colourNumber,end_pin,tint]

private theorem read_port (σ : Nat → Bool) (i : Fin 3) : readPaint p σ (port i) = bitColour (σ (port i)) := by
  cases hit : σ (port i) <;> simp [readPaint,colourNumber,port_pins i,hit,tint,bitColour]

private def leftColour (prev literal : Bool) : Colour :=
  if !prev then 1 else if !literal then 2 else 0

private def rightColour (prev literal : Bool) : Colour := if prev && !literal then 1 else 2

private def filled (b0 b1 b2 : Bool) (x : Nat) : Colour :=
  TileKeys.lookup 2
    [(out 0,1),
     (left 1,leftColour true b0),(right 1,rightColour true b0),(out 1,bitColour b0),
     (left 2,leftColour b0 b1),(right 2,rightColour b0 b1),(out 2,bitColour (b0 && b1)),
     (left 3,leftColour (b0 && b1) b2),(right 3,rightColour (b0 && b1) b2),
     (out 3,bitColour (b0 && b1 && b2)),
     (port 0,bitColour b0),(port 1,bitColour b1),(port 2,bitColour b2)] x

private theorem fills_check (b0 b1 b2 : Bool) :
    (localGraph p trace).2.all (fun e => filled b0 b1 b2 e.1 != filled b0 b1 b2 e.2) = true := by
  have checked : ∀ x y z : Bool,
      (localGraph p trace).2.all (fun e => filled x y z e.1 != filled x y z e.2) = true := by decide +kernel
  exact checked b0 b1 b2

private theorem fills_read (b0 b1 b2 : Bool) :
    filled b0 b1 b2 (out 0) = 1 ∧ filled b0 b1 b2 (out 3) = bitColour (b0 && b1 && b2) ∧
    filled b0 b1 b2 (port 0) = bitColour b0 ∧ filled b0 b1 b2 (port 1) = bitColour b1 ∧
    filled b0 b1 b2 (port 2) = bitColour b2 := by
  have checked : ∀ x y z : Bool,filled x y z (out 0) = 1 ∧ filled x y z (out 3) = bitColour (x && y && z) ∧
      filled x y z (port 0) = bitColour x ∧ filled x y z (port 1) = bitColour y ∧
      filled x y z (port 2) = bitColour z := by decide +kernel
  exact checked b0 b1 b2

private theorem trace_fills (σ : Nat → Bool) (someTrue : σ (port 0) = false ∨ σ (port 1) = false ∨ σ (port 2) = false) :
    Extends p trace (readPaint p σ) := by
  let x := σ (port 0)
  let y := σ (port 1)
  let z := σ (port 2)
  let fill := filled x y z
  have edge {e : Edge} (he : e ∈ (localGraph p trace).2) : fill e.1 ≠ fill e.2 :=
    bne_iff_ne.mp (List.all_eq_true.mp (fills_check x y z) _ he)
  refine ⟨fill,fun _ _ _ _ hit => (adjacent_iff.mp hit).elim edge (fun e => (edge e).symm),?_⟩
  intro v hv
  have present := (border_spec v).mp hv
  obtain ⟨start,stop,p0,p1,p2⟩ := fills_read x y z
  have carry : (x && y && z) = false := by
    rcases someTrue with h | h | h <;> simp [x,y,z,h]
  simp only [borderNames,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact start.trans (read_start σ).symm
  · exact (stop.trans (by rw [carry]; rfl)).trans (read_end σ).symm
  · exact p0.trans (read_port σ 0).symm
  · exact p1.trans (read_port σ 1).symm
  · exact p2.trans (read_port σ 2).symm

private theorem false_inputs_force_false {x y z : Colour} :
    x ≠ 1 → y ≠ 1 → x ≠ y → y ≠ z → z ≠ x → z = 1 := by
  have checked : ∀ a b c : Colour,a ≠ 1 → b ≠ 1 → a ≠ b → b ≠ c → c ≠ a → c = 1 := by decide +kernel
  exact checked x y z

private theorem stages_present (i : Fin 3) :
    (SAT.stageEdges independentClause 0 i.val (i.val,true)).all (localGraph p trace).2.contains = true := by
  have checked : ∀ j : Fin 3,
      (SAT.stageEdges independentClause 0 j.val (j.val,true)).all (localGraph p trace).2.contains = true := by
    decide +kernel
  exact checked i

private theorem next_false {fill : Nat → Colour} (proper : Proper (localGraph p trace) fill) (i : Fin 3)
    (prev : fill (out i.val) = 1) (arg : fill (port i.val) = 1) :
    fill (out (i.val+1)) = 1 := by
  have all {x y : Nat} (he : (x,y) ∈ SAT.stageEdges independentClause 0 i.val (i.val,true)) :
      fill x ≠ fill y := by
    have present : (x,y) ∈ (localGraph p trace).2 :=
      List.contains_iff_mem.mp (List.all_eq_true.mp (stages_present i) (x,y) he)
    obtain ⟨a,b⟩ := OnePortPeel.induced_scope p.1 (trace ++ boundary p.1 trace) _ present
    exact proper _ a _ b (adjacent_iff.mpr (.inl present))
  apply false_inputs_force_false (x := fill (left (i.val+1))) (y := fill (right (i.val+1)))
  · rw [← prev]
    exact all (by simp [SAT.stageEdges])
  · rw [← arg]
    exact all (by simp [SAT.stageEdges,port])
  · exact all (by simp [SAT.stageEdges])
  · exact all (by simp [SAT.stageEdges])
  · exact all (by simp [SAT.stageEdges])

private theorem rejects_all_false (σ : Nat → Bool)
    (x : σ (port 0) = true) (y : σ (port 1) = true) (z : σ (port 2) = true) :
    ¬ Extends p trace (readPaint p σ) := by
  rintro ⟨fill,proper,fit⟩
  have start : fill (out 0) = 1 := (fit _ ((border_spec _).mpr List.mem_cons_self)).trans (read_start σ)
  have stop : fill (out 3) = 0 :=
    (fit _ ((border_spec _).mpr (List.mem_cons_of_mem _ List.mem_cons_self))).trans (read_end σ)
  have lit0 : fill (port 0) = 1 :=
    (fit _ ((border_spec _).mpr (by simp [borderNames]))).trans ((read_port σ 0).trans (by simp [x,bitColour]))
  have lit1 : fill (port 1) = 1 :=
    (fit _ ((border_spec _).mpr (by simp [borderNames]))).trans ((read_port σ 1).trans (by simp [y,bitColour]))
  have lit2 : fill (port 2) = 1 :=
    (fit _ ((border_spec _).mpr (by simp [borderNames]))).trans ((read_port σ 2).trans (by simp [z,bitColour]))
  have step1 := next_false proper 0 start lit0
  have step2 := next_false proper 1 step1 lit1
  have step3 := next_false proper 2 step2 lit2
  exact (by decide : (0 : Colour) ≠ 1) (stop.symm.trans step3)

def observedClause : CNF Nat := regionRows 8 3 p ternaryPiece

theorem observed_clause_exact (σ : Nat → Bool) :
    observedClause.eval σ = true ↔ σ (port 0) = false ∨ σ (port 1) = false ∨ σ (port 2) = false := by
  have width : ∀ row ∈ independentClause,row.length ≤ 3 := by simp [independentClause]
  have fits := CompactGeometry.compact_capacity width CompactControls.piece_counts.1
  change (regionRows 8 3 p ternaryPiece).eval σ = true ↔ _
  rw [region_rows_exact 8 3 p σ ternaryPiece fits,extends_congr mem_ternary_piece]
  refine ⟨fun good => ?_,trace_fills σ⟩
  by_contra bad
  have all : σ (port 0) = true ∧ σ (port 1) = true ∧ σ (port 2) = true := by simpa using bad
  exact rejects_all_false σ all.1 all.2.1 all.2.2 good

def singleRow : CNF Nat := [[(port 0,false),(port 1,false),(port 2,false)]]

theorem single_row_exact (σ : Nat → Bool) : observedClause.eval σ = singleRow.eval σ := by
  apply Bool.eq_iff_iff.mpr
  rw [observed_clause_exact]
  simp [singleRow,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem all_binary_boundary_tests_extend {xs : List Nat}
    (width : xs.length ≤ 2) (σ : Nat → Bool) :
    ∃ model : Nat → Bool,observedClause.eval model = true ∧ ∀ v ∈ xs,model v = σ v := by
  have three : ([port 0,port 1,port 2] : List Nat).Nodup := by decide
  have missing : ∃ v ∈ ([port 0,port 1,port 2] : List Nat),v ∉ xs := by
    by_contra no
    have h := three.length_le_of_subset (show ([port 0,port 1,port 2] : List Nat) ⊆ xs from by
      intro v hv
      by_contra off
      exact no ⟨v,hv,off⟩)
    change 3 ≤ xs.length at h
    omega
  obtain ⟨v,present,outside⟩ := missing
  let paint : Nat → Bool := fun x => if x = v then false else σ x
  refine ⟨paint,(observed_clause_exact paint).mpr ?_,?_⟩
  · rcases List.mem_cons.mp present with rfl | h
    · exact .inl (by simp [paint])
    rcases List.mem_pair.mp h with rfl | rfl
    · exact .inr (.inl (by simp [paint]))
    · exact .inr (.inr (by simp [paint]))
  · intro x hx
    have ne : x ≠ v := fun h => outside (h ▸ hx)
    simp [paint,ne]

private def oneFalse (i : Nat) (x : Nat) : Bool := x != port i

theorem observed_clause_not_majority_closed : ¬ MajorityClosed (fun σ => observedClause.eval σ = true) := by
  intro closed
  have a := (observed_clause_exact (oneFalse 0)).mpr (.inl (by simp [oneFalse]))
  have b := (observed_clause_exact (oneFalse 1)).mpr (.inr (.inl (by simp [oneFalse])))
  have c := (observed_clause_exact (oneFalse 2)).mpr (.inr (.inr (by simp [oneFalse])))
  have model := closed _ _ _ a b c
  have bad := (observed_clause_exact _).mp model
  have checked : ∀ i : Fin 3,majority (oneFalse 0 (port i)) (oneFalse 1 (port i)) (oneFalse 2 (port i)) = true := by
    decide +kernel
  change (majority (oneFalse 0 (port 0)) (oneFalse 1 (port 0)) (oneFalse 2 (port 0)) = false) ∨
    (majority (oneFalse 0 (port 1)) (oneFalse 1 (port 1)) (oneFalse 2 (port 1)) = false) ∨
    (majority (oneFalse 0 (port 2)) (oneFalse 1 (port 2)) (oneFalse 2 (port 2)) = false) at bad
  rcases bad with h | h | h
  · exact (by decide : true ≠ false) ((checked (0 : Fin 3)).symm.trans h)
  · exact (by decide : true ≠ false) ((checked (1 : Fin 3)).symm.trans h)
  · exact (by decide : true ≠ false) ((checked (2 : Fin 3)).symm.trans h)

theorem no_exact_binary_projection (f : CNF Nat) (width : ∀ clause ∈ f,clause.length ≤ 2) :
    ¬ ∀ σ,observedClause.eval σ = true ↔ Projects f (free p (boundary p.1 ternaryPiece)) σ := by
  intro exactness
  apply observed_clause_not_majority_closed
  intro a b c ha hb hc
  exact (exactness _).mpr (BinaryCoreSummary.projected_majority f (free p (boundary p.1 ternaryPiece))
    width a b c ((exactness _).mp ha) ((exactness _).mp hb) ((exactness _).mp hc))

def flipThird (σ : Nat → Bool) (v : Nat) : Bool :=
  if v = port 2 then !σ v else σ v

def jointBinary : CNF Nat := [[(port 0,false),(port 1,false)]]

theorem flipped_third_joint_binary (σ : Nat → Bool) :
    (observedClause.eval σ = true ∧ observedClause.eval (flipThird σ) = true) ↔ jointBinary.eval σ = true := by
  have zeroOff : port 0 ≠ port 2 := by decide
  have oneOff : port 1 ≠ port 2 := by decide
  rw [observed_clause_exact,observed_clause_exact]
  simp only [flipThird,zeroOff,oneOff,ite_false,ite_true]
  cases x : σ (port 0) <;> cases y : σ (port 1) <;> cases z : σ (port 2) <;>
    simp [jointBinary,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y]

end CanonicalResidual.ColourApexFold.PaletteBoundary.TernaryRelation
