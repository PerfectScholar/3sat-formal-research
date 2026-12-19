import ResidualNonGrowingPivotLinearPacketCycles

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives

open Cslib.Logic.PL
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes

set_option maxHeartbeats 2600000

abbrev SignedEdge := Edge × Bool
abbrev Menu := SignedEdge × SignedEdge
abbrev Menus := List Menu
abbrev Pick := (Nat × Bool) × SignedEdge
abbrev Picks := List Pick

def readTest (l : ParityLiteral) : SignedEdge := ((l.1.headD 0,l.1.tail.headD 0),l.2)

def read (f : ParityCNF) : Menus :=
  f.map fun row => (readTest (row.headD ([],false)),readTest (row.tail.headD ([],false)))

def writeTest (s : SignedEdge) : ParityLiteral := ([s.1.1,s.1.2],s.2)

def write (ms : Menus) : ParityCNF := ms.map fun m => [writeTest m.1,writeTest m.2]

def paired (f : ParityCNF) : Prop := ∀ r ∈ f,r.length = 2 ∧ ∀ l ∈ r,l.1.length = 2

theorem read_exact {f : ParityCNF} (shape : paired f) : write (read f) = f := by
  unfold write read
  rw [List.map_map]
  conv_rhs => rw [← List.map_id f]
  apply List.map_congr_left
  intro r hr
  obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp (shape r hr).1
  obtain ⟨u,v,pNames⟩ := List.length_eq_two.mp ((shape _ hr).2 p (by simp))
  obtain ⟨x,y,qNames⟩ := List.length_eq_two.mp ((shape _ hr).2 q (by simp))
  obtain ⟨ps,b⟩ := p
  obtain ⟨qs,c⟩ := q
  cases pNames
  cases qNames
  rfl

def allEdges (ms : Menus) : List Edge := ms.flatMap fun m => [m.1.1,m.2.1]

private theorem write_supports (ms : Menus) :
    ((write ms).flatten.map Prod.fst) = (allEdges ms).map (fun e => [e.1,e.2]) := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    change [m.1.1.1,m.1.1.2] :: [m.2.1.1,m.2.1.2] :: (write rest).flatten.map Prod.fst =
      [m.1.1.1,m.1.1.2] :: [m.2.1.1,m.2.1.2] :: (allEdges rest).map (fun e => [e.1,e.2])
    rw [ih]

theorem read_nodup {f : ParityCNF} (shape : paired f) (unique : (f.flatten.map Prod.fst).Nodup) :
    (allEdges (read f)).Nodup := by
  apply List.Nodup.of_map (fun e => [e.1,e.2])
  rw [← write_supports,read_exact shape]
  exact unique

def bitAt (bs : List Bool) (i : Nat) : Bool := bs[i]?.getD false

def rowPick (b : Nat → Bool) (p : Menu × Nat) : Pick :=
  let bit := b p.2
  ((p.2,bit),if bit then p.1.2 else p.1.1)

def select (ms : Menus) (bs : List Bool) : Picks := ms.zipIdx.map (rowPick (bitAt bs))

def edges (ps : Picks) : List Edge := ps.map fun p => p.2.1

def Fits (ps : Picks) (a : Potential) : Prop := ∀ p ∈ ps, edgeBit a p.2.1 = p.2.2

private theorem selected_sublist (ms : Menus) (b : Nat → Bool) (start : Nat) :
    ((ms.zipIdx start).map ((fun p : Pick => p.2.1) ∘ rowPick b)).Sublist (allEdges ms) := by
  induction ms generalizing start with
  | nil => exact List.Sublist.refl []
  | cons m rest ih =>
    cases k : b start with
    | false =>
      simpa [rowPick,k,allEdges] using ((ih (start+1)).cons m.2.1).cons_cons m.1.1
    | true =>
      simpa [rowPick,k,allEdges] using ((ih (start+1)).cons_cons m.2.1).cons m.1.1

theorem selection_nodup {ms : Menus} (nd : (allEdges ms).Nodup) (bs : List Bool) :
    (edges (select ms bs)).Nodup := by
  unfold edges select
  rw [List.map_map]
  exact nd.sublist (selected_sublist ms (bitAt bs) 0)

private theorem write_eval (ms : Menus) (a : Potential) :
    parityEval (write ms) a = true ↔ ∀ m ∈ ms,edgeBit a m.1.1 = m.1.2 ∨ edgeBit a m.2.1 = m.2.2 := by
  simp [write,writeTest,edgeBit,parityEval,evalSupport,List.all_eq_true,Bool.add_eq_xor,Bool.or_eq_true]

theorem choice_exact (ms : Menus) (a : Potential) :
    parityEval (write ms) a = true ↔ ∃ bs : List Bool,Fits (select ms bs) a := by
  rw [write_eval]
  constructor
  · intro model
    let step (m : Menu) := !(edgeBit a m.1.1 == m.1.2)
    refine ⟨ms.map step,?_⟩
    intro p used
    obtain ⟨⟨m,i⟩,indexed,rfl⟩ := List.mem_map.mp used
    have check : bitAt (ms.map step) i = step m := by
      simp [bitAt,List.getElem?_map,List.mk_mem_zipIdx_iff_getElem?.mp indexed]
    have known := model m (List.fst_mem_of_mem_zipIdx indexed)
    by_cases left : edgeBit a m.1.1 = m.1.2
    · simp [rowPick,check,step,left]
    · have right := known.resolve_left left
      simpa [rowPick,check,step,left] using right
  · rintro ⟨bs,model⟩ m present
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp present
    have indexed := List.mk_mem_zipIdx_iff_getElem?.mpr read
    have fit := model (rowPick (bitAt bs) (m,i)) (List.mem_map_of_mem indexed)
    cases k : bitAt bs i
    · exact .inl (by simpa [rowPick,k] using fit)
    · exact .inr (by simpa [rowPick,k] using fit)

abbrev compiled (f : CNF Nat) : ParityCNF := Direct.compileRaw (PacketBarrier.raw f)

theorem compiled_choices {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : LinearPacket.SourceLinear f) :
    (allEdges (read (compiled f))).Nodup ∧
      ((∃ bs a,Fits (select (read (compiled f)) bs) a) ↔ f.NAESatisfiable) := by
  have sized := Direct.compile_shape (CanonicalResidual.NonGrowingPivot.Overlap.PairModes.extract (PacketBarrier.raw f))
  have exactRead := read_exact (f := compiled f) sized
  refine ⟨read_nodup sized (LinearPacket.direct_readOnce shape linear),?_⟩
  have raw := (Direct.compileRaw_exact _ (PacketBarrier.raw_recognized f shape)).trans (PacketBarrier.raw_sat f shape)
  constructor
  · rintro ⟨bs,a,fit⟩
    apply raw.mp
    refine ⟨a,?_⟩
    change parityEval (compiled f) a = true
    rw [← exactRead]
    exact (choice_exact _ a).mpr ⟨bs,fit⟩
  · intro model
    obtain ⟨a,fit⟩ := raw.mpr model
    change parityEval (compiled f) a = true at fit
    rw [← exactRead] at fit
    obtain ⟨bs,chosen⟩ := (choice_exact _ a).mp fit
    exact ⟨bs,a,chosen⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives
