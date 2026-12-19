import ResidualChoiceFrontierMajorityValueSplitTerminalCutPorts

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports

open Merge (Edges Arc Walk connected connected_exact)
open SignedSharing (Form Triple Source rowHolds)

def rotate (r : Triple) : Triple := (r.2.1,r.1,r.2.2)

def primal (f : Form) : Edges := support (f ++ f.map rotate)

theorem primal_link {f : Form} {r : Triple} (used : r ∈ f) {x y : Nat}
    (hx : x ∈ Pivot.rowNames r) (hy : y ∈ Pivot.rowNames r) (apart : x ≠ y) :
    Arc (primal f) x y := by
  have direct := Branch.forkEdges (List.mem_append_left (f.map rotate) used)
  have swap := Branch.forkEdges (List.mem_append_right f (List.mem_map_of_mem (f := rotate) used))
  have yz : r.2.1 ≠ r.2.2 → Arc (primal f) r.2.1 r.2.2 := swap.2
  simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (apart rfl).elim
  · exact direct.1 apart
  · exact direct.2 apart
  · exact (direct.1 apart.symm).symm
  · exact (apart rfl).elim
  · exact yz apart
  · exact (direct.2 apart.symm).symm
  · exact (yz apart.symm).symm
  · exact (apart rfl).elim

def interiorGraph (f : Form) (ports : Ends) : Edges :=
  Branch.withoutVertex (Branch.withoutVertex (primal f) ports.1) ports.2

def interiorNames (f : Form) (ports : Ends) : Names :=
  (Pivot.names f).filter fun v => !isPort ports v

theorem mem_interiorNames {f : Form} {ports : Ends} {x : Nat} :
    x ∈ interiorNames f ports ↔ x ∈ Pivot.names f ∧ x ≠ ports.1 ∧ x ≠ ports.2 := by
  simp only [interiorNames,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,isPort_exact,not_or]

def flood (g : Edges) (available : Names) (seed : Nat) : Names :=
  available.filter (connected g seed)

theorem flood_exact {g : Edges} {available : Names} {seed x : Nat} :
    x ∈ flood g available seed ↔ x ∈ available ∧ Walk g seed x := by
  simp only [flood,List.mem_filter,connected_exact]

theorem flood_same {g : Edges} {available : Names} {x y : Nat} (joined : Walk g x y) :
    flood g available x = flood g available y := by
  apply List.filter_congr
  intro v _
  exact Bool.eq_iff_iff.mpr (by
    rw [connected_exact,connected_exact]
    exact ⟨fun h => (walk_reverse joined).trans h,fun h => joined.trans h⟩)

def parts (f : Form) (ports : Ends) : List Names :=
  let keys := interiorNames f ports
  let g := interiorGraph f ports
  (keys.map (flood g keys)).dedup

theorem parts_exact {f : Form} {ports : Ends} {inside : Names} :
    inside ∈ parts f ports ↔ ∃ x ∈ interiorNames f ports,
      flood (interiorGraph f ports) (interiorNames f ports) x = inside := by
  simp only [parts,List.mem_dedup,List.mem_map]

theorem parts_disjoint {f : Form} {ports : Ends} {a b : Names} {x : Nat}
    (ha : a ∈ parts f ports) (hb : b ∈ parts f ports) (xa : x ∈ a) (xb : x ∈ b) :
    a = b := by
  obtain ⟨u,_,rfl⟩ := parts_exact.mp ha
  obtain ⟨v,_,rfl⟩ := parts_exact.mp hb
  exact flood_same ((flood_exact.mp xa).2.trans (walk_reverse (flood_exact.mp xb).2))

theorem parts_interior {f : Form} {ports : Ends} {inside : Names} {x : Nat}
    (present : inside ∈ parts f ports) (insideName : x ∈ inside) :
    x ∈ Pivot.names f ∧ x ≠ ports.1 ∧ x ≠ ports.2 := by
  obtain ⟨u,_,rfl⟩ := parts_exact.mp present
  exact mem_interiorNames.mp (flood_exact.mp insideName).1

theorem part_of_name {f : Form} {ports : Ends} {x : Nat} (hx : x ∈ interiorNames f ports) :
    ∃ inside ∈ parts f ports,x ∈ inside :=
  ⟨_,parts_exact.mpr ⟨x,hx,rfl⟩,flood_exact.mpr ⟨hx,.refl⟩⟩

theorem parts_closed {f : Form} {ports : Ends} {inside : Names} (present : inside ∈ parts f ports) :
    Closed f ports inside := by
  intro r live y hy
  obtain ⟨inF,touched⟩ := List.mem_filter.mp live
  obtain ⟨x,hx,insideX⟩ := (touches_exact ..).mp touched
  by_cases off1 : y = ports.1
  · exact .inr (.inl off1)
  by_cases off2 : y = ports.2
  · exact .inr (.inr off2)
  apply Or.inl
  by_cases same : x = y
  · exact same ▸ insideX
  obtain ⟨_,xoff1,xoff2⟩ := parts_interior present insideX
  have arc : Arc (interiorGraph f ports) x y := (primal_link inF hx hy same).imp
    (fun arc => Branch.mem_withoutVertex.mpr
      ⟨Branch.mem_withoutVertex.mpr ⟨arc,xoff1,off1⟩,xoff2,off2⟩)
    (fun arc => Branch.mem_withoutVertex.mpr
      ⟨Branch.mem_withoutVertex.mpr ⟨arc,off1,xoff1⟩,off2,xoff2⟩)
  obtain ⟨seed,_,rfl⟩ := parts_exact.mp present
  have yAvailable : y ∈ interiorNames f ports := mem_interiorNames.mpr
    ⟨List.mem_flatMap.mpr ⟨r,inF,hy⟩,off1,off2⟩
  exact flood_exact.mpr ⟨yAvailable,(flood_exact.mp insideX).2.tail arc⟩

def ground (f : Form) (ports : Ends) : Form :=
  f.filter fun r => (Pivot.rowNames r).all (isPort ports)

def portValue (ports : Ends) (x : Nat) : Bool := x == ports.1

private theorem portValue_second {p : Ends} (apart : p.1 ≠ p.2) : portValue p p.2 = false :=
  Bool.eq_false_iff.mpr (fun hit => apart (beq_iff_eq.mp hit).symm)

def rowEval (r : Triple) (a : Nat → Bool) : Bool :=
  a r.1 == a r.2.1 || a r.1 == a r.2.2

theorem rowEval_exact (r : Triple) (a : Nat → Bool) :
    rowEval r a = true ↔ rowHolds r a := by
  simp only [rowEval,rowHolds,Bool.or_eq_true,beq_iff_eq]

def groundCheck (f : Form) (ports : Ends) : Bool :=
  (ground f ports).all fun r => rowEval r (portValue ports)

theorem groundCheck_exact (f : Form) (ports : Ends) :
    groundCheck f ports = true ↔ Source (ground f ports) (portValue ports) := by
  simp only [groundCheck,List.all_eq_true,Source,rowEval_exact]

set_option maxHeartbeats 1400000 in
theorem components_exact (q : Query) :
    Pinned q ↔ q.2.1 ≠ q.2.2 ∧ groundCheck q.1 q.2 = true ∧
      ∀ inside ∈ parts q.1 q.2,Pinned (body q.1 inside,q.2) := by
  classical
  constructor
  · rintro ⟨b,model,lo,hi⟩
    have sep : q.2.1 ≠ q.2.2 := fun h => by rw [h,hi] at lo; contradiction
    refine ⟨sep,(groundCheck_exact ..).mpr ?_,?_⟩
    · intro r used
      obtain ⟨original,onlyPorts⟩ := List.mem_filter.mp used
      apply (row_congr (a := b) ?_).mp (model r original)
      intro x hx
      rcases (isPort_exact ..).mp (List.all_eq_true.mp onlyPorts x hx) with rfl | rfl
      · simpa [portValue] using lo
      · exact hi.trans (portValue_second sep).symm
    · intro inside _
      exact ⟨b,fun r hr => model r (List.mem_filter.mp hr).1,lo,hi⟩
  · rintro ⟨sep,base,localSolves⟩
    choose hue works first second using localSolves
    let owner (x : Nat) := ∃ inside ∈ parts q.1 q.2,x ∈ inside
    let b (x : Nat) := if h : owner x then hue h.choose h.choose_spec.1 x else portValue q.2 x
    have current (inside : Names) (live : inside ∈ parts q.1 q.2) (x : Nat) (atInside : x ∈ inside) :
        b x = hue inside live x := by
      have h : owner x := ⟨inside,live,atInside⟩
      have same := parts_disjoint h.choose_spec.1 live h.choose_spec.2 atInside
      simp only [b,dite_eq_left h]
      congr 1
    have low : b q.2.1 = true := by
      have no : ¬ owner q.2.1 := fun ⟨p,live,used⟩ => (parts_interior live used).2.1 rfl
      simp [b,no,portValue]
    have high : b q.2.2 = false := by
      have no : ¬ owner q.2.2 := fun ⟨p,live,used⟩ => (parts_interior live used).2.2 rfl
      simp [b,no,portValue,sep.symm]
    refine ⟨b,fun r hr => ?_,low,high⟩
    by_cases onlyPorts : (Pivot.rowNames r).all (isPort q.2) = true
    · have source := (groundCheck_exact ..).mp base
      apply (row_congr (a := b) (b := portValue q.2) ?_).mpr (source r (List.mem_filter.mpr ⟨hr,onlyPorts⟩))
      intro x hx
      rcases (isPort_exact ..).mp (List.all_eq_true.mp onlyPorts x hx) with rfl | rfl
      · simpa [portValue] using low
      · exact high.trans (portValue_second sep).symm
    · have existsInterior : ∃ x ∈ Pivot.rowNames r,¬ isPort q.2 x = true := by
        simpa only [List.all_eq_true,not_forall,exists_prop] using onlyPorts
      obtain ⟨x,hx,off⟩ := existsInterior
      have sx : x ∈ interiorNames q.1 q.2 :=
        List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r,hr,hx⟩,by simpa only [Bool.not_eq_true',Bool.eq_false_iff] using off⟩
      obtain ⟨inside,live,hit⟩ := part_of_name sx
      have regionRow : r ∈ body q.1 inside := List.mem_filter.mpr ⟨hr,(touches_exact ..).mpr ⟨x,hx,hit⟩⟩
      apply (row_congr (a := b) (b := hue inside live) ?_).mpr (works inside live r regionRow)
      intro y hy
      rcases parts_closed live r regionRow y hy with internal | rfl | rfl
      · exact current inside live y internal
      · exact low.trans (first inside live).symm
      · exact high.trans (second inside live).symm

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports
