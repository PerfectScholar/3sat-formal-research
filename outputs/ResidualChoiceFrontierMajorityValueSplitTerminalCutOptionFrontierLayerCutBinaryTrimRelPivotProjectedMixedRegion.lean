import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedMixedRegionTable

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion

open SignedSharing (Form Triple Source)
open Cslib.Logic.PL
open Ports (Names Ends)

private abbrev BoardClause := Cslib.Logic.PL.Clause Nat

def sees (inside : Names) (c : BoardClause) : Bool :=
  c.any fun l => inside.contains l.1

theorem sees_exact (inside : Names) (c : BoardClause) :
    sees inside c = true ↔ ∃ l ∈ c,l.1 ∈ inside := by
  simp only [sees,List.any_eq_true,List.contains_iff_mem]

def localBoard (s : State) (inside : Names) : CNF Nat := s.1.filter (sees inside)

def outerBoard (s : State) (inside : Names) : CNF Nat := s.1.filter fun c => !sees inside c

def edges (c : BoardClause) : Form := c.flatMap fun x => c.map fun y => (x.1,y.1,y.1)

def geometry (s : State) : Form := s.2 ++ s.1.flatMap edges

def ports (p : Ends) : Names := [p.1,p.2].dedup

theorem ports_small (p : Ends) : (ports p).length ≤ 2 :=
  (List.dedup_sublist _).length_le

theorem ports_exact (p : Ends) (v : Nat) : v ∈ ports p ↔ v = p.1 ∨ v = p.2 := by
  simp [ports]

def rawKeys (f : Form) (inside : Names) : Names :=
  (Pivot.names f).dedup.filter inside.contains

def packet (s : State) (p : Ends) (inside : Names) : Packet :=
  let raw := Ports.body s.2 inside
  ((localBoard s inside,raw),(ports p,rawKeys raw inside))

theorem cut_off {s : State} {p : Ends} {inside : Names}
    (part : inside ∈ Ports.parts (geometry s) p) {v : Nat} (seen : v ∈ ports p) : v ∉ inside := by
  intro claimed
  obtain ⟨_,l,r⟩ := Ports.parts_interior part claimed
  exact ((ports_exact ..).mp seen).elim l r

theorem raw_closed {s : State} {p : Ends} {inside : Names}
    (part : inside ∈ Ports.parts (geometry s) p) : Ports.Closed s.2 p inside := by
  intro r used x appears
  obtain ⟨old,touch⟩ := List.mem_filter.mp used
  exact Ports.parts_closed part r (List.mem_filter.mpr ⟨List.mem_append_left _ old,touch⟩) x appears

theorem board_closed {s : State} {p : Ends} {inside : Names}
    (part : inside ∈ Ports.parts (geometry s) p) {c : BoardClause} (localC : c ∈ localBoard s inside)
    {l : Literal Nat} (seen : l ∈ c) : l.1 ∈ inside ∨ l.1 ∈ ports p := by
  obtain ⟨old,checked⟩ := List.mem_filter.mp localC
  obtain ⟨k,used,touches⟩ := (sees_exact ..).mp checked
  let t : Triple := (k.1,l.1,l.1)
  have live : t ∈ geometry s := List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨c,old,List.mem_flatMap.mpr ⟨k,used,List.mem_map_of_mem seen⟩⟩)
  have localT : t ∈ Ports.body (geometry s) inside :=
    List.mem_filter.mpr ⟨live,(Ports.touches_exact ..).mpr ⟨k.1,by simp [t,Pivot.rowNames],touches⟩⟩
  exact (Ports.parts_closed part t localT l.1 (by simp [t,Pivot.rowNames])).imp_right
    (ports_exact ..).mpr

theorem packet_coverage {s : State} {p : Ends} {inside : Names}
    (part : inside ∈ Ports.parts (geometry s) p) :
    Pivot.names (packet s p inside).1.2 ⊆ alphabet (packet s p inside) := by
  intro x hx
  obtain ⟨r,localR,uses⟩ := List.mem_flatMap.mp hx
  rcases raw_closed part r localR x uses with inner | atPort
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_dedup.mpr hx,List.contains_iff_mem.mpr inner⟩)
  · exact List.mem_append_left _ ((ports_exact ..).mpr atPort)

def qualifies (limit : Nat) (s : State) (p : Ends) (inside : Names) : Bool :=
  !(packet s p inside).1.2.isEmpty && Decidable.decide ((packet s p inside).2.2.length ≤ limit)

def pairPick (limit : Nat) (s : State) (p : Ends) : Option (Ends × Names) :=
  ((Ports.parts (geometry s) p).find? (qualifies limit s p)).map (p,·)

def pick (limit : Nat) (s : State) : Option (Ends × Names) :=
  (RegionPeel.portPairs (Projected.keys s)).findSome? (pairPick limit s)

theorem pick_spec {limit : Nat} {s : State} {p : Ends} {inside : Names}
    (found : pick limit s = some (p,inside)) :
    inside ∈ Ports.parts (geometry s) p ∧
      (packet s p inside).1.2 ≠ [] ∧ (packet s p inside).2.2.length ≤ limit := by
  obtain ⟨pair,_,selection⟩ := List.exists_of_findSome?_eq_some found
  cases h : (Ports.parts (geometry s) pair).find? (qualifies limit s pair) with
  | none => simp [pairPick,h] at selection
  | some names =>
    have eq : (pair,names) = (p,inside) := by simpa [pairPick,h] using selection
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have check := List.find?_some h
    obtain ⟨live,small⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨List.mem_of_find?_eq_some h,by simpa using live,of_decide_eq_true small⟩

def replace (limit : Nat) (s : State) (p : Ends) (inside : Names) : State :=
  (outerBoard s inside ++ summary limit (packet s p inside),Ports.exterior s.2 inside)

private theorem outerClause_off {s : State} {inside : Names} {c : BoardClause} {lit : Literal Nat}
    (row : c ∈ outerBoard s inside) (name : lit ∈ c) : lit.1 ∉ inside := by
  intro bad
  have rejected := (List.mem_filter.mp row).2
  have hit := (sees_exact ..).mpr ⟨lit,name,bad⟩
  change !sees inside c = true at rejected
  simp [hit] at rejected

private theorem outerRow_off {s : State} {inside : Names} {r : Triple} {v : Nat}
    (row : r ∈ Ports.exterior s.2 inside) (name : v ∈ Pivot.rowNames r) : v ∉ inside := by
  intro bad
  have rejected := (List.mem_filter.mp row).2
  have hit := (Ports.touches_exact ..).mpr ⟨v,name,bad⟩
  change !Ports.touches inside r = true at rejected
  simp [hit] at rejected

theorem replace_exact {limit : Nat} {s : State} {p : Ends} {inside : Names}
    (width : Width s) (part : inside ∈ Ports.parts (geometry s) p)
    (small : (packet s p inside).2.2.length ≤ limit) (a : Nat → Bool) :
    Model (replace limit s p inside) a ↔
      ∃ b, (∀ x ∉ inside,b x = a x) ∧ Model s b := by
  have narrow : Width (packet s p inside).1 := fun c used => width c (List.mem_filter.mp used).1
  have info := summary_exact narrow (ports_small p) small (packet_coverage part) a
  constructor
  · rintro ⟨board,rows⟩
    change CNF.eval a (outerBoard s inside ++ summary limit (packet s p inside)) = true at board
    rw [CNF.eval_append,Bool.and_eq_true] at board
    obtain ⟨localA,⟨localF,localR⟩,atPorts⟩ := info.mp board.2
    let b (v : Nat) := if v ∈ inside then localA v else a v
    have off (v : Nat) (outside : v ∉ inside) : b v = a v := ite_eq_right outside
    have back (v : Nat) (h : v ∈ inside ∨ v ∈ ports p) : b v = localA v := by
      rcases h with held | endpoint
      · exact ite_eq_left held
      · exact (off v (cut_off part endpoint)).trans (atPorts v endpoint).symm
    refine ⟨b,off,(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro c original
      cases h : sees inside c with
      | false =>
        have outside : c ∈ outerBoard s inside := List.mem_filter.mpr ⟨original,by simp [h]⟩
        exact (Clause.eval_congr (fun l hl => off l.1 (outerClause_off outside hl))).trans
          ((CNF.eval_eq_true_iff ..).mp board.1 c outside)
      | true =>
        have live : c ∈ localBoard s inside := List.mem_filter.mpr ⟨original,h⟩
        exact (Clause.eval_congr (fun l hl => back l.1 (board_closed part live hl))).trans
          ((CNF.eval_eq_true_iff ..).mp localF c live)
    · intro r original
      cases h : Ports.touches inside r with
      | false =>
        have outside : r ∈ Ports.exterior s.2 inside := List.mem_filter.mpr ⟨original,by simp [h]⟩
        exact (Ports.row_congr (fun v hx => off v (outerRow_off outside hx))).mpr (rows r outside)
      | true =>
        have live : r ∈ Ports.body s.2 inside := List.mem_filter.mpr ⟨original,h⟩
        exact (Ports.row_congr (fun v hx => back v ((raw_closed part r live v hx).imp_right
          (ports_exact ..).mpr))).mpr (localR r live)
  · rintro ⟨b,agree,frame,body⟩
    have frameTrue := (CNF.eval_eq_true_iff ..).mp frame
    have localModel : Model (packet s p inside).1 b := by
      exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun c hc => frameTrue c (List.mem_filter.mp hc).1),
        fun r used => body r (List.mem_filter.mp used).1⟩
    have retained : (outerBoard s inside).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c used
      exact (Clause.eval_congr (fun l hl => (agree l.1 (outerClause_off used hl)).symm)).trans
        (frameTrue c (List.mem_filter.mp used).1)
    refine ⟨(CNF.eval_append ..).trans ?_,?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨retained,info.mpr
        ⟨b,localModel,fun v used => agree v (cut_off part used)⟩⟩
    · intro r used
      exact (Ports.row_congr (fun v hx => agree v (outerRow_off used hx))).mp
        (body r (List.mem_filter.mp used).1)

theorem replace_width {limit : Nat} {s : State} {p : Ends} {inside : Names} (width : Width s) :
    Width (replace limit s p inside) := by
  intro c used
  rcases List.mem_append.mp used with older | newer
  · exact width c (List.mem_filter.mp older).1
  · exact (table_rows newer).1.trans (ports_small p)

theorem replace_sat {limit : Nat} {s : State} {p : Ends} {inside : Names}
    (width : Width s) (part : inside ∈ Ports.parts (geometry s) p)
    (small : (packet s p inside).2.2.length ≤ limit) :
    Sat (replace limit s p inside) ↔ Sat s := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,whole⟩ := (replace_exact width part small a).mp model
    exact ⟨b,whole⟩
  · rintro ⟨b,model⟩
    exact ⟨b,(replace_exact width part small b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

def step (limit : Nat) (s : State) : State :=
  (pick limit s).elim s (fun p => replace limit s p.1 p.2)

theorem step_sat (limit : Nat) {s : State} (width : Width s) : Sat (step limit s) ↔ Sat s := by
  cases h : pick limit s with
  | none => simp [step,h]
  | some pair =>
    obtain ⟨p,inside⟩ := pair
    simp only [step,h,Option.elim_some]
    exact replace_sat width (pick_spec h).1 (pick_spec h).2.2

theorem step_width (limit : Nat) {s : State} (width : Width s) : Width (step limit s) := by
  cases h : pick limit s with
  | none => simpa only [step,h,Option.elim_none] using width
  | some pair => simpa only [step,h,Option.elim_some] using
      (replace_width (limit := limit) (p := pair.1) (inside := pair.2) width)

theorem step_strict {limit : Nat} {s : State} {hit : Ends × Names} (h : pick limit s = some hit) :
    (step limit s).2.length < s.2.length := by
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ (pick_spec h).2.1
  obtain ⟨member,touch⟩ := List.mem_filter.mp used
  rw [step,h,Option.elim_some,replace]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,member,by simp [touch]⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.MixedRegion
