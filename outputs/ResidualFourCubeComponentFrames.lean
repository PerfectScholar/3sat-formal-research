import ResidualFourCubePackedCoverNative
import ResidualPhaseComponentWidthNative

/-! Preserve one shared four-phase choice while factoring refinements of the exterior frame. -/
namespace CanonicalResidual.FourCube.ComponentFrames

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits)
open ConsequenceClosure (signedNames_mem shortWords mem_shortWords)
open Context (Binary)
open Guarded (Query alphabet)
open Unate (Phases)
local notation "opposite" => Unate.flip
local notation "partNames" => Unate.names

abbrev Table := List Nat × List (CNF Nat)
abbrev Board := Bool × List Table
abbrev Prepared := Clause Nat × Quad × Board

def frame (q : Query) : Phases := (q.1,q.2.1)

def parts (q : Query) : List Phases := Component.discover (frame q)

def noEmpty (p : Phases) : Bool := !p.1.contains [] && !p.2.contains []

def clip (s : List Nat) (pins : Clause Nat) : Clause Nat := pins.filter fun l => s.contains l.1

def consistent (pins : Clause Nat) : Bool := pins.all fun l => !pins.contains (opposite l)

theorem consistent_exact (pins : Clause Nat) : consistent pins = true ↔ ∃ a : Nat → Bool,Fits a pins := by
  simp only [consistent,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro seen
    refine ⟨fun v => pins.contains (v,true),?_⟩
    rintro ⟨v,b⟩ used
    cases b
    · exact Bool.eq_false_iff.mpr (seen _ used)
    · exact List.contains_iff_mem.mpr used
  · rintro ⟨a,fit⟩ ⟨v,b⟩ used against
    have f := fit (v,b) used
    have g := fit (opposite (v,b)) (List.contains_iff_mem.mp against)
    cases b <;> simp [Unate.flip,f] at g

private theorem clip_fits (s : List Nat) (pins : Clause Nat) (a : Nat → Bool) :
    Fits a (clip s pins) ↔ ∀ l ∈ pins,l.1 ∈ s → a l.1 = l.2 := by
  simp only [Fits,clip,List.mem_filter,List.contains_iff_mem,and_imp]

private theorem side_members {p : Phases} (b : Bool) {r : Clause Nat}
    (used : r ∈ Component.side p b) : r ∈ Component.union p := by
  cases b
  · exact List.mem_append_left _ used
  · exact List.mem_append_right _ used

private theorem side_slice (p : Phases) (s : List Nat) (b : Bool) :
    Component.side (Component.slice p s) b = TwoTerminal.localRows (Component.side p b) s := by
  cases b <;> rfl

private theorem side_pieces {p : Phases} (ne : noEmpty p = true) (b : Bool)
    (a : Nat → Bool) : (Component.side p b).eval a = true ↔
      ∀ u ∈ Component.discover p,(Component.side u b).eval a = true := by
  have no : ([] : Clause Nat) ∉ Component.side p b := by
    have both : ([] : Clause Nat) ∉ p.1 ∧ ([] : Clause Nat) ∉ p.2 := by
      simpa [noEmpty] using ne
    cases b
    · exact both.1
    · exact both.2
  constructor
  · intro good u hu
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hu
    rw [side_slice]
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp good r (TwoTerminal.mem_local.mp hr).1
  · intro each
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (fun h => no (h ▸ hr))
    have live := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,side_members b hr,l.2,hl⟩)
    let s := Component.zone (Component.union p) (Component.links (Component.union p)) l.1
    have offer : Component.slice p s ∈ Component.discover p := List.mem_map_of_mem (Component.zone_in_zones live)
    have localHit : r ∈ TwoTerminal.localRows (Component.side p b) s :=
      TwoTerminal.mem_local.mpr ⟨hr,l,hl,Component.zone_seed live⟩
    have yes := each _ offer
    rw [side_slice] at yes
    exact (CNF.eval_eq_true_iff ..).mp yes r localHit

private theorem eval_on_names (p : Phases) (b : Bool) {a x : Nat → Bool}
    (agree : ∀ v ∈ partNames p,a v = x v) : (Component.side p b).eval a = (Component.side p b).eval x :=
  CNF.eval_congr (fun _ hv => agree _ (Component.name_side hv))

theorem glue_clipped {ps : List Phases} (disjoint : Component.DisjointBoard ps)
    {pins : Clause Nat} (consistentPins : ∃ d : Nat → Bool,Fits d pins)
    (each : ∀ u ∈ ps,∃ a : Nat → Bool,u.1.eval a = true ∧ u.2.eval a = true ∧ Fits a (clip (partNames u) pins)) :
    ∃ a : Nat → Bool,(∀ u ∈ ps,u.1.eval a = true ∧ u.2.eval a = true) ∧ Fits a pins := by
  classical
  obtain ⟨d,hd⟩ := consistentPins
  have local_same (u : Phases) (a x : Nat → Bool) (same : ∀ v ∈ partNames u,a v = x v)
      (hx : u.1.eval x = true ∧ u.2.eval x = true ∧ Fits x (clip (partNames u) pins)) :
      u.1.eval a = true ∧ u.2.eval a = true ∧ Fits a (clip (partNames u) pins) := by
    refine ⟨(eval_on_names u false same).trans hx.1,(eval_on_names u true same).trans hx.2.1,?_⟩
    apply (clip_fits ..).mpr
    intro l hl hv
    exact (same _ hv).trans ((clip_fits ..).mp hx.2.2 l hl hv)
  obtain ⟨x,hx⟩ := Component.glue disjoint
    (fun u a => u.1.eval a = true ∧ u.2.eval a = true ∧ Fits a (clip (partNames u) pins))
    (fun u _ a b same h => local_same u a b same h) each
  let allNames := ps.flatMap partNames
  let a (v : Nat) : Bool := if v ∈ allNames then x v else d v
  refine ⟨a,fun u hu => ?_,?_⟩
  · have good := local_same u a x (fun v hv => by
      have used : v ∈ allNames := List.mem_flatMap.mpr ⟨u,hu,hv⟩
      simp [a,used]) (hx u hu)
    exact ⟨good.1,good.2.1⟩
  · intro l used
    by_cases whereAt : l.1 ∈ allNames
    · obtain ⟨u,hu,inside⟩ := List.mem_flatMap.mp whereAt
      simpa only [a,whereAt,ite_true] using (clip_fits ..).mp (hx u hu).2.2 l used inside
    · simpa only [a,whereAt,ite_false] using hd l used

def localQuery (p : Phases) : Query := (p.1,p.2,([],[],[],[]))

def localInput (p : Phases) : PackedCover.Input := (localQuery p,PackedCover.transversal p.2)

def table (p : Phases) : Table := (partNames p,(PackedCover.tables (localInput p)).2.1)

def localCheck (t : Table) (pins : Clause Nat) : Bool :=
  let relevant := clip t.1 pins
  t.2.any fun book => !BinaryAffine.blocked book relevant

private theorem local_scope {p : Phases} {v : Nat} (h : v ∈ partNames p) :
    v ∈ Guarded.scope (localQuery p) := by
  obtain ⟨b,used⟩ := Component.in_names.mp h
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp used
  apply CNF.mem_distinctVars.mpr
  apply CNF.mem_vars.mpr
  refine ⟨r,?_,s,hl⟩
  cases b
  · exact List.mem_append_left _ hr
  · exact List.mem_append_right _ (List.mem_append_left _ hr)

theorem local_exact {p : Phases} (thin : PackedCover.shape (localInput p) = true)
    (enough : PackedCover.room (localInput p) = true) (pins : Clause Nat) :
    localCheck (table p) pins = true ↔
      ∃ a : Nat → Bool,p.1.eval a = true ∧ p.2.eval a = true ∧ Fits a (clip (partNames p) pins) := by
  let i := localInput p
  let relevant := clip (partNames p) pins
  have inScope : ∀ l ∈ relevant,opposite l ∈ alphabet (localQuery p) := by
    intro l hl
    exact signedNames_mem.mpr (local_scope (List.contains_iff_mem.mp (List.mem_filter.mp hl).2))
  have cap : 2^i.2.length ≤ PackedCover.budget p.2 := of_decide_eq_true enough
  change ((PackedCover.words i).map (fun w => BinaryAffine.summary (PackedCover.phase (i,w)) (alphabet i.1))).any
    (fun book => !BinaryAffine.blocked book relevant) = true ↔ _
  simp only [List.any_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨book,inBook,ok⟩
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp inBook
    obtain ⟨a,model,fit⟩ := (ChoicePath.unblocked_iff (PackedCover.phase_width thin w) inScope).mp ok
    obtain ⟨base,_,wide⟩ := (PackedCover.phase_exact ..).mp model
    exact ⟨a,base,wide,fit⟩
  · rintro ⟨a,base,wide,fit⟩
    have listed : i.2.filter a ∈ PackedCover.words i := PinSummary.ExteriorScope.interior_exact cap a
    have pinsOK (v : Nat) (hv : v ∈ i.2) : a v = (i.2.filter a).contains v := by
      cases q : a v <;> simp [List.mem_filter,hv,q]
    exact ⟨_,List.mem_map_of_mem listed,(ChoicePath.unblocked_iff (PackedCover.phase_width thin _) inScope).mpr
      ⟨a,(PackedCover.phase_exact ..).mpr ⟨base,pinsOK,wide⟩,fit⟩⟩

def board (p : Phases × List Phases) : Board :=
  if noEmpty p.1 then (true,p.2.map table) else (false,[])

def allows (p : Board × Clause Nat) : Bool :=
  p.1.1 && (consistent p.2 && p.1.2.all (fun t => localCheck t p.2))

theorem feasibility_of_parts (q : Query) (pins : Clause Nat) :
    (noEmpty (frame q) = true ∧ (∃ d : Nat → Bool,Fits d pins) ∧
      ∀ u ∈ parts q,∃ a : Nat → Bool,
        u.1.eval a = true ∧ u.2.eval a = true ∧ Fits a (clip (partNames u) pins)) ↔
      ∃ a : Nat → Bool,q.1.eval a = true ∧ q.2.1.eval a = true ∧ Fits a pins := by
  constructor
  · rintro ⟨ne,compatible,each⟩
    obtain ⟨a,sides,fit⟩ := glue_clipped (Component.discover_disjoint (frame q)) compatible each
    exact ⟨a,(side_pieces ne false a).mpr (fun u hu => (sides u hu).1),
      (side_pieces ne true a).mpr (fun u hu => (sides u hu).2),fit⟩
  · rintro ⟨a,b,g,fit⟩
    have notEmpty (f : CNF Nat) (ok : f.eval a = true) : ([] : Clause Nat) ∉ f := by
      intro listed
      have impossible := (CNF.eval_eq_true_iff ..).mp ok [] listed
      simp at impossible
    have ne : noEmpty (frame q) = true := by simp [noEmpty,frame,notEmpty _ b,notEmpty _ g]
    exact ⟨ne,⟨a,fit⟩,fun u hu => ⟨a,(side_pieces ne false a).mp b u hu,
      (side_pieces ne true a).mp g u hu,(clip_fits ..).mpr (fun l hl _ => fit l hl)⟩⟩

theorem allows_exact (q : Query) (pins : Clause Nat)
    (ready : ∀ u ∈ parts q,PackedCover.shape (localInput u) = true ∧ PackedCover.room (localInput u) = true) :
    allows (board (frame q,parts q),pins) = true ↔
      ∃ a : Nat → Bool,q.1.eval a = true ∧ q.2.1.eval a = true ∧ Fits a pins := by
  rw [← feasibility_of_parts q pins]
  cases ne : noEmpty (frame q)
  · simp [allows,board,ne]
  · simp only [allows,board,ne,ite_true,Bool.true_and,Bool.and_eq_true,List.all_eq_true,List.forall_mem_map,
      eq_self,true_and]
    exact and_congr (consistent_exact _) (forall_congr' fun u => imp_congr_right fun hu =>
      local_exact (ready u hu).1 (ready u hu).2 _)

end CanonicalResidual.FourCube.ComponentFrames
