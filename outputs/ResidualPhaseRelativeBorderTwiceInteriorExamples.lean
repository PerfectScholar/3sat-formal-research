import ResidualPhaseRelativeBorderTwiceInteriorRun
import ResidualPhaseRelativeBorderNeutralCycleExamples

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.TwiceInterior

open Cslib.Logic.PL
open NeutralCycle (Gate rows)

theorem twice_used_coloring (edges : NAE.Hypergraph) (uniform : NAE.ThreeUniform edges)
    (bounded : ∀ v : Nat, (edges.filter (v∈·)).card≤2) : ∃ a, NAE.Coloring edges a := by
  have room (e : Finset Nat) (he : e∈edges) : 2≤(e∩edges.biUnion id).card := by
    have support : e⊆edges.biUnion id := fun v hv => Finset.mem_biUnion.mpr ⟨e,he,hv⟩
    rw [Finset.inter_eq_left.mpr support,uniform e he]
    decide
  obtain ⟨a,_,color⟩ := exterior_extension edges (edges.biUnion id) (fun _ => false) uniform room
    (fun v _ => bounded v)
  exact ⟨a,color⟩

private theorem signed_member_of_gate {g : Gate} {r : Clause Nat} (used : r∈NeutralCycle.gateRows g) :
    ∃ b : Bool, r=(gateNames g).map (·,b) := by
  simp only [NeutralCycle.gateRows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

private theorem gate_name_active {pool : List Gate} {g : Gate} (used : g∈pool) {v : Nat}
    (name : v∈gateNames g) : v∈(rows pool).distinctVars := by
  apply CNF.mem_distinctVars.mpr
  apply CNF.mem_vars.mpr
  refine ⟨NeutralCycle.signed g true,List.mem_flatMap.mpr ⟨g,used,List.mem_cons_self⟩,true,?_⟩
  exact List.mem_map_of_mem (f := (·,true)) name

theorem twice_used_list_erased (pool : List Gate) (distinct : ∀ g∈pool, (gateNames g).Nodup)
    (bounded : ∀ v, (around pool v).length≤2) : prepare (rows pool)=[] := by
  let f := rows pool
  have seedFull : seed f pool=f.distinctVars := by
    apply List.filter_eq_self.mpr
    intro v _
    apply known_iff.mpr
    refine ⟨bounded v,fun g hg => distinct g (mem_around.mp hg).1,?_⟩
    apply localCovered_iff.mpr
    intro r hr
    obtain ⟨seen,l,hl,asName⟩ := TwoTerminal.mem_local.mp hr
    obtain ⟨g,hg,here⟩ := List.mem_flatMap.mp seen
    obtain ⟨b,eq⟩ := signed_member_of_gate here
    obtain ⟨w,matchName,same⟩ := List.mem_map.mp (eq ▸ hl)
    have eqName : w=v := (congrArg Prod.fst same).trans (List.mem_singleton.mp asName)
    exact ⟨r,List.mem_flatMap.mpr ⟨g,mem_around.mpr ⟨hg,eqName ▸ matchName⟩,here⟩,List.Subset.refl _⟩
  have trimFull : trim pool f.distinctVars=f.distinctVars := by
    apply List.filter_eq_self.mpr
    intro v _
    apply List.all_eq_true.mpr
    intro g hg
    have keeps : (gateNames g).filter f.distinctVars.contains=gateNames g := List.filter_eq_self.mpr
      (fun _ h => List.contains_iff_mem.mpr (gate_name_active (mem_around.mp hg).1 h))
    rw [room,keeps]
    rfl
  have outsideEmpty : TwoTerminal.outsideRows f f.distinctVars=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨seen,off⟩ := TwoTerminal.mem_outside.mp hr
    obtain ⟨g,hg,here⟩ := List.mem_flatMap.mp seen
    obtain ⟨b,rfl⟩ := signed_member_of_gate here
    exact off (NeutralCycle.left g,b) List.mem_cons_self (gate_name_active hg List.mem_cons_self)
  change TwoTerminal.outsideRows f (settled (NeutralCycle.ordered (rows pool))
    (seed f (NeutralCycle.ordered (rows pool))))=[]
  rw [NeutralCycle.ordered_rows,seedFull,settled,Function.iterate_fixed trimFull,outsideEmpty]

theorem twice_used_list_solved (pool : List Gate) (distinct : ∀ g∈pool, (gateNames g).Nodup)
    (bounded : ∀ v, (around pool v).length≤2) : solve (rows pool)=some true := by
  have erased := twice_used_list_erased pool distinct bounded
  have empty : prepare []=[] := rfl
  have collapsed : run (rows pool)=[] := by
    by_cases nil : rows pool=[]
    · rw [nil]; rfl
    · have positive := List.length_pos_iff.mpr nil
      rw [run_eq_of_steps (k := 1) (f := rows pool) positive (by
        change prepare (prepare (rows pool))=prepare (rows pool)
        rw [erased,empty])]
      exact erased
  rw [solve,collapsed]
  rfl

def secondRing : List Gate := [(4,7,6),(8,5,7),(9,4,8),(6,9,5)]

def mixed : CNF Nat := NeutralCycle.exterior ++ rows (NeutralCycle.fourRing.reverse ++ secondRing)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem mixed_single_ring_fixed : NeutralCycle.reorderPrepare mixed=mixed := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem mixed_projected : prepare mixed=NeutralCycle.exterior := by decide

theorem mixed_solved : solve mixed=some true := by
  have fixed : prepare NeutralCycle.exterior=NeutralCycle.exterior := by decide
  have stop : run mixed=NeutralCycle.exterior := by
    rw [run_eq_of_steps (k := 1) (f := mixed) (by decide) (by
      change prepare (prepare mixed)=prepare mixed
      rw [mixed_projected,fixed])]
    exact mixed_projected
  have exterior := NeutralCycle.reversed_accepted
  rw [NeutralCycle.reorderSolve,NeutralCycle.reversed_keeps_only_exterior] at exterior
  rw [solve,stop,NeutralCycle.reorderSolve]
  exact exterior

def branching : CNF Nat := rows [(0,1,2),(0,3,4),(1,3,5),(2,4,5)]

set_option maxRecDepth 6000 in
theorem branching_single_ring_fixed : NeutralCycle.reorderPrepare branching=branching := by decide

set_option maxRecDepth 6000 in
theorem branching_projected : prepare branching=[] := by decide

theorem branching_solved : solve branching=some true := by
  have stop : run branching=[] := by
    rw [run_eq_of_steps (k := 1) (f := branching) (by decide) (by
      change prepare (prepare branching)=prepare branching
      rw [branching_projected]
      rfl)]
    exact branching_projected
  rw [solve,stop]
  rfl

def linkAfter : CNF Nat := rows [(4,5,10)]

def cascade : CNF Nat := rows (NeutralCycle.fourRing.reverse ++ secondRing) ++ linkAfter

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem cascade_first : prepare cascade=linkAfter := by decide

theorem cascade_second : prepare linkAfter=[] := by decide

theorem cascade_solved : solve cascade=some true := by
  have twice : prepare^[2] cascade=[] := by
    change prepare (prepare cascade)=[]
    rw [cascade_first,cascade_second]
  have stop : run cascade=[] := by
    rw [run_eq_of_steps (k := 2) (f := cascade) (by decide) (by
      rw [twice]
      rfl),twice]
  rw [solve,stop]
  rfl

def degreeThreeEdges : NAE.Hypergraph :=
  {{0,1,7},{0,2,7},{1,2,8},{3,4,8},{3,5,8},{4,5,7},{0,6,8},{6,3,7}}

def degreeThreeDomain : Finset Nat := {0,1,2,3,4,5,6}

def boundaryBits (v : Nat) : Bool := v==8

theorem degreeThree_shape :
    NAE.ThreeUniform degreeThreeEdges ∧
    (∀ e∈degreeThreeEdges, (e∩degreeThreeDomain).card=2) ∧
    (∀ v∈degreeThreeDomain, (degreeThreeEdges.filter (v∈·)).card≤3) := by
  unfold NAE.ThreeUniform
  decide

theorem degreeThree_boundary_blocked :
    ¬ ∃ a : Nat → Bool, (∀ v∉degreeThreeDomain, a v=boundaryBits v) ∧
      NAE.Coloring degreeThreeEdges a := by
  rintro ⟨a,same,coloring⟩
  have a7 : a 7=false := same 7 (by decide)
  have a8 : a 8=true := same 8 (by decide)
  have mixed (x y v : Nat) (used : ({x,y,v} : Finset Nat)∈degreeThreeEdges) :
      a x≠a v ∨ a y≠a v := by
    by_contra equal
    have toX : a x=a v := by by_contra diff; exact equal (.inl diff)
    have toY : a y=a v := by by_contra diff; exact equal (.inr diff)
    have common (z : Nat) (hz : z∈({x,y,v} : Finset Nat)) : a z=a v := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact toX
      · exact toY
      · rfl
    obtain ⟨on,hOn,off,hOff,yes,no⟩ := coloring _ used
    have clash := (yes.symm.trans (common on hOn)).trans ((common off hOff).symm.trans no)
    contradiction
  have h01 : a 0=true ∨ a 1=true := by simpa [a7] using mixed 0 1 7 (by decide)
  have h02 : a 0=true ∨ a 2=true := by simpa [a7] using mixed 0 2 7 (by decide)
  have h12 : a 1=false ∨ a 2=false := by simpa [a8] using mixed 1 2 8 (by decide)
  have h34 : a 3=false ∨ a 4=false := by simpa [a8] using mixed 3 4 8 (by decide)
  have h35 : a 3=false ∨ a 5=false := by simpa [a8] using mixed 3 5 8 (by decide)
  have h45 : a 4=true ∨ a 5=true := by simpa [a7] using mixed 4 5 7 (by decide)
  have h06 : a 0=false ∨ a 6=false := by simpa [a8] using mixed 0 6 8 (by decide)
  have h63 : a 6=true ∨ a 3=true := by simpa [a7] using mixed 6 3 7 (by decide)
  have first : a 0=true := by
    by_contra off
    have one := h01.resolve_left off
    have two := h02.resolve_left off
    simp [one,two] at h12
  have last : a 3=false := by
    by_contra on
    have four := h34.resolve_left on
    have five := h35.resolve_left on
    simp [four,five] at h45
  have bridge : a 6=false := h06.resolve_left (by simp [first])
  have impossible := h63.resolve_left (by simp [bridge])
  simp [last] at impossible

end CanonicalResidual.ProjectionWidth.RelativeBorder.TwiceInterior
