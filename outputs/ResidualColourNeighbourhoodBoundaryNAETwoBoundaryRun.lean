import ResidualColourNeighbourhoodBoundaryNAETwoBoundary

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.TwoBoundary

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open CanonicalResidual.BinaryTorsoPath.TwoCut (Pins Query regions hidden hidden_exact candidates)
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (discover_mem seed_hit)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources resources_encoded_size)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open SameScopeTrim (value)
open PhaseJoin.Cofactor

set_option maxRecDepth 20000
set_option maxHeartbeats 6300000

def selected (q : Query) : List Names := (regions q).filter OneBoundary.fits

def assignment (p : Pins) (s : Names) (b : Bool) (w : List Bool) (v : Nat) : Bool :=
  if v == p.1 then false else if v == p.2 then b else value s w v

def word_accepts (q : Query) (s : Names) (b : Bool) (w : List Bool) : Bool :=
  (localRows q.1 s).evalNAE (assignment q.2 s b w)

def arm_accepts (q : Query) (s : Names) (b : Bool) : Bool :=
  (assignments 8 s).any (word_accepts q s b)

theorem arm_accepts_exact {q : Query} {s : Names} (different : q.2.1 ≠ q.2.2)
    (listed : s ∈ regions q) (small : OneBoundary.fits s = true) (b : Bool) :
    arm_accepts q s b = true ↔ atParity (localRows q.1 s) q.2 b := by
  have right : q.2.2 ≠ q.2.1 := Ne.symm different
  constructor
  · intro yes
    obtain ⟨w,_,fits⟩ := List.any_eq_true.mp yes
    exact ⟨assignment q.2 s b w,fits,by simp [assignment,right,beq_iff_eq]⟩
  · intro yes
    let pins : Nat → Bool := fun x => if x == q.2.1 then false else b
    have phase : parity q.2 pins = b := by simp [parity,pins,right,beq_iff_eq]
    obtain ⟨a,model,rootFalse,rootBit⟩ := (parity_pins_exact _ _ pins).mp (phase.symm ▸ yes)
    have left : a q.2.1 = false := by simpa [pins] using rootFalse
    have onRight : a q.2.2 = b := by simpa [pins,right,beq_iff_eq] using rootBit
    apply List.any_eq_true.mpr
    refine ⟨s.map a,?_,?_⟩
    · rw [assignments_of_fits (of_decide_eq_true small),mem_bitWords,List.length_map]
    · have agrees (v : Nat) (used : v ∈ (localRows q.1 s).vars) :
          assignment q.2 s b (s.map a) v = a v := by
        rcases arm_names listed used with rfl | rfl | inside
        · simp [assignment,left]
        · simp [assignment,right,beq_iff_eq,onRight]
        · have ⟨notLeft,notRight⟩ := region_excludes listed
          have l : v ≠ q.2.1 := fun eq => notLeft (eq ▸ inside)
          have r : v ≠ q.2.2 := fun eq => notRight (eq ▸ inside)
          simp [assignment,value,l,r,beq_iff_eq,List.idxOf_lt_length_iff.mpr inside]
      exact (CNF.evalNAE_congr agrees).trans model

def permits (q : Query) (ns : List Names) (b : Bool) : Bool :=
  ns.all (fun s => arm_accepts q s b)

def inspect (q : Query) : Option Formula :=
  let arms := selected q
  if q.2.1 == q.2.2 || arms.isEmpty then none
  else some (replace q arms (permits q arms false) (permits q arms true))

theorem inspect_data {q : Query} {g : Formula} (done : inspect q = some g) :
    q.2.1 ≠ q.2.2 ∧ selected q ≠ [] ∧
      g = replace q (selected q) (permits q (selected q) false) (permits q (selected q) true) := by
  by_cases same : q.2.1 = q.2.2
  · simp [inspect,same] at done
  by_cases empty : selected q = []
  · simp [inspect,empty] at done
  exact ⟨same,empty,by simpa [inspect,same,empty] using done.symm⟩

theorem selection_fits {q : Query} {s : Names} (chosen : s ∈ selected q) :
    s ∈ regions q ∧ OneBoundary.fits s = true := List.mem_filter.mp chosen

theorem permits_exact {q : Query} (different : q.2.1 ≠ q.2.2) (b : Bool) :
    permits q (selected q) b = true ↔ ∀ s ∈ selected q, atParity (localRows q.1 s) q.2 b := by
  rw [permits,List.all_eq_true]
  exact forall_congr' (fun s => forall_congr' (fun found =>
    arm_accepts_exact different (selection_fits found).1 (selection_fits found).2 b))

theorem inspect_projects {q : Query} {g : Formula} (done : inspect q = some g) (a : Nat → Bool) :
    g.evalNAE a = true ↔ ∃ b : Nat → Bool, (∀ x ∉ (selected q).flatten, b x = a x) ∧ q.1.evalNAE b = true := by
  obtain ⟨different,_,rfl⟩ := inspect_data done
  apply replace_projects q _ (fun _ h => (selection_fits h).1) _ a
  intro b
  cases b <;> exact permits_exact different _

theorem inspect_sat {q : Query} {g : Formula} (done : inspect q = some g) :
    g.NAESatisfiable ↔ q.1.NAESatisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (inspect_projects done a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨b,yes⟩
    exact ⟨b,(inspect_projects done b).mpr ⟨b,fun _ _ => rfl,yes⟩⟩

private theorem selected_row {q : Query} (nonempty : selected q ≠ []) :
    ∃ s ∈ selected q, ∃ r ∈ localRows q.1 s, ∃ l ∈ r, l.1 ∈ s := by
  obtain ⟨s,chosen⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨v,active,rfl⟩ := Blocks.block_cases (discover_mem.mp (selection_fits chosen).1)
  have live := CNF.mem_distinctVars.mp ((hidden_exact q v).mp (Blocks.mem_active.mp active).2).1
  obtain ⟨r,used,b,lit⟩ := CNF.mem_vars.mp live
  have inside := seed_hit active
  exact ⟨_,chosen,r,mem_local.mpr ⟨used,(v,b),lit,inside⟩,(v,b),lit,inside⟩

private theorem filter_literal_charge (f : Formula) (keep : Row → Bool) {r : Row}
    (used : r ∈ f) (off : keep r = false) :
    (CNF.vars (f.filter keep)).length + r.length ≤ f.vars.length := by
  induction f with
  | nil => simp at used
  | cons c f ih =>
    rcases List.mem_cons.mp used with rfl | inside
    · have count : (CNF.vars (f.filter keep)).length ≤ (CNF.vars f).length :=
        ((List.filter_sublist (p := keep) (l := f)).flatten.map Prod.fst).length_le
      simp only [List.filter_cons,off,ite_false,vars_cons,List.length_append,List.length_map,Bool.false_eq_true]
      omega
    · have prior := ih inside
      cases h : keep c <;> simp only [List.filter_cons,h,ite_false,ite_true,vars_cons,List.length_append,
        List.length_map,Bool.false_eq_true] <;> omega

private theorem boundary_names (p : Pins) (even odd : Bool) :
    (boundaryRows p even odd).vars ⊆ [p.1,p.2] := by
  intro v used
  cases even <;> cases odd <;> simp_all [boundaryRows,vars_cons,vars_nil]

private theorem boundary_count (p : Pins) (even odd : Bool) :
    (boundaryRows p even odd).length ≤ 1 := by
  cases even <;> cases odd <;> simp [boundaryRows]

private theorem boundary_charge {q : Query} {s : Names} {r : Row} (different : q.2.1 ≠ q.2.2)
    (chosen : s ∈ selected q) (found : r ∈ localRows q.1 s) :
    (boundaryRows q.2 (permits q (selected q) false) (permits q (selected q) true)).vars.length ≤ r.length := by
  have wide {b : Bool} (yes : permits q (selected q) b = true) : 2 ≤ r.length := by
    obtain ⟨a,model,_⟩ := (permits_exact different b).mp yes s chosen
    by_contra short
    have bad : smallRow (localRows q.1 s) = true :=
      List.any_eq_true.mpr ⟨r,found,decide_eq_true (by omega)⟩
    exact small_unsat bad ⟨a,model⟩
  cases even : permits q (selected q) false <;> cases odd : permits q (selected q) true
  · simp [boundaryRows,vars_cons,vars_nil]
  · simpa [boundaryRows,vars_cons,vars_nil] using wide odd
  · simpa [boundaryRows,vars_cons,vars_nil] using wide even
  · simp [boundaryRows,vars_nil]

theorem inspect_resources {q : Query} {g : Formula} (done : inspect q = some g)
    (first : q.2.1 ∈ q.1.vars) (second : q.2.2 ∈ q.1.vars) : Resources q.1 g := by
  obtain ⟨different,nonempty,rfl⟩ := inspect_data done
  obtain ⟨s,chosen,r,found,l,lit,inside⟩ := selected_row nonempty
  have listed := (mem_local.mp found).1
  have erasedName : l.1 ∈ (selected q).flatten := List.mem_flatten.mpr ⟨s,chosen,inside⟩
  let keep (r : Row) := !TwoTerminal.touches (selected q).flatten r
  have rejects : keep r = false := by
    have hit : TwoTerminal.touches (selected q).flatten r = true :=
      List.any_eq_true.mpr ⟨l,lit,List.contains_iff_mem.mpr erasedName⟩
    simp [keep,hit]
  have short : (outsideRows q.1 (selected q).flatten).length < q.1.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨r,listed,by
      change ¬ keep r = true
      simp [rejects]⟩
  have size := filter_literal_charge q.1 keep listed rejects
  have boundarySize := boundary_charge different chosen found
  have boundaryRowsSize := boundary_count q.2 (permits q (selected q) false) (permits q (selected q) true)
  constructor
  · simp only [replace,List.length_append]
    omega
  · simp only [replace,vars_append,List.length_append]
    change (boundaryRows q.2 (permits q (selected q) false) (permits q (selected q) true)).vars.length +
      (CNF.vars (q.1.filter keep)).length ≤ _
    omega
  · intro x used
    rw [replace,vars_append] at used
    rcases List.mem_append.mp used with insideBoundary | outside
    · rcases (by simpa using boundary_names _ _ _ insideBoundary : x = q.2.1 ∨ x = q.2.2) with rfl | rfl
      · exact first
      · exact second
    · exact (List.filter_sublist.flatten.map Prod.fst).subset outside

theorem inspect_strict {q : Query} {g : Formula} (done : inspect q = some g)
    (first : q.2.1 ∈ q.1.vars) (second : q.2.2 ∈ q.1.vars) :
    ParityClosure.measure g < ParityClosure.measure q.1 := by
  have resources := inspect_resources done first second
  obtain ⟨_,nonempty,rfl⟩ := inspect_data done
  obtain ⟨s,chosen,r,found,l,lit,inside⟩ := selected_row nonempty
  have live : l.1 ∈ q.1.vars := CNF.mem_vars.mpr ⟨r,(mem_local.mp found).1,l.2,lit⟩
  have away : l.1 ∉ (replace q (selected q) (permits q (selected q) false) (permits q (selected q) true)).vars := by
    intro inResult
    rw [replace,vars_append] at inResult
    rcases List.mem_append.mp inResult with pins | outside
    · have exclusions := region_excludes (selection_fits chosen).1
      rcases (by simpa using boundary_names _ _ _ pins : l.1 = q.2.1 ∨ l.1 = q.2.2) with left | right
      · exact exclusions.1 (left ▸ inside)
      · exact exclusions.2 (right ▸ inside)
    · obtain ⟨old,listed,b,hit⟩ := CNF.mem_vars.mp outside
      exact (mem_outside.mp listed).2 (l.1,b) hit (List.mem_flatten.mpr ⟨s,chosen,inside⟩)
  have names : (replace q (selected q) (permits q (selected q) false) (permits q (selected q) true)).numVars <
      q.1.numVars := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ used => List.mem_toFinset.mpr (resources.names (List.mem_toFinset.mp used)),?_⟩
    intro equal
    exact away (List.mem_toFinset.mp (equal.symm ▸ List.mem_toFinset.mpr live))
  have rows := resources.rows
  unfold ParityClosure.measure
  omega

#print axioms arm_accepts_exact
#print axioms permits_exact
#print axioms inspect_projects
#print axioms inspect_sat
#print axioms inspect_resources
#print axioms inspect_strict

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.TwoBoundary
