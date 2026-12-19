import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelNative
import ResidualCNFParityEliminationSupportForestBasis
import ResidualGuardedPrivateEnvelopeNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_exact)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest
  (Edge Potential edgeBit Linked Realizes Spanning greedyTree greedyTree_spans
    forest_realizes linked_labels_agree)

set_option maxRecDepth 19500
set_option maxHeartbeats 2900000

abbrev Pair := Literal Nat × Literal Nat
abbrev Entry := Clause' × Option Pair

def endpoints (r : Clause') : Option Pair :=
  match r with
  | [] => none
  | l :: rest => (Peel.partner l rest).map (l,·)

def edge (p : Pair) : Edge := (p.1.1,p.2.1)

def parity (p : Pair) : Bool := !(p.1.2 ^^ p.2.2)

def imprint (f : Rows) : List Entry := f.map fun r => (r,endpoints r)

def edges (rows : List Entry) : List Edge :=
  (rows.filterMap fun r => r.2.map edge).dedup

def tree (rows : List Entry) : List Edge := greedyTree (edges rows)

def findPair (rows : List Entry) (e : Edge) : Option Pair :=
  rows.findSome? fun r => r.2.filter (fun p => edge p == e)

def labels (rows : List Entry) (e : Edge) : Bool :=
  ((findPair rows e).map parity).getD false

def frame (rows : List Entry) : Rows :=
  (tree rows).flatMap fun e => (findPair rows e).elim [] (fun p => Peel.pairRows p.1 p.2)

def passes (o : Oracle) (p : Option Pair) : Bool :=
  p.elim false fun k => ProjectedPins.Shared.check o [k.1,k.2.negate]

def marked (rows : List Entry) (o : Oracle) : Rows :=
  (rows.filter fun r => !passes o r.2).map Prod.fst

def bad (f : Rows) : Rows :=
  let rows := imprint f
  marked rows (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (frame rows))

theorem endpoint_members {r : Clause'} {p : Pair} (hit : endpoints r = some p) :
    p.1 ∈ r ∧ p.2 ∈ r := by
  cases r with
  | nil => cases hit
  | cons l rest =>
    cases h : Peel.partner l rest with
    | none => simp [endpoints,h] at hit
    | some k =>
      have same : (l,k) = p := by simpa only [endpoints,h,Option.map_some,Option.some.injEq] using hit
      subst p
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ (Peel.partner_member h)⟩

theorem endpoint_code {r : Clause'} {p : Pair} (hit : endpoints r = some p) :
    Peel.rowCode r = Peel.pairRows p.1 p.2 := by
  cases r with
  | nil => cases hit
  | cons l rest =>
    cases h : Peel.partner l rest with
    | none => simp [endpoints,h] at hit
    | some k =>
      have same : (l,k) = p := by simpa only [endpoints,h,Option.map_some,Option.some.injEq] using hit
      subst p
      simp only [Peel.rowCode,h,Option.elim_some]

theorem no_endpoint_code {r : Clause'} (none : endpoints r = none) :
    Peel.rowCode r = [[]] := by
  cases r with
  | nil => rfl
  | cons l rest =>
    cases h : Peel.partner l rest with
    | none => simp only [Peel.rowCode,h,Option.elim_none]
    | some k => simp [endpoints,h] at none

theorem pair_exact (p : Pair) (a : Potential) :
    (Peel.pairRows p.1 p.2).eval a = true ↔ edgeBit a (edge p) = parity p := by
  rcases p with ⟨⟨u,s⟩,⟨v,t⟩⟩
  cases aU : a u <;> cases aV : a v <;> cases s <;> cases t <;>
    simp [Peel.pairRows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
      Literal.eval,Std.Sat.Literal.negate,edgeBit,edge,parity,aU,aV]

theorem support_mem {rows : List Entry} {e : Edge} :
    e ∈ edges rows ↔ ∃ r ∈ rows,∃ p,r.2 = some p ∧ edge p = e := by
  simp only [edges,List.mem_dedup,List.mem_filterMap]
  constructor
  · rintro ⟨r,hr,hit⟩
    cases h : r.2 with
    | none => simp [h] at hit
    | some p => exact ⟨r,hr,p,h,by simpa only [h,Option.map_some,Option.some.injEq] using hit⟩
  · rintro ⟨r,hr,p,someP,equal⟩
    exact ⟨r,hr,by simp only [someP,Option.map_some,equal]⟩

theorem basis (rows : List Entry) : Spanning (edges rows) (tree rows) :=
  greedyTree_spans (List.nodup_dedup _)

theorem findPair_spec {rows : List Entry} {e : Edge} {p : Pair} (hit : findPair rows e = some p) :
    (∃ r ∈ rows,r.2 = some p) ∧ edge p = e := by
  obtain ⟨_,r,_,eq,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  have hr : r ∈ rows := by rw [eq]; simp
  cases read : r.2 with
  | none => simp [read] at found
  | some t =>
    by_cases same : edge t = e
    · have chosen : t = p := by
        simpa [Option.filter,read,same] using found
      simpa only [chosen] using And.intro (show ∃ r ∈ rows,r.2 = some t from ⟨r,hr,read⟩) same
    · simp [Option.filter,read,same] at found

theorem findPair_exists {rows : List Entry} {e : Edge} (used : e ∈ edges rows) :
    ∃ p,findPair rows e = some p := by
  cases h : findPair rows e with
  | some p => exact ⟨p,rfl⟩
  | none =>
    obtain ⟨r,hr,p,hp,ep⟩ := support_mem.mp used
    have no := List.findSome?_eq_none_iff.mp h r hr
    simp [Option.filter,hp,ep] at no

theorem findPair_from_source {f : Rows} {e : Edge} {p : Pair}
    (hit : findPair (imprint f) e = some p) :
    ∃ r ∈ f,endpoints r = some p := by
  obtain ⟨⟨r,hr,yes⟩,_⟩ := findPair_spec hit
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  exact ⟨q,hq,yes⟩

theorem frame_width (rows : List Entry) : ∀ r ∈ frame rows,r.length ≤ 2 := by
  intro r hr
  obtain ⟨e,_,used⟩ := List.mem_flatMap.mp hr
  cases h : findPair rows e with
  | none => simp [h] at used
  | some p =>
    simp only [h,Option.elim_some,Peel.pairRows] at used
    rcases List.mem_pair.mp used with rfl | rfl <;> simp

theorem frame_exact (rows : List Entry) (a : Potential) :
    (frame rows).eval a = true ↔ Realizes (tree rows) (labels rows) a := by
  rw [frame,CNF.eval_flatMap_eq_true_iff]
  apply forall_congr'
  intro e
  apply imp_congr_right
  intro he
  obtain ⟨p,hit⟩ := findPair_exists ((basis rows).subset.subset he)
  have key := (findPair_spec hit).2
  simp only [hit,Option.elim_some,pair_exact,key,labels,Option.map_some,Option.getD_some]

theorem frame_live (rows : List Entry) : (frame rows).Satisfiable := by
  obtain ⟨a,model⟩ := forest_realizes (basis rows).forest (labels rows)
  exact ⟨a,(frame_exact rows a).mpr model⟩

theorem frame_voltage {rows : List Entry} {a b : Potential}
    (first : (frame rows).eval a = true) (next : (frame rows).eval b = true)
    {e : Edge} (used : e ∈ edges rows) : edgeBit a e = edgeBit b e :=
  linked_labels_agree
    (fun d hd => ((frame_exact rows a).mp first d hd).trans (((frame_exact rows b).mp next d hd).symm))
    ((basis rows).path e used)

theorem source_edge {f : Rows} {r : Clause'} {p : Pair} (used : r ∈ f)
    (hit : endpoints r = some p) : edge p ∈ edges (imprint f) := support_mem.mpr
  ⟨(r,endpoints r),List.mem_map_of_mem used,p,hit,rfl⟩

theorem mark_exact {f : Rows} {r : Clause'} :
    r ∈ bad f ↔ r ∈ f ∧ passes (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (frame (imprint f))) (endpoints r) = false := by
  simp [bad,marked,imprint,List.mem_map,List.mem_filter]

theorem passes_exact {rows : List Entry} {p : Pair} :
    passes (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (frame rows)) (some p) = true ↔
      ∃ a : Potential,(frame rows).eval a = true ∧ (Peel.pairRows p.1 p.2).eval a = true := by
  rw [passes,Option.elim_some,pins_exact (frame_width rows)]
  constructor
  · rintro ⟨a,treeOn,pinned⟩
    have atFirst := pinned p.1 (by simp)
    have atSecond := pinned p.2.negate (by simp)
    refine ⟨a,(treeOn),?_⟩
    obtain ⟨⟨u,s⟩,⟨v,t⟩⟩ := p
    change a u = s at atFirst
    change a v = !t at atSecond
    rw [pair_exact]
    change (a u ^^ a v) = !(s ^^ t)
    rw [atFirst,atSecond]
    cases s <;> cases t <;> rfl
  · rintro ⟨a,treeOn,localOn⟩
    have code_true := (pair_exact p a).mp localOn
    have flip_code : (Peel.pairRows p.1 p.2).eval (fun v => !a v) = true := by
      rw [pair_exact]
      have same : edgeBit (fun v => !a v) (edge p) = edgeBit a (edge p) := by
        cases h : a (edge p).1 <;> cases k : a (edge p).2 <;> simp [edgeBit,h,k]
      exact same.trans code_true
    let w : Potential := if a p.1.1 = p.1.2 then a else fun v => !a v
    have w_on : (frame rows).eval w = true := by
      by_cases bit : a p.1.1 = p.1.2
      · simpa only [w,bit,ite_true] using treeOn
      · have saved := (frame_exact rows a).mp treeOn
        apply (frame_exact rows w).mpr
        intro e he
        have same : edgeBit w e = edgeBit a e := by
          simp only [w,bit,ite_false,edgeBit]
          cases a e.1 <;> cases a e.2 <;> rfl
        exact same.trans (saved e he)
    have w_pair : (Peel.pairRows p.1 p.2).eval w = true := by
      by_cases h : a p.1.1 = p.1.2
      · simpa only [w,h,ite_true] using localOn
      · simpa only [w,h,ite_false] using flip_code
    have firstBit : w p.1.1 = p.1.2 := by
      unfold w
      cases h : a p.1.1 <;> cases k : p.1.2 <;> simp_all
    have secondBit : w p.2.1 = !p.2.2 := by
      have good := (pair_exact p w).mp w_pair
      change (w p.1.1 ^^ w p.2.1) = !(p.1.2 ^^ p.2.2) at good
      rw [firstBit] at good
      cases h : p.1.2 <;> cases k : p.2.2 <;> simp_all
    refine ⟨w,w_on,fun l hl => ?_⟩
    rcases List.mem_pair.mp hl with same | same
    · rw [same]; exact firstBit
    · rw [same]; exact secondBit

theorem passes_all {f : Rows} {r : Clause'} {a : Potential} (used : r ∈ f)
    (yes : passes (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (frame (imprint f))) (endpoints r) = true)
    (model : (frame (imprint f)).eval a = true) : (Peel.rowCode r).eval a = true := by
  cases h : endpoints r with
  | none => simp [h,passes] at yes
  | some p =>
    rw [h] at yes
    obtain ⟨b,bTree,bRow⟩ := passes_exact.mp yes
    rw [endpoint_code h,pair_exact]
    exact (frame_voltage model bTree (source_edge used h)).trans ((pair_exact p b).mp bRow)

#print axioms frame_exact
#print axioms frame_live
#print axioms frame_voltage
#print axioms mark_exact
#print axioms passes_exact
#print axioms passes_all

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest
