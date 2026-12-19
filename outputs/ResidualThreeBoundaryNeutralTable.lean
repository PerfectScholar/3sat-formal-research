import ResidualTwoTerminalFreeBatch
import ResidualFourLiteralCollapseBalancedTable

/-! Local three-port certificates and a connectivity obstruction to the two-port batch. -/
namespace CanonicalResidual.TwoTerminal.ThreeBoundaryNeutral

open Cslib.Logic.PL AutarkyWidth
open CanonicalResidual.FourLiteralCollapse
open DistinctSupports (support)

def table : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(3,true),(4,false),(5,true)],[(6,false),(7,false),(8,true)],
   [(0,true),(3,false),(6,false)],[(1,true),(4,true),(7,true)],[(2,false),(5,false),(8,false)],
   [(0,true),(4,false),(8,true)],[(1,false),(5,true),(6,true)],[(2,false),(3,true),(7,false)],
   [(0,false),(5,false),(7,true)],[(1,false),(3,false),(8,false)],[(2,true),(4,true),(6,true)]]

theorem geometry : table.map (List.map Prod.fst) = BalancedTable.table.map (List.map Prod.fst) := rfl

theorem every_pair_incident : (List.range 9).all (fun u => (List.range 9).all (fun v =>
    table.any (fun row => (row.any (fun lit => lit.1 == u)) && (row.any (fun lit => lit.1 == v))))) = true := by
  decide +kernel

theorem three_extends (left middle right : Bool) : table.eval (fun v =>
    if v = 0 then left else if v = 2 then middle else if v = 8 then right else (v == 1) || (v == 6)) = true := by
  cases left <;> cases middle <;> cases right <;> decide +kernel

def profile (left middle right : Bool) (o : Option Nat) (v : Nat) : Bool :=
  if v = 0 then left else if v = 2 then middle else if v = 8 then right else o == some v

theorem profiles_empty (left middle right : Bool) :
    (none :: (List.range 9).map some).all (fun o =>
      decide (greatestAutarky table (profile left middle right o) = ∅)) = true := by
  cases left <;> cases middle <;> cases right <;> decide +kernel

theorem balanced : (List.range 9).all (fun v =>
    (AutarkyProfile.occurrences table (v,false) == 2) && (AutarkyProfile.occurrences table (v,true) == 2)) = true := by
  decide +kernel

theorem uniform_empty (b : Bool) : UniformAutarky.greatest table b = [] := by
  cases b <;> decide +kernel

set_option maxRecDepth 4500 in
theorem distinct_pairs_wide : (List.range 9).all (fun p => (List.range 9).all (fun q =>
    (p == q) || (BoundedPivot.output (BoundedPivot.output (table,p),q)).any
      (fun r => decide (5 ≤ r.length)))) = true := by
  decide +kernel

private theorem one_witness_check : (List.range 9).all (fun p =>
    let rows := BoundedPivot.output (table,p)
    rows.any (fun r => (r.length == 4) && rows.all (fun s => decide (s = r ∨ support s ≠ support r)))) = true := by
  decide +kernel

theorem one_witness {p : Nat} (bound : p < 9) :
    ∃ r ∈ BoundedPivot.output (table,p), r.length = 4 ∧
      ∀ s ∈ BoundedPivot.output (table,p),support s = support r → s = r := by
  have found := List.all_eq_true.mp one_witness_check p (List.mem_range.mpr bound)
  obtain ⟨r,used,yes⟩ := List.any_eq_true.mp found
  refine ⟨r,used,beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).1,?_⟩
  intro s seen same
  exact (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 s seen)).resolve_right
    (fun other => other same)

theorem twice_wide {p q : Nat} (hp : p < 9) (hq : q < 9) (different : p ≠ q) :
    ∃ r ∈ BoundedPivot.output (BoundedPivot.output (table,p),q), 5 ≤ r.length := by
  have found := List.all_eq_true.mp (List.all_eq_true.mp distinct_pairs_wide p
    (List.mem_range.mpr hp)) q (List.mem_range.mpr hq)
  simpa [different] using found

theorem table_linear : HornPair.LinearThree table := by
  unfold HornPair.LinearThree
  decide +kernel

theorem range {r : Clause Nat} (hr : r ∈ table) {l : Literal Nat} (used : l ∈ r) : l.1 < 9 := by
  have every : table.all (fun r => r.all (fun l => decide (l.1 < 9))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp every r hr) l used)

theorem active {v : Nat} (hv : v < 9) : v ∈ table.vars := by
  have check : (List.range 9).all (fun k => table.vars.contains k) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp check v (List.mem_range.mpr hv))

def away (border : Ends) (v : Nat) : Prop := v ≠ border.1 ∧ v ≠ border.2

def edge (f : CNF Nat) (border : Ends) (u v : Nat) : Prop :=
  away border u ∧ away border v ∧ ∃ r ∈ f,(∃ b : Bool,(u,b) ∈ r) ∧ (∃ b : Bool,(v,b) ∈ r)

def connectedAfterTwo (f : CNF Nat) : Prop :=
  ∀ border : Ends, border.1 ≠ border.2 → border.1 ∈ f.distinctVars → border.2 ∈ f.distinctVars →
    ∀ u ∈ f.distinctVars,∀ v ∈ f.distinctVars,away border u → away border v →
      Relation.ReflTransGen (edge f border) u v

private theorem follows {f : CNF Nat} {border : Ends} {u v : Nat} {inside : Names}
    (closed : Closed f border inside) (path : Relation.ReflTransGen (edge f border) u v)
    (seed : u ∈ inside) : v ∈ inside := by
  induction path with
  | refl => exact seed
  | tail _ next ih =>
    obtain ⟨_,off,r,hr,⟨ub,hu⟩,⟨vb,hv⟩⟩ := next
    have localRow := mem_local.mpr ⟨hr,_,hu,ih⟩
    exact (closed r localRow _ hv).resolve_right (fun h => h.elim off.1 off.2)

theorem connected_declines {cap : Nat} {f : CNF Nat} (large : cap+2 < f.numVars)
    (connected : connectedAfterTwo f) : FreeBatch.selected cap f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q used
  obtain ⟨found,checkTrue⟩ := List.mem_filter.mp used
  have listed := List.mem_dedup.mp found
  obtain ⟨s,ss,code⟩ := List.mem_map.mp listed
  have active := mem_seeds.mp ss
  have left : q.1.1 ∈ f.distinctVars := by
    rw [← code]
    exact active.1
  have right : q.1.2 ∈ f.distinctVars := by
    rw [← code]
    exact active.2.1
  have allowed := (valid_iff ..).mp (Bool.and_eq_true_iff.mp checkTrue).1
  obtain ⟨diff,offL,offR,nonempty,inScope,small,closed⟩ := allowed
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil q.2 nonempty
  have offU : away q.1 u := ⟨fun eq => offL (eq ▸ hu),fun eq => offR (eq ▸ hu)⟩
  let boundaryFree := (f.distinctVars.toFinset.erase q.1.1).erase q.1.2
  have covers : boundaryFree ⊆ q.2.toFinset := by
    intro v seen
    obtain ⟨vR,inLeft⟩ := Finset.mem_erase.mp seen
    obtain ⟨vL,active⟩ := Finset.mem_erase.mp inLeft
    have path := connected q.1 diff left right u (inScope hu) v (List.mem_toFinset.mp active) offU ⟨vL,vR⟩
    exact List.mem_toFinset.mpr (follows closed path hu)
  have count := (Finset.card_le_card covers).trans (List.toFinset_card_le q.2)
  have hitR : q.1.2 ∈ f.distinctVars.toFinset.erase q.1.1 :=
    Finset.mem_erase.mpr ⟨diff.symm,List.mem_toFinset.mpr right⟩
  dsimp only [boundaryFree] at count
  rw [Finset.card_erase_of_mem hitR,Finset.card_erase_of_mem (List.mem_toFinset.mpr left),
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] at count
  omega

/-! One connector has shared slots 0–2 and local slots 3–5. Each row hosts a copy of `table`. -/
def connector : List (List Nat) := [[0,3,4],[1,4,5],[2,5,3]]

def connectorEdge (u v : Nat) : Bool :=
  connector.any (fun row => row.contains u && row.contains v)

theorem connector_linear : connector.Pairwise (fun a b => (a.filter b.contains).length ≤ 1) := by
  decide +kernel

theorem connector_shared_to_shared (x y : Fin 3) (distinct : x ≠ y) :
    ((List.range 3).map (· + 3)).any (fun u => connectorEdge x.val u && connectorEdge u y.val) = true := by
  revert x y
  decide +kernel

def remains (left right x : Nat) : Bool := (x != left) && (x != right)

def liveConnectorEdge (left right u v : Nat) : Bool :=
  remains left right u && remains left right v && connectorEdge u v

-- Slot 6 represents any deleted name outside this connector.
theorem connector_local_to_live_shared (left right : Fin 7) (x : Fin 3)
    (live : remains left.val right.val (x.val + 3) = true) :
    (List.range 3).any (fun hub =>
      liveConnectorEdge left.val right.val (x.val + 3) hub ||
      ((List.range 3).map (· + 3)).any (fun u =>
        liveConnectorEdge left.val right.val (x.val + 3) u &&
          liveConnectorEdge left.val right.val u hub)) = true := by
  revert left right x
  decide +kernel

end CanonicalResidual.TwoTerminal.ThreeBoundaryNeutral
