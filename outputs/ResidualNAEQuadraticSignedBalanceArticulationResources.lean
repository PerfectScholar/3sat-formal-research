import ResidualNAEQuadraticSignedBalanceArticulation

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances)
open TwoTerminal (Names localRows mem_local touches)
open ClosedComponentSqueeze (components_count)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

def selectors (v : Nat) (rs : Balances) : List (Option Names) :=
  none::(interiors v rs).map some

def select (v : Nat) (b : Option Names) (r : Vertices) : Bool :=
  match b with
  | none => (strip v r).isEmpty
  | some b => TwoTerminal.touches b r

theorem selector_nodup (v : Nat) (rs : Balances) : (selectors v rs).Nodup := by
  unfold selectors
  refine List.nodup_cons.mpr ⟨by simp,?_⟩
  exact (components_count (stripped v rs)).1.map (fun _ _ h=>Option.some.inj h)

theorem selector_unique (v : Nat) (rs : Balances) (r : Vertices) (rm : r∈rs)
    {b c : Option Names} (bm : b∈selectors v rs) (cm : c∈selectors v rs)
    (bh : select v b r=true) (ch : select v c r=true) : b=c := by
  cases b with
  | none =>
    cases c with
    | none => rfl
    | some c =>
      have cint : c∈interiors v rs := by simpa [selectors] using cm
      have first : r∈boundaryRows v rs := List.mem_filter.mpr ⟨rm,bh⟩
      have second : r∈localRows rs c := List.mem_filter.mpr ⟨rm,ch⟩
      obtain ⟨_,l,lm,lc⟩ := mem_local.mp second
      have eq := boundary_only v rs first lm
      exact ((interior_no_pivot v rs cint) (eq ▸ lc)).elim
  | some b =>
    have bint : b∈interiors v rs := by simpa [selectors] using bm
    have first : r∈localRows rs b := List.mem_filter.mpr ⟨rm,bh⟩
    cases c with
    | none =>
      have second : r∈boundaryRows v rs := List.mem_filter.mpr ⟨rm,ch⟩
      obtain ⟨_,l,lm,lb⟩ := mem_local.mp first
      have eq := boundary_only v rs second lm
      exact ((interior_no_pivot v rs bint) (eq ▸ lb)).elim
    | some c =>
      have cint : c∈interiors v rs := by simpa [selectors] using cm
      have second : r∈localRows rs c := List.mem_filter.mpr ⟨rm,ch⟩
      obtain ⟨_,l,lm,lc⟩ := mem_local.mp second
      rcases row_closes v rs bint first lm with eq|lb
      · exact ((interior_no_pivot v rs cint) (eq ▸ lc)).elim
      · exact congrArg some (Components.component_overlap (stripped v rs) bint cint lb lc)

theorem selector_count (v : Nat) (rs : Balances) (r : Vertices) (rm : r∈rs) :
    ((selectors v rs).filter (fun b=>select v b r)).length≤1 := by
  let bs := (selectors v rs).filter (fun b=>select v b r)
  have unique : bs.Nodup := (selector_nodup v rs).filter _
  change bs.length≤1
  by_cases h : bs=[]
  · simp [h]
  · obtain ⟨b,bm⟩ := List.exists_mem_of_ne_nil _ h
    have sub : bs⊆[b] := by
      intro c cm
      obtain ⟨b0,b1⟩ := List.mem_filter.mp bm
      obtain ⟨c0,c1⟩ := List.mem_filter.mp cm
      exact List.mem_singleton.mpr (selector_unique v rs r rm c0 b0 c1 b1)
    exact unique.length_le_of_subset sub

private theorem indicator_sum {B : Type} (ys : List B) (test : B→Bool) :
    (ys.map (fun y=>if test y then 1 else 0)).sum=(ys.filter test).length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases h : test y <;> simp [h,ih,Nat.add_comm]
theorem filter_mass_le {A B : Type} (xs : List A) (ys : List B) (test : B→A→Bool)
    (h : ∀ x∈xs,(ys.filter (fun y=>test y x)).length≤1) :
    (ys.map (fun y=>(xs.filter (test y)).length)).sum≤xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (fun y ym=>h y (List.mem_cons_of_mem _ ym))
    have split : ys.map (fun y=>((x::xs).filter (test y)).length)=
        ys.map (fun y=>(if test y x then 1 else 0)+(xs.filter (test y)).length) := by
      apply List.map_congr_left
      intro y _
      cases e : test y x <;> simp [e,Nat.add_comm]
    rw [split,List.sum_map_add]
    rw [indicator_sum ys (fun y=>test y x)]
    have first := h x List.mem_cons_self
    simp only [List.length_cons]
    omega

def mass (ps : List Balances) : Nat := (ps.map List.length).sum

theorem raw_pieces_filter (v : Nat) (rs : Balances) :
    rawPieces v rs=(selectors v rs).map (fun b=>rs.filter (select v b)) := by
  unfold rawPieces selectors
  rw [List.map_cons,List.map_map]
  rfl

theorem split_mass (v : Nat) (rs : Balances) : mass (splitAt v rs)≤rs.length := by
  have raw : mass (rawPieces v rs)≤rs.length := by
    rw [mass,raw_pieces_filter,List.map_map]
    exact filter_mass_le rs (selectors v rs) (select v) (selector_count v rs)
  have sub : (splitAt v rs).Sublist (rawPieces v rs) := List.filter_sublist
  exact ((sub.map List.length).sum_le_sum (fun n _=>Nat.zero_le n)).trans raw

theorem split_nonempty (v : Nat) (rs : Balances) {p : Balances} (pm : p∈splitAt v rs) : p≠[] := by
  have h := (List.mem_filter.mp pm).2
  simpa [List.isEmpty_iff] using h

theorem split_sublist (v : Nat) (rs : Balances) {p : Balances} (pm : p∈splitAt v rs) : p.Sublist rs := by
  have raw := (List.mem_filter.mp pm).1
  rw [raw_pieces_filter] at raw
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp raw
  exact List.filter_sublist

#print axioms selector_count
#print axioms split_mass
#print axioms split_nonempty
#print axioms split_sublist

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation
