import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchDepthShape

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch.DepthChain

open SignedSharing (Form Triple)
open Merge (Walk)
open Ports.Closure (cleaned cleanStep equalityRow tautology)

set_option maxHeartbeats 850000

private theorem learned_from_row {f : Form} {r : Triple} (row : r ∈ f) {p x : Nat}
    (hp : p ∈ Pivot.rowNames r) (hx : x ∈ Pivot.rowNames r) (apart : p ≠ x)
    (known : recognizes f p x = true) : (p,x) ∈ learned f := by
  have mentioning : Pivot.mentions r p = true := (Pivot.mentions_exact ..).mpr (by
    simpa only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false,eq_comm (a := p)] using hp)
  exact learned_exact.mpr ⟨List.mem_flatMap.mpr ⟨r,row,hp⟩,
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨row,mentioning⟩,hx⟩),apart,known⟩

theorem seed_learned (k n : Nat) :
    (0,vertex k) ∈ learned (rows k (n+1)) ∧ (vertex k,0) ∈ learned (rows k (n+1)) := by
  have a : upper k ∈ rows k (n+1) := mem_rows.mpr ⟨k,le_rfl,by omega,Or.inl rfl⟩
  have b : lower k k ∈ rows k (n+1) := mem_rows.mpr ⟨k,le_rfl,by omega,Or.inr rfl⟩
  have apart : 0 ≠ vertex k := by unfold vertex; omega
  have on : Wires.tailOf (upper k) (vertex k) = some (auxiliary k) :=
    (Wires.tailOf_exact ..).mpr (Or.inr ⟨rfl,rfl⟩)
  have off : Wires.tailOf (lower k k) 0 = some (auxiliary k) :=
    (Wires.tailOf_exact ..).mpr (Or.inl ⟨by simp [lower,previous],rfl⟩)
  have yes : Wires.wire (upper k) (lower k k) = true :=
    (Wires.wire_exact ..).mpr ⟨apart,auxiliary k,on,off⟩
  have back : Wires.wire (lower k k) (upper k) = true :=
    (Wires.wire_exact ..).mpr ⟨apart.symm,auxiliary k,off,on⟩
  have seen0 : 0 ∈ Pivot.rowNames (upper k) := by simp [upper,Pivot.rowNames]
  have seenVertex : vertex k ∈ Pivot.rowNames (upper k) := by simp [upper,Pivot.rowNames]
  have forward : recognizes (rows k (n+1)) 0 (vertex k) = true :=
    recognizes_wire (f := rows k (n+1)) (r := upper k) (s := lower k k) a b yes
  have backward : recognizes (rows k (n+1)) (vertex k) 0 = true :=
    recognizes_wire (f := rows k (n+1)) (r := lower k k) (s := upper k) b a back
  exact ⟨learned_from_row (f := rows k (n+1)) (r := upper k) (p := 0) (x := vertex k)
      a seen0 seenVertex apart forward,
    learned_from_row (f := rows k (n+1)) (r := upper k) (p := vertex k) (x := 0)
      a seenVertex seen0 apart.symm backward⟩

theorem learned_exactly_seed {k n p x : Nat} : (p,x) ∈ learned (rows k (n+1)) ↔
    (p = 0 ∧ x = vertex k) ∨ (p = vertex k ∧ x = 0) := by
  constructor
  · intro present
    obtain ⟨source,_,apart,known⟩ := (learned_exact (f := rows k (n+1)) (p := p) (x := x)).mp present
    rcases rows_names (k := k) (n := n+1) source with rfl | ⟨j,lo,_,rfl⟩ | ⟨j,_,_,rfl⟩
    · by_cases same : x = vertex k
      · exact Or.inl ⟨rfl,same⟩
      · have no := zero_separates (k := k) (n := n+1) apart same
        exact Bool.noConfusion (no.symm.trans known)
    · by_cases same : j = k ∧ x = 0
      · exact Or.inr ⟨congrArg vertex same.1,same.2⟩
      · have off : j ≠ k ∨ x ≠ 0 := by
          by_cases h : j = k
          · exact Or.inr (fun hx => same ⟨h,hx⟩)
          · exact Or.inl h
        have no := vertex_separates (k := k) (n := n+1) (j := j) (x := x) lo apart off
        exact Bool.noConfusion (no.symm.trans known)
    · have no := auxiliary_separates (k := k) (n := n+1) apart
      exact Bool.noConfusion (no.symm.trans known)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact (seed_learned k n).1
    · exact (seed_learned k n).2

def collapse (k x : Nat) : Nat := if x = vertex k then 0 else x

theorem representative_seed (k n x : Nat) : representative (learned (rows k (n+1))) x = collapse k x := by
  let es := learned (rows k (n+1))
  have zeroNe : 0 ≠ vertex k := by unfold vertex; omega
  have identify : collapse k 0 = collapse k (vertex k) := by simp [collapse,zeroNe]
  by_cases h : x = vertex k
  · subst x
    have path : Walk es (vertex k) 0 := Relation.ReflTransGen.single (Or.inl (seed_learned k n).2)
    have least := representative_min es path
    simpa [collapse] using Nat.eq_zero_of_le_zero least
  · have path := representative_walk es x
    have closed (u v : Nat) (arc : Merge.Arc es u v) : collapse k u = collapse k v := by
      have pair (a b : Nat) (known : (a,b) ∈ es) : collapse k a = collapse k b := by
        rcases learned_exactly_seed.mp known with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact identify
        · exact identify.symm
      exact arc.elim (pair u v) (fun seen => (pair v u seen).symm)
    have same := Merge.walk_eq (collapse k) closed path
    have bound := representative_min es (show Walk es x x from .refl)
    change representative es x = collapse k x
    by_cases clash : representative es x = vertex k
    · have xzero : x = 0 := by simpa [collapse,h,clash] using same
      rw [clash,xzero] at bound
      have positive : 0 < vertex k := by unfold vertex; omega
      omega
    · simpa [collapse,h,clash] using same.symm

private theorem collapse_pair_later {k i : Nat} (later : k+1 ≤ i) :
    [upper i,lower k i].map (Pivot.rename (collapse k)) = [upper i,lower (k+1) i] := by
  have noRoot : 0 ≠ vertex k := by unfold vertex; omega
  have noAux : auxiliary i ≠ vertex k := (vertex_not_auxiliary k i).symm
  have noVertex : vertex i ≠ vertex k := by unfold vertex; omega
  have h : i ≠ k := by omega
  have back : collapse k (previous k i) = previous (k+1) i := by
    by_cases first : i = k+1
    · subst i
      simp [previous,collapse]
    · have no : vertex (i-1) ≠ vertex k := by unfold vertex; omega
      simp [previous,h,first,collapse,no]
  simp [upper,lower,Pivot.rename,back,show collapse k 0 = 0 by simp [collapse,noRoot],
    show collapse k (auxiliary i) = auxiliary i by simp [collapse,noAux],
    show collapse k (vertex i) = vertex i by simp [collapse,noVertex]]

theorem relabel_rows (k n : Nat) :
    (rows k (n+1)).map (Pivot.rename (collapse k)) =
      [(0,auxiliary k,0),(0,0,auxiliary k)] ++ rows (k+1) n := by
  have noRoot : 0 ≠ vertex k := by unfold vertex; omega
  have noAux : auxiliary k ≠ vertex k := (vertex_not_auxiliary k k).symm
  have front : [upper k,lower k k].map (Pivot.rename (collapse k)) =
      [(0,auxiliary k,0),(0,0,auxiliary k)] := by
    simp [upper,lower,previous,Pivot.rename,collapse,noRoot,noAux]
  change (([upper k,lower k k] ++ (List.range' (k+1) n).flatMap (fun i => [upper i,lower k i])).map
    (Pivot.rename (collapse k))) = _
  rw [List.map_append,front,List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro i used
  exact collapse_pair_later (List.mem_range'_1.mp used).1

private theorem usable_rows {k n : Nat} {r : Triple} (used : r ∈ rows k n) :
    tautology r = false ∧ equalityRow r = false := by
  obtain ⟨i,lo,_,rfl | rfl⟩ := mem_rows.mp used
  · have h₁ : 0 ≠ auxiliary i := by unfold auxiliary; omega
    have h₂ : 0 ≠ vertex i := by unfold vertex; omega
    have h₃ : auxiliary i ≠ vertex i := (vertex_not_auxiliary i i).symm
    simp [upper,tautology,equalityRow,h₁,h₂,h₃]
  · have h : vertex i ≠ previous k i := by
      by_cases lead : i = k <;> simp [previous,lead,vertex]; omega
    simp [lower,tautology,equalityRow,h,vertex_not_auxiliary,previous_not_auxiliary]

theorem cleaned_rows (k n : Nat) : cleaned (rows k n) = rows k n := by
  apply List.filter_eq_self.mpr
  intro r used
  simp [(usable_rows used).1]

theorem no_unit (k n : Nat) : (rows k n).find? equalityRow = none := by
  apply List.find?_eq_none.mpr
  intro r used
  simp [(usable_rows used).2]

def query (k n t : Nat) : Query := (rows k n,0,t)

theorem select_next (k n t : Nat) : select (query k (n+1) t) = some (query (k+1) n (collapse k t)) := by
  have f : representative (learned (rows k (n+1))) = collapse k := funext (representative_seed k n)
  have zero : collapse k 0 = 0 := by
    have apart : 0 ≠ vertex k := by unfold vertex; omega
    simp [collapse,apart]
  have mapped : together (query k (n+1) t) =
      ([(0,auxiliary k,0),(0,0,auxiliary k)] ++ rows (k+1) n,0,collapse k t) := by
    change ((rows k (n+1)).map (Pivot.rename (representative (learned (rows k (n+1))))),
      representative (learned (rows k (n+1))) 0,representative (learned (rows k (n+1))) t) = _
    rw [f,zero,relabel_rows]
  have clean : cleaned ([(0,auxiliary k,0),(0,0,auxiliary k)] ++ rows (k+1) n) = rows (k+1) n := by
    have h : cleaned [(0,auxiliary k,0),(0,0,auxiliary k)] = [] := by simp [cleaned,tautology]
    change List.filter _ (_ ++ _) = _
    rw [List.filter_append]
    change cleaned [(0,auxiliary k,0),(0,0,auxiliary k)] ++ cleaned (rows (k+1) n) = _
    rw [h,cleaned_rows]
    rfl
  have shorter : (rows (k+1) n).length < ([(0,auxiliary k,0),(0,0,auxiliary k)] ++ rows (k+1) n).length := by
    simp
  rw [select,mapped]
  simp only [cleanStep,clean,no_unit,shorter,ite_true,query]

theorem empty_fixed (k t : Nat) : select (query k 0 t) = none := rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch.DepthChain
