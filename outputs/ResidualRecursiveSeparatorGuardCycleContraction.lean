import ResidualPhaseChoicePairDegreeTwo
import ResidualRecursiveSeparatorGuardPairCNF

/-! The unbounded conflict from the guard cycle is decided by repeated two-neighbor contraction. -/
namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.Cycle

open Cslib.Logic.PL ProjectionWidth
open GuardQuotient (table)
open DepthExamples (guards triple)
open BoundaryStates (Fits)
open ChoicePair (Domain Relation start offer options)

def adjacent (n i j : Nat) : Prop :=
  i+1 = j ∨ j+1 = i ∨ (i = n ∧ j = 0) ∨ (i = 0 ∧ j = n)

private theorem adjacent_symm {n i j : Nat} (h : adjacent n i j) : adjacent n j i := by
  unfold adjacent at *
  tauto

private theorem owned (i : Nat) {c : Nat} (small : c < 3) : (code i c)/3 = i := by
  unfold code
  omega

private theorem edge_locations {n : Nat} (pos : 0 < n) {r : Clause Nat} (hr : r ∈ frame n) :
    ∃ u v, r = deny u v ∧ u/3 ≠ v/3 ∧ adjacent n (u/3) (v/3) := by
  have shape : ∃ i j equal, i ≠ j ∧ adjacent n i j ∧ r ∈ edges i j equal := by
    rcases List.mem_append.mp hr with earlier | closing
    · obtain ⟨i,_,step⟩ := List.mem_flatMap.mp earlier
      exact ⟨i,i+1,false,by omega,Or.inl rfl,step⟩
    · exact ⟨n,0,true,by omega,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),closing⟩
  obtain ⟨i,j,e,apart,near,edge⟩ := shape
  obtain ⟨x,hx,after⟩ := List.mem_flatMap.mp edge
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp after
  have xColor : x < 3 := by simp [colors] at hx; omega
  have hy' := (List.mem_filter.mp hy).1
  have yColor : y < 3 := by simp [colors] at hy'; omega
  exact ⟨code i x,code j y,rfl,by simpa only [owned i xColor,owned j yColor] using apart,
    by simpa only [owned i xColor,owned j yColor] using near⟩

private theorem triple_position {i : Nat} {l : Literal Nat} (hl : l ∈ triple i) :
    ∃ c < 3,l = (code i c,true) := by
  simp [triple] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩

private theorem triple_in_guards {n i : Nat} (bound : i ≤ n) : triple i ∈ guards (n+1) :=
  List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le bound))

private theorem alphabet_of_guard {n : Nat} {r : Clause Nat} (hr : r ∈ guards (n+1))
    {l : Literal Nat} (hl : l ∈ r) : Unate.flip l ∈ Guarded.alphabet (query n) := by
  obtain ⟨v,b⟩ := l
  exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨r,List.mem_append_right _ (List.mem_append_left _ hr),b,hl⟩))

theorem compatible_far {n i j : Nat} (pos : 0 < n) (hi : i ≤ n) (hj : j ≤ n)
    (far : ¬ adjacent n i j) {x y : Literal Nat} (hx : x ∈ triple i) (hy : y ∈ triple j) :
    ChoicePath.compatible (table (query n)) x y = true := by
  apply (ChoiceLeaf.compatible_iff (frame_binary n)
    (alphabet_of_guard (triple_in_guards hi) hx) (alphabet_of_guard (triple_in_guards hj) hy)).mpr
  obtain ⟨u,smallU,rfl⟩ := triple_position hx
  obtain ⟨v,smallV,rfl⟩ := triple_position hy
  let a (w : Nat) := Decidable.decide (w = code i u ∨ w = code j v)
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,by simp [Fits,a]⟩
  intro r hr
  obtain ⟨X,Y,rfl,away,localEdge⟩ := edge_locations pos hr
  apply (deny_exact ..).mpr
  rintro ⟨xx,yy⟩
  have Xwhere : X = code i u ∨ X = code j v := of_decide_eq_true xx
  have Ywhere : Y = code i u ∨ Y = code j v := of_decide_eq_true yy
  rcases Xwhere with rfl | rfl <;> rcases Ywhere with rfl | rfl
  · exact away rfl
  · exact far (by simpa only [owned i smallU,owned j smallV] using localEdge)
  · exact far (adjacent_symm (by simpa only [owned i smallU,owned j smallV] using localEdge))
  · exact away rfl

private theorem trim_keeps_rows {n : Nat} (pos : 0 < n) {rows : CNF Nat} (sub : rows ⊆ guards (n+1)) :
    ChoiceLeaf.trim (table (query n)) rows = rows := by
  unfold ChoiceLeaf.trim
  calc
    _ = rows.map id := by
      apply List.map_congr_left
      intro r hr
      apply List.filter_eq_self.mpr
      intro l hl
      have scope := alphabet_of_guard (sub hr) hl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (sub hr)
      obtain ⟨c,within,rfl⟩ := triple_position hl
      have available : c ∈ colors := by simp [colors]; omega
      obtain ⟨a,base,_,yes,_⟩ := every_color_possible pos i available
      exact (ChoiceLeaf.feasible_iff (frame_binary n) scope).mpr ⟨a,base,by simp [Fits,yes]⟩
    _ = _ := List.map_id _

theorem trim_keeps_guards {n : Nat} (pos : 0 < n) :
    ChoiceLeaf.trim (table (query n)) (guards (n+1)) = guards (n+1) :=
  trim_keeps_rows pos (fun _ h => h)

private def rowOwner (p : Domain) : Nat := (p.1.headD (0,false)).1/3

private theorem domain_shape {n : Nat} (pos : 0 < n) {rows : CNF Nat} (sub : rows ⊆ guards (n+1))
    {p : Domain} (hp : p ∈ (start (table (query n)) rows).1) :
    p.1 = triple (rowOwner p) ∧ rowOwner p ≤ n := by
  obtain ⟨r,j⟩ := p
  have position : r ∈ ((start (table (query n)) rows).1.map Prod.fst) := List.mem_map_of_mem hp
  have inRows : r ∈ rows := by
    simpa only [start,List.zipIdx_map_fst,trim_keeps_rows pos sub] using position
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (sub inRows)
  have atI : rowOwner (triple i,j) = i := by simp [rowOwner,triple]
  exact ⟨congrArg triple atI.symm,atI.symm ▸ Nat.le_of_lt_succ (List.mem_range.mp hi)⟩

private def neighborIDs (n i : Nat) : List Nat :=
  if i = 0 then [1,n] else if i = n then [i-1,0] else [i-1,i+1]

private theorem neighbor_ids {n i j : Nat} (inside : i ≤ n) (also : j ≤ n) (h : adjacent n i j) :
    j ∈ neighborIDs n i := by
  unfold adjacent at h
  by_cases first : i = 0
  · subst i
    simp [neighborIDs]
    omega
  · by_cases last : i = n
    · subst i
      simp [neighborIDs,first]
      omega
    · simp [neighborIDs,first,last]
      omega

theorem start_degreeTwo_on_subset {n : Nat} (pos : 0 < n) {rows : CNF Nat}
    (sub : rows ⊆ guards (n+1)) (unique : rows.Nodup) : ChoicePair.DegreeTwo (start (table (query n)) rows) := by
  let s := start (table (query n)) rows
  have rowsND : (s.1.map Prod.fst).Nodup := by
    simpa only [s,start,List.zipIdx_map_fst,trim_keeps_rows pos sub] using unique
  have domainND := List.Nodup.of_map Prod.fst rowsND
  have uniqueRow := (List.nodup_map_iff_inj_on domainND).mp rowsND
  have ownerND : (s.1.map rowOwner).Nodup := by
    apply (List.nodup_map_iff_inj_on domainND).mpr
    intro p hp q hq ids
    apply uniqueRow p hp q hq
    exact (domain_shape pos sub hp).1.trans
      ((congrArg triple ids).trans (domain_shape pos sub hq).1.symm)
  intro p hp
  let near := ChoicePair.neighbors s.2 p (ChoicePair.others s.1 p)
  have bound : near.map rowOwner ⊆ neighborIDs n (rowOwner p) := by
    intro owner entered
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp entered
    obtain ⟨other,collide⟩ := List.mem_filter.mp hq
    have inside := (List.mem_filter.mp other).1
    obtain ⟨pRow,pi⟩ := domain_shape pos sub hp
    obtain ⟨qRow,qi⟩ := domain_shape pos sub inside
    have nearIndex : adjacent n (rowOwner p) (rowOwner q) := by
      by_contra far
      obtain ⟨x,hx,first⟩ := List.any_eq_true.mp collide
      obtain ⟨y,hy,fail⟩ := List.any_eq_true.mp first
      have link := compatible_far pos pi qi far (pRow ▸ hx) (qRow ▸ hy)
      have allowed : ChoicePair.allowed s.2 (offer p x) (offer q y) = true :=
        (ChoicePair.allowed_initialized (table (query n)) (options s.1) (offer p x) (offer q y)).mpr
          ⟨ChoicePair.offer_mem hp hx,ChoicePair.offer_mem inside hy,link⟩
      simp [allowed] at fail
    exact neighbor_ids pi qi nearIndex
  have filtered : near.Sublist s.1 := List.filter_sublist.trans List.filter_sublist
  have nodup : (near.map rowOwner).Nodup := (filtered.map rowOwner).nodup ownerND
  have count := nodup.length_le_of_subset bound
  have two : (neighborIDs n (rowOwner p)).length = 2 := by
    unfold neighborIDs
    split
    · rfl
    · split <;> rfl
  exact decide_eq_true (by simpa only [List.length_map,two] using count)

theorem start_degreeTwo_on_permutation {n : Nat} (pos : 0 < n) {rows : CNF Nat}
    (order : rows.Perm (guards (n+1))) : ChoicePair.DegreeTwo (start (table (query n)) rows) :=
  start_degreeTwo_on_subset pos order.subset (order.nodup_iff.mpr (guards_nodup (n+1)))

theorem start_degreeTwo {n : Nat} (pos : 0 < n) :
    ChoicePair.DegreeTwo (start (table (query n)) (guards (n+1))) :=
  start_degreeTwo_on_permutation pos (List.Perm.refl _)

theorem contraction_refutes_on_permutation {n : Nat} (pos : 0 < n) {rows : CNF Nat}
    (order : rows.Perm (guards (n+1))) : ChoicePair.run (table (query n)) rows = some true := by
  obtain ⟨b,out⟩ := ChoicePair.run_decides_degreeTwo (start_degreeTwo_on_permutation pos order)
  have scope : ChoiceLeaf.Scoped (Guarded.alphabet (query n)) rows :=
    fun _ hr _ hl => alphabet_of_guard (order.subset hr) hl
  have denies := (ChoicePair.run_exact (frame_binary n) scope out).mpr
    (fun ⟨a,base,rowsHold⟩ => unsatisfiable n
      ⟨a,base,(CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp rowsHold r
        (order.mem_iff.mpr hr)),[],List.mem_cons_self,by simp [Fits]⟩)
  simpa only [denies] using out

theorem contraction_refutes {n : Nat} (pos : 0 < n) :
    ChoicePair.run (table (query n)) (guards (n+1)) = some true :=
  contraction_refutes_on_permutation pos (List.Perm.refl _)

theorem contraction_accepts_fragment {n : Nat} (pos : 0 < n) {rows : CNF Nat}
    (sub : rows ⊆ guards (n+1)) (unique : rows.Nodup) (smaller : rows.length < n+1) :
    ChoicePair.run (table (query n)) rows = some false := by
  obtain ⟨b,out⟩ := ChoicePair.run_decides_degreeTwo (start_degreeTwo_on_subset pos sub unique)
  have scope : ChoiceLeaf.Scoped (Guarded.alphabet (query n)) rows :=
    fun _ hr _ hl => alphabet_of_guard (sub hr) hl
  have live : ChoiceLeaf.Models (frame n) rows := fragment_below_count sub smaller
  cases b with
  | false => exact out
  | true => exact (((ChoicePair.run_exact (frame_binary n) scope out).mp rfl) live).elim

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.Cycle
