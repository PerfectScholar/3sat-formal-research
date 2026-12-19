import ResidualPairPlanner
import ResidualSpareNative

/-! The incidence scan recognizes exactly the four broadcast pairs on the
previous simultaneous fixed-point family. -/
namespace CanonicalResidual.Paired

open Finset Cslib.Logic.PL Phase Phase.Spares GridBarrier

private theorem oldBroadcast (f : Key) : Broadcast (sparePairs f) 0 9 := by
  have active : vars (sparePairs f) = vars (Separator.base f) :=
    (same_names f).trans (Obligation.reinforced_vars f)
  refine ⟨by decide,active.symm ▸ Separator.range_in_base f (by decide),
    active.symm ▸ Separator.range_in_base f (by decide),?_⟩
  intro v used va vb s
  rw [active] at used
  cases s
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨used,va,vb⟩,rfl⟩)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v,used,rfl⟩)))

private theorem witness_name (f : Key) (v : Nat) (lower : 19 ≤ v) (upper : v ≤ 21) :
    v ∈ vars (sparePairs f) := by
  rw [same_names,Obligation.reinforced_vars]
  have root : 2 ∈ vars (Separator.seed f) :=
    Obligation.sourceRoots_seed f (Finset.mem_insert_self _ _)
  let i : Fin 9 := ⟨v-18,by omega⟩
  have seen := Obligation.cell_in_base f root i
  have equality : shift 2 i.val = v := by change 9*2+(v-18) = v; omega
  exact equality ▸ seen

private theorem negative_match {a b v x y w : Nat} (ab : a < b) (xy : x < y)
    (same : busRow a b v false = busRow x y w false) : (a,b) = (x,y) := by
  have aIn : (a,true) ∈ busRow x y w false := same ▸ (by simp [busRow])
  have bIn : (b,true) ∈ busRow x y w false := same ▸ (by simp [busRow])
  simp [busRow] at aIn bIn
  have first : a = x := by omega
  have second : b = y := by omega
  exact Prod.ext first second

private theorem mixed_notGrid {a b v r : Nat} : busRow a b v false ∉ gridOf balancedShape r := by
  intro seen
  obtain ⟨row,used,eq⟩ := mem_rename.mp seen
  have uniform : ∀ c ∈ balancedRows, ∃ s : Bool, ∀ l ∈ c, l.2 = s := by decide
  obtain ⟨s,values⟩ := uniform row used
  have extract (l : Literal Nat) (present : l ∈ busRow a b v false) : l.2 = s := by
    rw [← eq] at present
    obtain ⟨old,prior,rfl⟩ := Finset.mem_map.mp present
    exact values old prior
  have positive := extract (a,true) (by simp [busRow])
  have negative := extract (v,false) (by simp [busRow])
  rw [← positive] at negative
  contradiction

private theorem classifyNegative {f : Key} {a b v : Nat} (ab : a < b)
    (lower : 19 ≤ v) (upper : v ≤ 21) (seen : busRow a b v false ∈ sparePairs f) :
    (a,b) = (0,9) ∨ ∃ i : Fin 3, (a,b) = (lo i,hi i) := by
  have neg : (v,false) ∈ busRow a b v false := by simp [busRow]
  rcases Finset.mem_union.mp seen with reinforced | extra
  · rcases Finset.mem_union.mp reinforced with anchored | linksGuards
    · rcases Finset.mem_union.mp anchored with base | positive
      · rcases Finset.mem_union.mp base with lifted | tiles
        · obtain ⟨row,_,eq⟩ := mem_rename.mp lifted
          rw [← eq] at neg
          obtain ⟨old,_,e⟩ := Finset.mem_map.mp neg
          have index := congrArg Prod.fst e
          change 9*old.1 = v at index
          omega
        · obtain ⟨r,_,part⟩ := Finset.mem_biUnion.mp tiles
          exact (mixed_notGrid part).elim
      · obtain ⟨w,_,eq⟩ := Finset.mem_image.mp positive
        rw [← eq] at neg
        simp [Separator.link] at neg
    · rcases Finset.mem_union.mp linksGuards with negative | guards
      · obtain ⟨w,_,eq⟩ := Finset.mem_image.mp negative
        exact Or.inl (negative_match ab (by decide) eq.symm)
      · obtain ⟨r,_,guard⟩ := Finset.mem_biUnion.mp guards
        rcases Finset.mem_insert.mp guard with eq | member
        · rw [eq] at neg
          simp [Obligation.guard] at neg
          omega
        · rw [Finset.mem_singleton.mp member] at neg
          simp [Obligation.guard] at neg
          omega
  · obtain ⟨i,_,fromPair⟩ := Finset.mem_biUnion.mp extra
    obtain ⟨w,_,either⟩ := Finset.mem_biUnion.mp fromPair
    rcases Finset.mem_insert.mp either with eq | member
    · rw [eq] at neg
      simp [busRow] at neg
    · have order : lo i < hi i := by unfold lo hi; omega
      exact Or.inr ⟨i,negative_match ab order (Finset.mem_singleton.mp member)⟩

def spareEdges : Finset (Nat × Nat) :=
  insert (0,9) ((Finset.univ : Finset (Fin 3)).image fun i => (lo i,hi i))

theorem edges_sparePairs (f : Key) : edges (sparePairs f) = spareEdges := by
  ext ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨order,broad⟩ := edge_spec.mp h
    have third : ∃ v : Nat, 19 ≤ v ∧ v ≤ 21 ∧ v ≠ a ∧ v ≠ b := by
      by_contra fail
      have a19 : 19 = a ∨ 19 = b := by by_contra h; exact fail ⟨19,by omega⟩
      have a20 : 20 = a ∨ 20 = b := by by_contra h; exact fail ⟨20,by omega⟩
      have a21 : 21 = a ∨ 21 = b := by by_contra h; exact fail ⟨21,by omega⟩
      omega
    obtain ⟨v,lower,upper,left,right⟩ := third
    rcases classifyNegative order lower upper (broad.2.2.2 v (witness_name f v lower upper) left right false)
        with anchors | ⟨i,spare⟩
    · exact Finset.mem_insert.mpr (Or.inl anchors)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,spare.symm⟩))
  · intro listed
    rcases Finset.mem_insert.mp listed with eq | fromPair
    · cases eq
      exact edge_spec.mpr ⟨by decide,oldBroadcast f⟩
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp fromPair
      cases eq
      exact edge_spec.mpr ⟨by unfold lo hi; omega,has_broadcast f i⟩

def sparePlan : Row := {(0,true),(9,true),(2,true),(11,true),
  (3,true),(12,true),(4,true),(13,true)}

theorem plan_sparePairs (f : Key) : plan (sparePairs f) = sparePlan := by
  rw [plan,edges_sparePairs]
  decide

end CanonicalResidual.Paired

#print axioms CanonicalResidual.Paired.edges_sparePairs
#print axioms CanonicalResidual.Paired.plan_sparePairs
