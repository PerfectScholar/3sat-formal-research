import ResidualGuardedParityDelayedSyndromeCNFFrontierLower

/-! Paired clauses with one private variable per pair yield an all-orders table lower bound. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.Clique

open Cslib.Logic.PL
open Cofactor (Assignment)
open TernaryTable (Table)

abbrev name := SignatureImage.original
abbrev witness := SignatureImage.coordinate

def primary (n : Nat) : Finset Nat := (Finset.range n).image name

def row (i j : Nat) (sign : Bool) : Clause Nat :=
  [(name i,sign),(name j,sign),(witness i j,sign)]

def formula (n : Nat) : CNF Nat :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    if i < j then [row i j true,row i j false] else []

theorem row_mem {n i j : Nat} (hi : i < n) (hj : j < n) (ordered : i < j) (b : Bool) :
    row i j b ∈ formula n := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩⟩
  rw [ite_eq_left ordered]
  cases b <;> simp

theorem row_cases {n : Nat} {r : Clause Nat} (h : r ∈ formula n) :
    ∃ i < n, ∃ j < n, i < j ∧ ∃ b, r = row i j b := by
  obtain ⟨i,hi,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,listed⟩ := List.mem_flatMap.mp hs
  by_cases order : i < j
  · rw [ite_eq_left order] at listed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨i,List.mem_range.mp hi,j,List.mem_range.mp hj,order,true,rfl⟩
    · exact ⟨i,List.mem_range.mp hi,j,List.mem_range.mp hj,order,false,rfl⟩
  · simp [order] at listed

theorem primary_card (n : Nat) : (primary n).card = n := by
  rw [primary,Finset.card_image_of_injective,Finset.card_range]
  intro x y eq
  change 2*x = 2*y at eq
  omega

private theorem primary_mem {n i : Nat} (hi : i < n) : name i ∈ primary n :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)

private theorem primary_cases {n v : Nat} (h : v ∈ primary n) : ∃ i < n, name i = v := by
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
  exact ⟨i,Finset.mem_range.mp hi,eq⟩

theorem pair_cooccurs (n : Nat) : PairCooccurs (formula n) (primary n) := by
  intro u hu v hv aside
  obtain ⟨i,hi,rfl⟩ := primary_cases hu
  obtain ⟨j,hj,rfl⟩ := primary_cases hv
  have diff : i ≠ j := fun eq => aside (congrArg name eq)
  rcases lt_or_gt_of_ne diff with forward | backward
  · exact ⟨row i j true,row_mem hi hj forward true,by simp [row],by simp [row]⟩
  · exact ⟨row j i true,row_mem hj hi backward true,by simp [row],by simp [row]⟩

theorem primary_used {n : Nat} (large : 2 ≤ n) : ∀ v ∈ primary n, v ∈ (formula n).vars := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := primary_cases hv
  by_cases first : i = 0
  · subst i
    exact CNF.mem_vars.mpr ⟨row 0 1 true,row_mem hi (by omega) (by decide) true,true,by simp [row]⟩
  · exact CNF.mem_vars.mpr
      ⟨row 0 i true,row_mem (by omega) hi (by omega) true,true,by simp [row]⟩

theorem row_primary_count {n : Nat} {r : Clause Nat} (h : r ∈ formula n) :
    (primary n ∩ (r.map Prod.fst).toFinset).card ≤ 2 := by
  obtain ⟨i,_,j,_,_,b,rfl⟩ := row_cases h
  have sub : primary n ∩ ((row i j b).map Prod.fst).toFinset ⊆ {name i,name j} := by
    intro v hv
    obtain ⟨main,inRow⟩ := Finset.mem_inter.mp hv
    have here := List.mem_toFinset.mp inRow
    simp only [row,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with same | same | odd
    · exact Finset.mem_insert.mpr (.inl same)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr same))
    · obtain ⟨k,_,even⟩ := primary_cases main
      have eq := even.trans odd
      change 2*k = 2*Nat.pair i j+1 at eq
      omega
  exact (Finset.card_le_card sub).trans (by simpa using Finset.card_insert_le (a := name i) ({name j} : Finset Nat))

def extend (a : Assignment) : Assignment := fun v =>
  if v % 2 = 0 then a v else !a (name (Nat.unpair (v/2)).1)

theorem extend_primary (a : Assignment) (i : Nat) : extend a (name i) = a (name i) := by
  unfold extend
  exact ite_eq_left (by change (2*i)%2=0; omega)

private theorem extend_witness (a : Assignment) (i j : Nat) : extend a (witness i j) = !a (name i) := by
  have odd : ¬ (witness i j)%2=0 := by change ¬ (2*Nat.pair i j+1)%2=0; omega
  have idx : (witness i j)/2 = Nat.pair i j := by change (2*Nat.pair i j+1)/2 = _; omega
  simp only [extend,ite_eq_right odd,idx,Nat.unpair_pair]

theorem extend_model (n : Nat) (a : Assignment) : (formula n).eval (extend a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,j,_,_,b,rfl⟩ := row_cases hr
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases same : a (name i) = b
  · exact ⟨(name i,b),by simp [row],(extend_primary a i).trans same⟩
  · have other (x y : Bool) : x ≠ y → (!x) = y := by cases x <;> cases y <;> decide
    exact ⟨(witness i j,b),by simp [row],(extend_witness a i j).trans (other _ _ same)⟩

theorem extends_all (n : Nat) : ExtendsAll (formula n) (primary n) := by
  intro a
  exact ⟨extend a,extend_model n a,fun _ hv => by
    obtain ⟨i,_,rfl⟩ := primary_cases hv
    exact extend_primary a i⟩

theorem all_orders_lower {n : Nat} (large : 2 ≤ n) {f : CNF Nat} (order : f.Perm (formula n)) :
    ∃ left right : CNF Nat, ∃ states : Table, f = left ++ right ∧ Reach f left right states ∧
      n-2 ≤ (GuardedCoreProjection.interface left right).length ∧ 2^(n-2) ≤ states.length := by
  have nonempty : (primary n).Nonempty := ⟨name 0,primary_mem (by omega)⟩
  have used : ∀ v ∈ primary n, v ∈ f.vars := by
    intro v hv
    obtain ⟨cl,hcl,b,literal⟩ := CNF.mem_vars.mp (primary_used large v hv)
    exact CNF.mem_vars.mpr ⟨cl,order.mem_iff.mpr hcl,b,literal⟩
  have pairs : PairCooccurs f (primary n) := by
    intro u hu v hv apart
    obtain ⟨cl,hcl,left,right⟩ := pair_cooccurs n u hu v hv apart
    exact ⟨cl,order.mem_iff.mpr hcl,left,right⟩
  have support : ExtendsAll f (primary n) := by
    intro a
    obtain ⟨b,sat,agree⟩ := extends_all n a
    exact ⟨b,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp sat r (order.mem_iff.mp hr)),agree⟩
  simpa only [primary_card] using
    cooccurrence_table_lower nonempty used pairs (fun r hr => row_primary_count (order.mem_iff.mp hr)) support

theorem drop_shared {n : Nat} (g : CNF Nat)
    (privateOff : ∀ v ∈ GuardedCoreProjection.interface (formula n) g, v ∈ primary n) :
    (formula n ++ g).Satisfiable ↔ g.Satisfiable := by
  constructor
  · rintro ⟨a,both⟩
    rw [CNF.eval_append,Bool.and_eq_true] at both
    exact ⟨a,both.2⟩
  · rintro ⟨a,sat⟩
    obtain ⟨b,filler,agrees⟩ := extends_all n a
    let merged := GuardedCoreProjection.merge (formula n) a b
    have core := GuardedCoreProjection.merge_core (formula n) a b
    have tail := GuardedCoreProjection.merge_remainder (formula n) g a b (fun v hv => agrees v (privateOff v hv))
    exact ⟨merged,by simp only [merged,CNF.eval_append,core,tail,filler,sat,Bool.and_self]⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.Clique

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.Clique.all_orders_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.Clique.drop_shared
