import ResidualNAEChainRewrite

/-! Exact support of the removed chain yields a global descent even at shared boundaries. -/
namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL

def active (f : CNF Nat) : Finset Nat := f.vars.toFinset
def clauseNames (r : Clause Nat) : Finset Nat := (r.map Prod.fst).toFinset
def potential (f : CNF Nat) : Nat := (active f).card + f.length
def fuel (f : CNF Nat) : Nat := f.vars.length + f.length

theorem potential_le_fuel (f : CNF Nat) : potential f ≤ fuel f :=
  Nat.add_le_add_right (List.toFinset_card_le _) _

theorem active_append (f g : CNF Nat) : active (f++g) = active f ∪ active g := by
  simp [active,CNF.vars,List.flatten_append,List.map_append,List.toFinset_append]

private theorem pair_names (r : Clause Nat) : active (NAEChain.pair r) = clauseNames r := by
  simp [active,clauseNames,CNF.vars,NAEChain.pair,NAEChain.negate,List.map_map,Function.comp_def]

theorem chain_names (k start : Nat) (r : Clause Nat) (size : r.length = k+3) :
    active (NAEChain.formula k start r) = clauseNames r ∪ helpers start k := by
  induction k generalizing start r with
  | zero => simpa [NAEChain.formula,helpers] using pair_names r
  | succ k ih =>
    obtain ⟨x,y,z,rest,rfl⟩ := three_prefix r (by omega)
    have sizeTail : ((start,false)::z::rest).length = k+3 := by
      simp only [List.length_cons] at size ⊢
      omega
    rw [NAEChain.formula,active_append,pair_names,ih _ _ sizeTail,helpers_succ]
    ext v
    simp only [clauseNames,List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
      Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false]
    tauto

def retained (p : Trial) : Finset Nat := active (frame p) ∪ clauseNames (boundary p)

private theorem original_names (p : Trial) : active p.1 = active (frame p) ∪ active (fragment p) := by
  calc
    _ = active (p.1.take p.2.1 ++ (fragment p ++ p.1.drop (p.2.1+span p.2.2))) := congrArg active (split_rows p).symm
    _ = _ := by
      simp only [frame,active_append]
      ext v
      simp only [Finset.mem_union]
      tauto

theorem accepted_old_names {p : Trial} (yes : valid p = true) :
    active p.1 = retained p ∪ helpers (oldBase p) (helpersCount p.2.2) := by
  obtain ⟨large,rebuild,_,_,_,_⟩ := valid_parts yes
  have low : 2*p.2.2 ≤ p.2.2*p.2.2 := Nat.mul_le_mul_right _ (by omega)
  have size : (boundary p).length = helpersCount p.2.2+3 := by
    change (recover (fragment p) p.2.2).length = helpersCount p.2.2+3
    rw [recover_length _ _ large,pow_two,helpersCount]
    omega
  rw [original_names p,rebuild,Executable.print_eq _ _ _ size,chain_names _ _ _ size,retained,Finset.union_assoc]

private theorem retained_disjoint {p : Trial} (yes : valid p = true) :
    Disjoint (retained p) (helpers (oldBase p) (helpersCount p.2.2)) := by
  obtain ⟨_,_,old,_,apart,_⟩ := valid_parts yes
  apply Finset.disjoint_left.mpr
  intro v seen inHelpers
  rcases Finset.mem_union.mp seen with inFrame | inBoundary
  · exact apart_old p apart v (List.mem_toFinset.mp inFrame) inHelpers
  · obtain ⟨l,used,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inBoundary)
    have before : l.1 < oldBase p := of_decide_eq_true (List.all_eq_true.mp old l used)
    exact (Nat.not_le_of_gt before) (mem_helpers.mp inHelpers).1

theorem accepted_new_names {p : Trial} (yes : valid p = true) :
    active (output p) ⊆ retained p ∪ helpers (newBase p.1) (8*p.2.2+4) := by
  have size : (boundary p).length = p.2.2^2 := recover_length _ _ (valid_parts yes).1
  intro v used
  rw [output,active_append] at used
  rcases Finset.mem_union.mp used with old | made
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ old)
  · have printed : v ∈ (NAEGrid.Executable.formula (boundary p,newBase p.1,p.2.2)).vars := List.mem_toFinset.mp made
    rcases NAEGrid.Executable.formula_name_cases size printed with external | auxiliary
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr external))
    · exact Finset.mem_union_right _ auxiliary

theorem output_names_subset {p : Trial} (yes : valid p = true) :
    active (output p) ⊆ active p.1 ∪ helpers (newBase p.1) (8*p.2.2+4) := by
  intro v used
  rcases Finset.mem_union.mp (accepted_new_names yes used) with old | fresh
  · have present : v ∈ active p.1 := (accepted_old_names yes).symm ▸ Finset.mem_union_left _ old
    exact Finset.mem_union_left _ present
  · exact Finset.mem_union_right _ fresh

theorem output_decreases {p : Trial} (yes : valid p = true) : potential (output p) < potential p.1 := by
  have source : (active p.1).card = (retained p).card + helpersCount p.2.2 := by
    rw [accepted_old_names yes,Finset.card_union_of_disjoint (retained_disjoint yes),helpers_card]
  have dest := (Finset.card_le_card (accepted_new_names yes)).trans (Finset.card_union_le _ _)
  rw [helpers_card] at dest
  have lengthSource := frame_length p
  have exactDest : (output p).length = (frame p).length + (NAEGrid.Executable.formula (gridInput p)).length :=
    List.length_append
  have balance := (accepted_cost yes).2
  unfold potential
  omega

theorem locate_valid {f : CNF Nat} {c : Candidate} (h : locate f = some c) : valid (f,c) = true :=
  List.find?_some (p := fun a : Candidate => valid (f,a)) h

theorem rewrite_decreases {f : CNF Nat} {c : Candidate} (h : locate f = some c) :
    potential (rewrite f) < potential f := by
  simpa only [rewrite,h,Option.elim_some] using output_decreases (locate_valid h)

theorem rewrite_potential (f : CNF Nat) : potential (rewrite f) ≤ potential f := by
  cases h : locate f with
  | none => simp [rewrite,h]
  | some c => exact (rewrite_decreases h).le

def saturate (f : CNF Nat) : CNF Nat := rewrite^[fuel f] f

private theorem iterate_when_none {f : CNF Nat} (h : locate f = none) (n : Nat) : rewrite^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [rewrite,h]

theorem iterate_fixed (n : Nat) (f : CNF Nat) (enough : potential f ≤ n) : locate (rewrite^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    cases h : locate f with
    | none => exact h
    | some c => have smaller := rewrite_decreases h; omega
  | succ n ih =>
    cases h : locate f with
    | none => rwa [iterate_when_none h]
    | some c =>
      rw [Function.iterate_succ_apply]
      exact ih _ (by have smaller := rewrite_decreases h; omega)

theorem saturate_fixed (f : CNF Nat) : locate (saturate f) = none := iterate_fixed _ _ (potential_le_fuel f)

theorem saturate_sat (f : CNF Nat) : (saturate f).Satisfiable ↔ f.Satisfiable := by
  unfold saturate
  induction fuel f with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply'] using (rewrite_sat _).trans ih

theorem saturate_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) : ∀ r ∈ saturate f, r.length ≤ 3 := by
  unfold saturate
  induction fuel f with
  | zero => exact width
  | succ n ih => simpa only [Function.iterate_succ_apply'] using rewrite_width ih

end CanonicalResidual.NAEChain.Rewrite

#print axioms CanonicalResidual.NAEChain.Rewrite.output_decreases
#print axioms CanonicalResidual.NAEChain.Rewrite.saturate_fixed
#print axioms CanonicalResidual.NAEChain.Rewrite.saturate_sat
