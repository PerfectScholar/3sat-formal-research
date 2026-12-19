import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotient
import PropagationRepair

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity
open SignedSharing (Triple)
open SignedPropagationSubstitution (tautology)
open PropagationRepair (opposite)
open CommonQuotient (Plan lookup)

set_option maxHeartbeats 750000

abbrev Row := Cslib.Logic.PL.Clause Nat
abbrev Lit := Literal Nat

def Shares (p : Plan) (r : Triple) : Prop :=
  (lookup p r.1).1 = (lookup p r.2.1).1 ∨
  (lookup p r.1).1 = (lookup p r.2.2).1 ∨
  (lookup p r.2.1).1 = (lookup p r.2.2).1

private theorem complement_ne (l : Lit) : opposite l ≠ l := by
  rcases l with ⟨x,b⟩
  cases b <;> simp [opposite]

private theorem same_name {l m : Lit} (eq : l.1 = m.1) : l = m ∨ opposite l = m := by
  rcases l with ⟨x,b⟩
  rcases m with ⟨y,c⟩
  change x = y at eq
  subst y
  cases b <;> cases c <;> simp [opposite]

private theorem equal_if_tidy {c : Row} (keep : tautology c = false)
    {l m : Lit} (seenL : l ∈ c) (seenM : m ∈ c) (eq : l.1 = m.1) : l = m := by
  apply (same_name eq).resolve_right
  intro same
  have dropped : tautology c = true :=
    List.any_eq_true.mpr ⟨l,seenL,List.contains_iff_mem.mpr (same.symm ▸ seenM)⟩
  rw [keep] at dropped
  contradiction

private theorem short_triplet {l m n : Lit} (keep : tautology [l,m,n] = false)
    (same : l.1 = m.1 ∨ l.1 = n.1 ∨ m.1 = n.1) :
    ([l,m,n] : Row).dedup.length ≤ 2 := by
  have fit (a b : Lit) (subset : ([l,m,n] : Row) ⊆ [a,b]) :
      ([l,m,n] : Row).dedup.length ≤ 2 :=
    (List.nodup_dedup _).length_le_of_subset (fun v hv => subset (List.mem_dedup.mp hv))
  rcases same with one | two | three
  · have eq := equal_if_tidy keep (l := l) (m := m) (by simp) (by simp) one
    exact fit l n (by subst m; simp)
  · have eq := equal_if_tidy keep (l := l) (m := n) (by simp) (by simp) two
    exact fit l m (by subst n; simp)
  · have eq := equal_if_tidy keep (l := m) (m := n) (by simp) (by simp) three
    exact fit l m (by subst n; simp)

private theorem long_triplet {l m n : Lit}
    (apart : ¬ (l.1 = m.1 ∨ l.1 = n.1 ∨ m.1 = n.1)) :
    tautology [l,m,n] = false ∧ ([l,m,n] : Row).dedup.length = 3 := by
  have dlm : l.1 ≠ m.1 := fun h => apart (.inl h)
  have dln : l.1 ≠ n.1 := fun h => apart (.inr (.inl h))
  have dmn : m.1 ≠ n.1 := fun h => apart (.inr (.inr h))
  have uniqueName {a b : Lit} (inA : a ∈ [l,m,n]) (inB : b ∈ [l,m,n])
      (equal : a.1 = b.1) : a = b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inA inB
    rcases inA with rfl | rfl | rfl <;> rcases inB with rfl | rfl | rfl <;>
      simp_all
  refine ⟨Bool.eq_false_iff.mpr ?_,?_⟩
  · intro hit
    obtain ⟨a,seen,pair⟩ := List.any_eq_true.mp hit
    have flipped := List.contains_iff_mem.mp pair
    exact complement_ne a ((uniqueName seen flipped rfl).symm)
  · have neq (a b : Lit) (h : a.1 ≠ b.1) : a ≠ b := fun eq => h (congrArg Prod.fst eq)
    have fine : ([l,m,n] : Row).Nodup := by simp [neq l m dlm,neq l n dln,neq m n dmn]
    rw [List.dedup_eq_self.mpr fine]
    rfl

private theorem compiled_clause_binary {p : Plan} {t : Triple} {c : Row} (fromRow : c ∈ Anchors.rowCNF t)
    (shares : Shares p t) (keep : tautology (c.map (SignedPropagationSubstitution.rename (lookup p))) = false) :
    (c.map (SignedPropagationSubstitution.rename (lookup p))).dedup.length ≤ 2 := by
  simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at fromRow
  rcases fromRow with rfl | rfl <;> exact short_triplet keep shares

theorem contract_binary_iff {s : State} (width : Width s) (p : Plan) :
    BinaryBasis.Binary (contract p (formula s)) ↔ ∀ t ∈ s.2,Shares p t := by
  constructor
  · intro thin t used
    by_contra different
    let original : Row := [(t.1,false),(t.2.1,true),(t.2.2,true)]
    let renamed := original.map (SignedPropagationSubstitution.rename (lookup p))
    have facts : tautology renamed = false ∧ renamed.dedup.length = 3 :=
      long_triplet (show ¬ Shares p t from different)
    have input : original ∈ formula s := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨t,used,by simp [original,Anchors.rowCNF]⟩)
    have retained : renamed.dedup ∈ contract p (formula s) :=
      List.mem_map.mpr ⟨renamed,List.mem_filter.mpr
        ⟨List.mem_map_of_mem input,by simp [facts.1]⟩,rfl⟩
    have impossible := thin _ retained
    omega
  · intro source row retained
    obtain ⟨written,pass,rfl⟩ := List.mem_map.mp retained
    obtain ⟨seen,keep⟩ := List.mem_filter.mp pass
    obtain ⟨original,input,rfl⟩ := List.mem_map.mp seen
    have keepFalse : tautology (original.map (SignedPropagationSubstitution.rename (lookup p))) = false := by simpa using keep
    rcases List.mem_append.mp input with board | raw
    · exact (List.dedup_sublist _).length_le.trans (by simpa using width original board)
    · obtain ⟨t,chosen,inRow⟩ := List.mem_flatMap.mp raw
      exact compiled_clause_binary inRow (source t chosen) keepFalse

theorem decides_iff {s : State} (width : Width s) :
    (decide s).isSome = true ↔ ∀ t ∈ s.2,Shares (buildPlan s) t := by
  have gate : (decide s).isSome = true ↔ BinaryBasis.Binary (reduce s) := by
    let f := reduce s
    change (if f.all (fun r => Decidable.decide (r.length ≤ 2)) then some (TwoSAT.solve f) else none).isSome =
      true ↔ ∀ r ∈ f,r.length ≤ 2
    have all : f.all (fun r => Decidable.decide (r.length ≤ 2)) = true ↔ ∀ r ∈ f,r.length ≤ 2 := by
      simp [List.all_eq_true]
    rw [← all]
    cases h : f.all (fun r => Decidable.decide (r.length ≤ 2)) <;> simp [h]
  exact gate.trans (contract_binary_iff width _)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient
