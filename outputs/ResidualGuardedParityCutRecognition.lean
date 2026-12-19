import ResidualGuardedParityCut
import ResidualGuardedParityPathNative
import ResidualSemanticBinary

/-! Comparing two exact suffix profiles is coNP-hard even across a single shared name. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Recognition

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffinePropagationBarrier (original)

def leftSide : CNF Nat := [[(0,true),(0,false)]]

def suffix (f : CNF Nat) : CNF Nat :=
  [(0,true),(1,false)] :: (SemanticBinary.native f).relabel Nat.succ

def compile (f : CNF Nat) : PathInput :=
  ⟨encode (leftSide ++ suffix f),⟨(leftSide ++ suffix f).length,rfl,fun _ hc => labelled_guard _ hc⟩⟩

theorem single_shared (f : CNF Nat) : shared leftSide (suffix f) = {0} := by
  have left : scope leftSide = {0} := by
    ext x
    simp [mem_scope,leftSide]
  have right : 0 ∈ scope (suffix f) :=
    mem_scope.mpr ⟨_,List.mem_cons_self,true,List.mem_cons_self⟩
  rw [shared,left]
  ext x
  simp only [Finset.mem_inter,Finset.mem_singleton]
  exact ⟨And.left,fun h => ⟨h,h.symm ▸ right⟩⟩

private theorem relabel_nonzero {f : CNF Nat} {c : Clause Nat} {l : Literal Nat}
    (hc : c ∈ f.relabel Nat.succ) (hl : l ∈ c) : l.1 ≠ 0 := by
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
  exact Nat.succ_ne_zero a.1

theorem one_polarity (f : CNF Nat) {c : Clause Nat} (hc : c ∈ suffix f) {l : Literal Nat}
    (hl : l ∈ c) (sharedName : l.1 ∈ shared leftSide (suffix f)) : l.2 = true := by
  have eq : l.1 = 0 := by simpa only [single_shared,Finset.mem_singleton] using sharedName
  rcases List.mem_cons.mp hc with rfl | inside
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;> simp at *
  · exact (relabel_nonzero inside hl eq).elim

private theorem legal (f : CNF Nat) : ∀ c ∈ leftSide ++ suffix f, 0 < c.length ∧ c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with before | after
  · obtain rfl := List.mem_singleton.mp before
    decide
  rcases List.mem_cons.mp after with rfl | after
  · decide
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp after
  rw [Clause.length_relabel]
  have positive : d ≠ [] := by
    rintro rfl
    have yes : (SemanticBinary.native f).eval (fun _ => false) = true := SemanticBinary.zero_model _
    have impossible := (CNF.eval_eq_true_iff ..).mp yes [] hd
    simp at impossible
  exact ⟨List.length_pos_iff.mpr positive,SemanticBinary.guarded_width _ d hd⟩

def Reply (q : PathInput) (bit : Bool) (a : Assignment) : Prop :=
  ∃ b : Assignment, b ∘ original = Function.update a 0 bit ∧ AffineUnitPropagation.Holds q.1 b

theorem reply_exact (f : CNF Nat) (bit : Bool) (a : Assignment) :
    Reply (compile f) bit a ↔
      (bit = true ∨ a 1 = false) ∧ (SemanticBinary.native f).eval (a ∘ Nat.succ) = true := by
  have agrees : Function.update a 0 bit ∘ Nat.succ = a ∘ Nat.succ := by
    funext v
    exact Function.update_of_ne (Nat.succ_ne_zero v) bit a
  change (∃ b : Assignment, b ∘ original = Function.update a 0 bit ∧
    AffineUnitPropagation.Holds (encode (leftSide ++ suffix f)) b) ↔ _
  rw [projection _ (legal f),CNF.eval_append,Bool.and_eq_true]
  cases bit <;> simp [leftSide,suffix,CNF.eval_cons,Clause.eval_cons,Literal.eval,CNF.eval_relabel,agrees]

theorem both_feasible (f : CNF Nat) (bit : Bool) : Reply (compile f) bit (fun _ => false) := by
  exact (reply_exact f bit _).mpr ⟨Or.inr rfl,SemanticBinary.zero_model _⟩

def Equivalent (q : PathInput) : Prop := ∀ a, Reply q false a ↔ Reply q true a

theorem equivalent_iff (f : CNF Nat) : Equivalent (compile f) ↔ f ∉ ThreeSAT := by
  constructor
  · intro equal yes
    obtain ⟨u,model,on⟩ := (SemanticBinary.native_active_iff f).mpr yes
    let a : Assignment := fun v => u (v-1)
    have undo : a ∘ Nat.succ = u := by funext v; simp [a]
    have right := (reply_exact f true a).mpr ⟨Or.inl rfl,undo.symm ▸ model⟩
    have off := ((reply_exact f false a).mp ((equal a).mpr right)).1
    simp [a,on] at off
  · intro no a
    rw [reply_exact,reply_exact]
    constructor
    · exact fun h => ⟨Or.inl rfl,h.2⟩
    · intro h
      refine ⟨Or.inr ?_,h.2⟩
      by_contra bad
      exact no ((SemanticBinary.native_active_iff f).mp
        ⟨a ∘ Nat.succ,h.2,Bool.eq_true_of_not_eq_false bad⟩)

theorem compile_poly : ComputableInPolyTime compile encCNF encPath := by
  have succ : ComputableInPolyTime Nat.succ encNat encNat := binary_add' id' (const 1)
  have shifted := (CNF.computableInPolyTime_relabel succ).comp SemanticBinary.native_poly
  have joined := listAppend' (const leftSide) (cons' (const ([(0,true),(1,false)] : Clause Nat)) shifted)
  exact (encode_poly.comp joined).of_enc_eq (fun _ => rfl)

def Mergeable : Set PathInput := {q | Equivalent q}

theorem mergeable_hard : coNPHard encPath Mergeable :=
  ThreeSAT_npHard.compl.trans ⟨compile,compile_poly,fun f => (equivalent_iff f).symm⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Recognition

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Recognition.single_shared
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Recognition.one_polarity
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Recognition.reply_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Recognition.both_feasible
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Recognition.mergeable_hard
