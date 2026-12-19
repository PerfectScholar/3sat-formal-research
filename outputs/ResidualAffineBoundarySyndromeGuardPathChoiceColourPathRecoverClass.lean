import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathRecoverNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)

set_option maxHeartbeats 1350000
set_option maxRecDepth 4450

def three (f : CNF Nat) : Bool := f.all (fun c => decide (c.length ≤ 3))

def Language : Set (CNF Nat) := {f | recognizable f = true ∧ f.Satisfiable}

def rejected : CNF Nat := rawBank [[]]

def encode (f : CNF Nat) : CNF Nat := if three f then realizedCNF f else rejected

theorem three_exact (f : CNF Nat) : three f = true ↔ ∀ c ∈ f,c.length ≤ 3 := by
  simp [three,List.all_eq_true]

theorem three_poly : ComputableInPolyTime three encCNF encBool := by
  have width : ComputableInPolyTime (fun f : CNF Nat => f.all (fun c => decide (c.length ≤ 3))) encCNF encBool :=
    allWithInput (test := fun (_ : CNF Nat) c => decide (c.length ≤ 3)) id'
      (unary_le' ((length_list BatchBinary.encLit).comp (snd encCNF BatchBinary.encRow)) (const (encOut := encUnary) 3))
  exact width

theorem rejected_unsat : ¬ rejected.Satisfiable := by
  intro hasModel
  obtain ⟨a,_,localPaths⟩ := (raw_exact [[]]).mp hasModel
  have accepted := localPaths [] (by simp)
  have impossible : keeps a [] = false := (keeps_iff_mismatch a []).trans rfl
  exact Bool.noConfusion (impossible.symm.trans accepted)

theorem encode_recognized (f : CNF Nat) : recognizable (encode f) = true := by
  unfold encode
  split
  · exact (recognizes_exact _).mpr ⟨(fromCNF f).2,rfl⟩
  · exact (recognizes_exact _).mpr ⟨[[]],rfl⟩

theorem encode_exact (f : CNF Nat) : (encode f).Satisfiable ↔ f ∈ ThreeSAT := by
  change (if three f then realizedCNF f else rejected).Satisfiable ↔
    (∀ c ∈ f,c.length ≤ 3) ∧ f.Satisfiable
  split
  · rename_i yes
    rw [realizedCNF_exact]
    exact ⟨fun sat => ⟨(three_exact f).mp yes,sat⟩,And.right⟩
  · rename_i no
    exact ⟨fun sat => (rejected_unsat sat).elim,fun yes => (no ((three_exact f).mpr yes.1)).elim⟩

theorem encode_poly : ComputableInPolyTime encode encCNF encCNF :=
  three_poly.ite realizedCNF_poly (const rejected)

theorem language_hard : NPHard encCNF Language := by
  have red : PolyTimeReducible encCNF encCNF ThreeSAT Language := by
    refine ⟨encode,encode_poly,fun f => ?_⟩
    exact ⟨fun good => ⟨encode_recognized f,(encode_exact f).mpr good⟩,fun good => (encode_exact f).mp good.2⟩
  exact ThreeSAT_npComplete.2.trans red

def screen (f : CNF Nat) : CNF Nat := if recognizable f then f else [[]]

theorem screen_poly : ComputableInPolyTime screen encCNF encCNF :=
  recognizable_poly.ite id' (const [[]])

theorem screen_exact (f : CNF Nat) : screen f ∈ ThreeSAT ↔ f ∈ Language := by
  change ((∀ c ∈ screen f,c.length ≤ 3) ∧ (screen f).Satisfiable) ↔
    recognizable f = true ∧ f.Satisfiable
  unfold screen
  split
  · rename_i yes
    obtain ⟨bs,rfl⟩ := (recognizes_exact f).mp yes
    exact ⟨fun sat => ⟨yes,sat.2⟩,fun sat => ⟨raw_ternary bs,sat.2⟩⟩
  · rename_i no
    constructor
    · rintro ⟨_,a,sat⟩
      simp [CNF.eval_cons,Clause.eval_nil] at sat
    · exact fun y => (no y.1).elim

theorem language_complete : NPComplete encCNF Language := by
  have red : PolyTimeReducible encCNF encCNF Language ThreeSAT :=
    ⟨screen,screen_poly,fun f => (screen_exact f).symm⟩
  exact ⟨red.mem_NP ThreeSAT_npComplete.1,language_hard⟩

theorem rawBank_injective : Function.Injective rawBank := by
  intro left right same
  simpa only [recover_exact] using congrArg recover same

theorem recognized_projection {f : CNF Nat} (yes : recognizable f = true) (a : Assignment) :
    (∃ model : Assignment,f.eval model = true ∧ Designated (recover f) a model) ↔
      Holds ([],recover f) a := by
  obtain ⟨bank,rfl⟩ := (recognizes_exact f).mp yes
  simpa only [recover_exact] using raw_pointwise bank a

theorem P_eq_NP_of_recognized_solver (solve : CNF Nat → Bool)
    (time : ComputableInPolyTime solve encCNF encBool)
    (correct : ∀ f,recognizable f = true → (solve f = true ↔ f.Satisfiable)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨solve ∘ encode,time.comp encode_poly,fun f =>
    ((correct (encode f) (encode_recognized f)).trans (encode_exact f)).symm⟩

theorem paired_verdicts :
    attempt (rawBank (cascade true).2) = some true ∧ attempt (rawBank (cascade false).2) = some false := by
  rw [attempt_bank_exact,attempt_bank_exact]
  exact cascade_verdicts

def addTautology (f : CNF Nat) : CNF Nat := f ++ [[(0,true),(0,false)]]

theorem addTautology_sat (f : CNF Nat) : (addTautology f).Satisfiable ↔ f.Satisfiable := by
  apply exists_congr
  intro a
  simp [addTautology,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem malformed_same_answer (bs : Bank) : recognizable (addTautology (rawBank bs)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨other,eq⟩ := (recognizes_exact _).mp yes
  have lengths := congrArg (fun f => (OneMiddle.binaryPart f).length) eq
  have added (f : CNF Nat) : (OneMiddle.binaryPart (addTautology f)).length = (OneMiddle.binaryPart f).length+1 := by
    simp [OneMiddle.binaryPart,addTautology,List.filter_append,OneMiddle.narrow]
  simp only [added,rawBank_binary_length] at lengths
  have small : 1 < stride := by unfold stride; omega
  have residual : (stride*(edges bs).length+1) % stride = 1 := by
    rw [Nat.add_mod]
    simp only [Nat.mul_mod_right,Nat.mod_eq_of_lt small,Nat.zero_add]
  have residues : (stride*(edges other).length) % stride = (stride*(edges bs).length+1) % stride :=
    congrArg (fun n => n % stride) lengths
  exact Nat.zero_ne_one ((Nat.mul_mod_right _ _).symm.trans (residues.trans residual))

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery
