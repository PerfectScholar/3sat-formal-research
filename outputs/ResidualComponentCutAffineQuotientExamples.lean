import ResidualComponentCutAffineQuotientNative
import ResidualComponentCutSignedQuotientExamples

/-! Compare the two charges from #484 without evaluating the whole batch in the kernel. -/
namespace CanonicalResidual.ComponentCutAffineQuotient.Examples

open Cslib.Logic.PL Cslib.Complexity
open SemanticSupport
open AffineSharedElimination.Examples (source)

private def model (b p q r : Bool) : Nat → Bool
  | 0 => (p ^^ q) ^^ b
  | 1 => p ^^ q
  | 2 => p
  | 3 => q
  | 4 => r
  | 5 => (p ^^ q) ^^ r
  | 6 => p ^^ r
  | _ => false

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private theorem model_valid (b p q r : Bool) : (source b).eval (model b p q r) = true := by
  cases b <;> cases p <;> cases q <;> cases r <;> decide +kernel

private theorem models_vary (b : Bool) (v : Nat) (live : v ∈ (source b).vars) (phase : Bool) :
    ∃ a : Nat → Bool, (source b).eval a = true ∧ a v = phase := by
  let ns : List Nat := [0,1,2,3,4,5,6]
  have covers : ((source b).vars).all ns.contains = true := by cases b <;> decide +kernel
  have seen : v ∈ ns := List.contains_iff_mem.mp (List.all_eq_true.mp covers v live)
  have free : ∀ x ∈ ns, ∀ bit : Bool, ∃ p q r : Bool, model b p q r x = bit := by
    cases b <;> decide +kernel
  obtain ⟨p,q,r,hit⟩ := free v seen phase
  exact ⟨model b p q r,model_valid b p q r,hit⟩

theorem four_gate_no_pin (b : Bool) : pins (report (source b)).2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l used
  obtain ⟨a,yes,opposite⟩ := models_vary b l.1 (pin_live used) (!l.2)
  have equal := pins_sound used yes
  rw [opposite] at equal
  have different : (!l.2) ≠ l.2 := by cases l.2 <;> decide
  exact different equal

theorem four_gate_alias (b : Bool) : (0,1,b) ∈ links (report (source b)).2 := by
  let f := source b
  let qs : XORSAT.System := [⟨[0,1],false⟩,⟨[0,1],true⟩,⟨[0,7],false⟩]
  let i := if b then 1 else 0
  have first : (0 : Nat) ∈ f.vars := by cases b <;> decide +kernel
  have second : (1 : Nat) ∈ f.vars := by cases b <;> decide +kernel
  have answers : AffineSharedElimination.run (AffineCertificate.extract f,qs) =
      (true,(if b then [false,true,false] else [true,false,false])) := by
    cases b
    · exact AffineSharedElimination.Examples.hidden_pair_both_signs.1
    · exact AffineSharedElimination.Examples.hidden_pair_both_signs.2
  have yes : (AffineSharedElimination.run (AffineCertificate.extract f,qs)).2[i]? = some true := by
    rw [answers]
    cases b <;> rfl
  have slot : qs[i]? = some (equation (0,1,b)) := by cases b <;> rfl
  obtain ⟨e,he,law⟩ := (AffineSharedElimination.run_replies (AffineCertificate.extract f,qs) i).mp yes
  rw [slot] at he
  have known : ∀ a, (AffineCertificate.extract f).Holds a → (equation (0,1,b)).Holds a :=
    (Option.some.inj he).symm ▸ law
  exact List.mem_filter.mpr ⟨(report_iff f _).mpr
    ⟨candidate_mem.mpr ⟨first,second,by decide⟩,known⟩,rfl⟩

theorem four_gate_shared_representative (b : Bool) :
    let f := source b
    let es := links (report f).2
    HornPair.representative f es 0 = HornPair.representative f es 1 :=
  HornPair.same_representative (four_gate_alias b) (link_live (four_gate_alias b)).1

theorem four_gate_merge (b : Bool) :
    affineStep (source b) =
      (false,BinaryQuotient.contract (source b) (links (report (source b)).2)) ∧
      (affineStep (source b)).2.numVars < (source b).numVars := by
  let f := source b
  have live : (report f).1 = true := (report_live f).mpr
    ⟨_,AffineCertificate.extract_holds (model_valid b false false false)⟩
  have hits : (report f).2.isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro empty
    have edge : (0,1,b) ∈ links (report f).2 := four_gate_alias b
    rw [List.isEmpty_iff.mp empty] at edge
    exact List.not_mem_nil edge
  have exact' : affineStep f = (false,BinaryQuotient.contract f (links (report f).2)) := by
    have noPins : pins (report f).2 = [] := four_gate_no_pin b
    simp [affineStep,afterReport,live,hits,noPins]
  exact ⟨exact',wave_shrinks (affine_cases f) (congrArg Prod.fst exact')⟩

private def unitSource (b : Bool) : CNF Nat :=
  [(0,1,2,false),(1,3,4,false),(2,3,4,b)].flatMap AffineCertificate.rows

theorem affine_pin_is_applied (b : Bool) :
    (0,b) ∈ pins (report (unitSource b)).2 ∧
      (affineStep (unitSource b)).1 = false ∧ 0 ∉ (affineStep (unitSource b)).2.vars := by
  cases b <;> decide +kernel

private def impossible : CNF Nat :=
  AffineCertificate.rows (0,1,2,false) ++ AffineCertificate.rows (0,1,2,true)

theorem inconsistent_wave_marks_empty_row : affineStep impossible = (true,[[]]) := by
  decide +kernel

theorem fano_still_undecided : run 1 NAE.fano = none := by
  have legacy := ComponentCutSignedQuotient.Examples.fano_unchanged_and_undecided
  have init : ComponentCutLocalClosure.start NAE.fano = (false,NAE.fano) := by decide +kernel
  have nothing : report NAE.fano = (true,[]) := by decide +kernel
  have first : step (ComponentCutLocalClosure.start NAE.fano) = (true,NAE.fano) := by
    simp [step,init,legacy.1,affineStep,afterReport,nothing]
  have still : prepare NAE.fano = NAE.fano := by
    unfold prepare prepareState
    rw [Function.iterate_succ_apply,first,Function.iterate_fixed (step_stopped rfl)]
  simpa [run,still,ComponentCutSignedQuotient.run,legacy.1] using legacy.2

end CanonicalResidual.ComponentCutAffineQuotient.Examples
