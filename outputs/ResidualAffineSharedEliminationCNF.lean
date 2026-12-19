import ResidualAffineSharedEliminationSparse
import ResidualAffineCertificateNative
import ResidualSemanticSupportBinaryQuotient

/-! The same elimination answers several parity queries about the extracted CNF core. -/
namespace CanonicalResidual.AffineSharedElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def request (p : CNF Nat × XORSAT.System) : Bool × List Bool :=
  run (AffineCertificate.extract p.1,p.2)

theorem request_entails {f : CNF Nat} {qs : XORSAT.System} {i : Nat}
    (got : (request (f,qs)).2[i]? = some true) :
    ∃ e, qs[i]? = some e ∧ ∀ a, f.eval a = true → e.Holds a := by
  obtain ⟨e,found,known⟩ := (run_replies (AffineCertificate.extract f,qs) i).mp got
  exact ⟨e,found,fun a model => known a (AffineCertificate.extract_holds model)⟩

theorem request_refutes {f : CNF Nat} {qs : XORSAT.System} (lost : (request (f,qs)).1 = false) :
    ¬ f.Satisfiable := by
  rintro ⟨a,yes⟩
  have live := (run_live (AffineCertificate.extract f,qs)).mpr ⟨a,AffineCertificate.extract_holds yes⟩
  exact Bool.false_ne_true (lost.symm.trans live)

theorem request_poly : ComputableInPolyTime request (encPair encCNF XORSAT.encoding)
    (encPair encBool (encList encBool)) :=
  run_poly.comp ((AffineCertificate.extract_poly.comp (fst encCNF XORSAT.encoding)).prod
    (snd encCNF XORSAT.encoding))

theorem extract_gate_union (gs : List AffineCertificate.Gate) (a : Nat → Bool) :
    (AffineCertificate.extract (gs.flatMap AffineCertificate.rows)).Holds a ↔
      CNF.eval a (gs.flatMap AffineCertificate.rows) = true := by
  refine ⟨fun facts => (CNF.eval_eq_true_iff ..).mpr ?_,AffineCertificate.extract_holds⟩
  intro r hr
  obtain ⟨g,hg,clause⟩ := List.mem_flatMap.mp hr
  have parent : AffineCertificate.rows g ⊆ gs.flatMap AffineCertificate.rows :=
    fun _ used => List.mem_flatMap.mpr ⟨g,hg,used⟩
  have gate := (AffineCertificate.rows_equation a g).mpr
    (facts _ (AffineCertificate.offered_of_rows parent))
  exact (CNF.eval_eq_true_iff ..).mp gate r clause

theorem request_gate_union_exact (gs : List AffineCertificate.Gate) (qs : XORSAT.System) (i : Nat) :
    (request (gs.flatMap AffineCertificate.rows,qs)).2[i]? = some true ↔
      ∃ e, qs[i]? = some e ∧ ∀ a, CNF.eval a (gs.flatMap AffineCertificate.rows) = true → e.Holds a := by
  unfold request
  rw [run_replies]
  simp only [extract_gate_union]

namespace Examples

private def gates (b : Bool) : List AffineCertificate.Gate :=
  [(0,2,3,b),(1,4,5,false),(2,4,6,false),(3,5,6,false)]

def source (b : Bool) : CNF Nat := (gates b).flatMap AffineCertificate.rows

private def queries : XORSAT.System := [⟨[0,1],false⟩,⟨[0,1],true⟩,⟨[0,7],false⟩]

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem hidden_pair_both_signs :
    request (source false,queries) = (true,[true,false,false]) ∧
    request (source true,queries) = (true,[false,true,false]) := by decide +kernel

theorem binary_background_sees_no_alias (b : Bool) :
    SemanticSupport.BinaryQuotient.edges (source b) = [] := by
  cases b <;> decide +kernel

theorem every_source_equation_needed (b : Bool) :
    (List.range 4).all (fun i =>
      request (((gates b).eraseIdx i).flatMap AffineCertificate.rows,queries)
        == (true,[false,false,false])) = true := by
  cases b <;> decide +kernel

theorem inconsistent_core (qs : XORSAT.System) :
    (run ([⟨[],true⟩],qs)).1 = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,model⟩ := (run_live ([⟨[],true⟩],qs)).mp yes
  have wrong := model ⟨[],true⟩ (by simp)
  simp [AffineEquation.Holds] at wrong

end Examples
end CanonicalResidual.AffineSharedElimination
