import ResidualGuardedParityPath
import ResidualAffinePropagationBarrierNative

namespace CanonicalResidual.PhaseJoin.GuardedParityPath

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn)
open AffineDenialFusion (Query encQuery)
open AffinePropagationBarrier (row selector original admissible admissible_iff admissible_poly)

private abbrev encPositions := encPair encUnary encUnary

private theorem stage_poly :
    ComputableInPolyTime (fun i => (row i).vars) encUnary (encList encNat) := by
  have base := binary_mul' (const 4) unary_to_binary
  have var (k : Nat) : ComputableInPolyTime (fun i => selector i k) encUnary encNat :=
    binary_add' (binary_add' base (const k)) (const 1)
  exact cons' (var 0) (cons' (var 1) (cons' (var 2) (const ([] : List Nat))))

private theorem vertex_poly :
    ComputableInPolyTime (fun p : Nat × Nat => vertex p.1 p.2) encPositions encEqn := by
  let m := fst encUnary encUnary
  let i := snd encUnary encUnary
  have left := ite_decide (unary_lt' (const 0) i) (stage_poly.comp (unary_sub' i (const 1))) (const [])
  have right := ite_decide (unary_lt' i m) (stage_poly.comp i) (const [])
  have ends := bool_xor.comp ((decide_eq' i (const 0)).prod (decide_eq' i m))
  exact encAffineEquation_mk_polyTime encNat (listAppend' left right) ends

theorem encode_poly : ComputableInPolyTime encode encCNF encQuery := by
  have count := length_list BatchBinary.encRow
  have vertices := unary_range' (unary_succ.comp count)
  have rowAt := vertex_poly.comp ((count.comp (fst encCNF encUnary)).prod (snd encCNF encUnary))
  have rows := mapWithInput (f := fun (f : CNF Nat) i => vertex f.length i) vertices rowAt
  have guards := (snd AffineRows.encSystem encCNF).comp AffinePropagationBarrier.encode_poly
  exact rows.prod guards

private def contradiction : CNF Nat := [[(0,true)],[(0,false)]]

private theorem contradiction_valid : ∀ c ∈ contradiction, 0 < c.length ∧ c.length ≤ 3 := by
  intro c hc
  simp only [contradiction,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> decide

private theorem contradiction_unsat : ¬ contradiction.Satisfiable := by
  rintro ⟨a,ha⟩
  cases ha0 : a 0 <;> simp [contradiction,CNF.eval_cons,Clause.eval_cons,Literal.eval,ha0] at ha

def prepare (f : CNF Nat) : Query := if admissible f then encode f else encode contradiction

theorem prepare_poly : ComputableInPolyTime prepare encCNF encQuery :=
  admissible_poly.ite encode_poly (const (encode contradiction))

theorem prepare_exact (f : CNF Nat) : AffineClauseVolume.Satisfiable (prepare f) ↔ f ∈ ThreeSAT := by
  by_cases h : admissible f = true
  · have bounds := (admissible_iff f).mp h
    have width : ∀ c ∈ f, c.length ≤ 3 := fun c hc => (bounds c hc).2
    change AffineClauseVolume.Satisfiable (prepare f) ↔ (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
    rw [prepare,ite_eq_left h,sat_iff f bounds]
    exact (and_iff_right width).symm
  · have impossible : f ∉ ThreeSAT := by
      rintro ⟨short,⟨a,sat⟩⟩
      apply h
      exact (admissible_iff f).mpr fun c hc => ⟨by
        cases c with
        | nil => have wrong := (CNF.eval_eq_true_iff ..).mp sat [] hc; simp at wrong
        | cons => simp,short c hc⟩
    simp [prepare,h,sat_iff contradiction contradiction_valid,contradiction_unsat,impossible]

def PathShape (q : Query) : Prop :=
  ∃ m : Nat, q.1 = board m ∧
    ∀ c ∈ q.2, ∃ i < m, ∃ k ≤ 2, ∃ l : Literal Nat, c = [(selector i k,false),(original l.1,l.2)]

private theorem encode_shape (f : CNF Nat) : PathShape (encode f) :=
  ⟨f.length,rfl,fun _ hc => labelled_guard f hc⟩

abbrev PathInput := {q : Query // PathShape q}

def encPath : PathInput ↪ List Bool := (Function.Embedding.subtype _).trans encQuery

def toPath (f : CNF Nat) : PathInput := ⟨prepare f,by
  by_cases h : admissible f = true
  · simpa only [prepare,ite_eq_left h] using encode_shape f
  · simpa only [prepare,ite_eq_right h] using encode_shape contradiction⟩

theorem toPath_poly : ComputableInPolyTime toPath encCNF encPath :=
  prepare_poly.of_enc_eq (fun _ => rfl)

def PathSAT : Set PathInput := {q | AffineClauseVolume.Satisfiable q.1}

theorem path_reduction : PolyTimeReducible encCNF encPath ThreeSAT PathSAT :=
  ⟨toPath,toPath_poly,fun f => (prepare_exact f).symm⟩

theorem path_hard : NPHard encPath PathSAT := ThreeSAT_npHard.trans path_reduction

theorem P_eq_NP_of_path_solver (ask : PathInput → Bool)
    (native : ComputableInPolyTime ask encPath encBool)
    (correct : ∀ q, ask q = true ↔ AffineClauseVolume.Satisfiable q.1)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ toPath)
    (native.comp toPath_poly) (fun f => (correct _).trans (prepare_exact f)) enc

end CanonicalResidual.PhaseJoin.GuardedParityPath

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.path_hard
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.P_eq_NP_of_path_solver
