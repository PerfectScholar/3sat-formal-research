import ResidualScopedParallelProjection
import ResidualBinaryInterface
import ResidualAutarkyProfileNative

namespace CanonicalResidual.ScopedParallelProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names Region)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev R := encPair E Ns
private abbrev P := encPair C Ns

theorem prepare_sat (k : Nat) (p : Problem) : (prepare k p).Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,holds⟩ := (prepare_exact k p a).mp model
    exact ⟨w,holds⟩
  · rintro ⟨w,model⟩
    exact ⟨w,(prepare_exact k p w).mpr ⟨w,fun _ _ => rfl,model⟩⟩

def run (k : Nat) (p : Problem) : Option Bool :=
  let projected := prepare k p
  if BinaryInterface.widthCheck projected then some (TwoSAT.solve projected) else none

theorem run_exact {k : Nat} {p : Problem} {b : Bool} (reply : run k p = some b) :
    b = true ↔ p.1.Satisfiable := by
  cases hit : BinaryInterface.widthCheck (prepare k p) with
  | false => simp [run,hit] at reply
  | true =>
    have eq : TwoSAT.solve (prepare k p) = b := by simpa [run,hit] using reply
    rw [← eq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact (and_iff_right ((BinaryInterface.widthCheck_iff _).mp hit)).trans (prepare_sat k p)

theorem run_of_covered {k : Nat} {p : Problem} (covers : Covered k p) :
    run k p = some (TwoSAT.solve (prepare k p)) := by
  simp [run,(BinaryInterface.widthCheck_iff _).mpr (width_of_covered covers)]

theorem finishes_iff_covered (k : Nat) (p : Problem) :
    (run k p).isSome = true ↔ Covered k p := by
  rw [covered_iff_width,← BinaryInterface.widthCheck_iff]
  cases wide : BinaryInterface.widthCheck (prepare k p) <;> simp [run,wide]

theorem discover_length (k : Nat) (p : Problem) : (discover k p).length ≤ p.1.numVars ^ 3 :=
  (List.dedup_sublist _).length_le.trans
    ((List.length_filter_le ..).trans_eq (TwoTerminal.candidates_length k p.1))

theorem output_length (k : Nat) (p : Problem) :
    (prepare k p).length ≤ p.1.length + 4 * p.1.numVars ^ 3 := by
  have bound := ParallelProjection.project_length k (compile k p)
  have outside : (TwoTerminal.outsideRows p.1 (ParallelProjection.interiors (discover k p))).length ≤
      p.1.length := List.length_filter_le ..
  exact bound.trans (Nat.add_le_add outside (Nat.mul_le_mul_left 4 (discover_length k p)))

private theorem inScope_poly :
    ComputableInPolyTime (fun p : Names × Region => inScope p.1 p.2) (encPair Ns R) encBool := by
  let Q := encPair Ns R
  let scope := fst Ns R
  let shape := snd Ns R
  have off := allWithInput (test := fun (p : Names × Region) v => !(p.1.contains v)) shape.snd'
    (bool_not.comp (contains (fst Q N).fst' (snd Q N)))
  exact bool_and' (bool_and' (contains scope shape.fst'.fst') (contains scope shape.fst'.snd')) off

theorem discover_poly (k : Nat) : ComputableInPolyTime (discover k) P (encList R) := by
  let source := fst C Ns
  let Q := encPair P R
  let p := fst P R
  let q := snd P R
  have scope := inScope_poly.comp (p.snd'.prod q)
  have allowed := (TwoTerminal.valid_poly k).comp (p.fst'.prod q)
  have listed := filterWithInput (test := accepts k) ((TwoTerminal.candidates_poly k).comp source)
    (bool_and' scope allowed)
  exact (AutarkyProfile.dedup_poly R).comp listed

theorem compile_poly (k : Nat) : ComputableInPolyTime (compile k) P ParallelProjection.encPresentation :=
  (fst C Ns).prod (discover_poly k)

theorem prepare_poly (k : Nat) : ComputableInPolyTime (prepare k) P C :=
  (ParallelProjection.project_poly k).comp (compile_poly k)

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) P (encOption encBool) := by
  have bw : ComputableInPolyTime BinaryInterface.widthCheck C encBool := computableInPolyTime_all_length_le 2
  have finish := bw.ite ((optionSome encBool).comp TwoSAT.computableInPolyTime_solve) (const none)
  exact finish.comp (prepare_poly k)

def binaryScope (f : CNF Nat) : Names :=
  CNF.distinctVars (f.filter (fun r => decide (r.length = 2)))

def runAutomatic (k : Nat) (f : CNF Nat) : Option Bool := run k (f,binaryScope f)

theorem automatic_exact {k : Nat} {f : CNF Nat} {b : Bool} (reply : runAutomatic k f = some b) :
    b = true ↔ f.Satisfiable := run_exact reply

theorem automatic_of_covered {k : Nat} {f : CNF Nat} (covers : Covered k (f,binaryScope f)) :
    runAutomatic k f = some (TwoSAT.solve (prepare k (f,binaryScope f))) := run_of_covered covers

theorem binaryScope_poly : ComputableInPolyTime binaryScope C Ns := by
  have small : ComputableInPolyTime (fun r : Clause Nat => decide (r.length = 2)) BatchBinary.encRow encBool := by
    fun_prop
  exact (CNF.computableInPolyTime_distinctVars N).comp (ComputableInPolyTime.filter small)

theorem automatic_poly (k : Nat) : ComputableInPolyTime (runAutomatic k) C (encOption encBool) :=
  (run_poly k).comp (id'.prod binaryScope_poly)

end CanonicalResidual.ScopedParallelProjection
