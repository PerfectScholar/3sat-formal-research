import ResidualSemanticSupportTwoPortNeutral
import ResidualUniformAutarkyRecoveryNative

namespace CanonicalResidual.SemanticSupport.TwoPortNeutral

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names Ends Region outsideRows)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev R := encPair E Ns
private abbrev Q := encPair C R

theorem accepts_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Region => accepts k p.1 p.2) Q encBool :=
  bool_and' (TwoTerminal.valid_poly k)
    ((listIsEmpty' BatchBinary.encRow).comp (TwoTerminal.summary_poly k))

theorem removed_poly (k : Nat) : ComputableInPolyTime (removed k) C Ns := by
  have choose := filterWithInput (test := accepts k) (TwoTerminal.candidates_poly k) (accepts_poly k)
  exact ((flatten N).comp (map (snd E Ns))).comp choose

set_option maxHeartbeats 1000000 in
theorem prepare_poly (k : Nat) : ComputableInPolyTime (prepare k) C C :=
  TwoTerminal.outsideRows_poly.comp (id'.prod (removed_poly k))

theorem removed_length (k : Nat) (f : CNF Nat) :
    (removed k f).length ≤ k * f.numVars ^ 3 := by
  have bound : ∀ inside ∈ regions k f, inside.length ≤ k := by
    intro inside used
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
    exact (accepts_iff.mp (List.mem_filter.mp hq).2).1.2.2.2.2.2.1
  have total (ls : List Names) (h : ∀ ns ∈ ls, ns.length ≤ k) : ls.flatten.length ≤ k * ls.length := by
    induction ls with
    | nil => simp
    | cons head tail ih =>
      simpa only [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm] using
        Nat.add_le_add (h head List.mem_cons_self) (ih (fun ns hs => h ns (List.mem_cons_of_mem _ hs)))
  have count : (regions k f).length ≤ f.numVars ^ 3 := by
    rw [← TwoTerminal.candidates_length k f]
    simpa only [regions,List.length_map] using List.length_filter_le (p := accepts k f)
      (l := TwoTerminal.candidates k f)
  exact (total (regions k f) bound).trans (Nat.mul_le_mul_left k count)

def run (k : Nat) (f : CNF Nat) : Option Bool :=
  (UniformAutarky.runPositive (prepare k f)).orElse (fun _ => UniformAutarky.runPositive f)

theorem run_exact {k : Nat} {f : CNF Nat} {b : Bool} (reply : run k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases hit : UniformAutarky.runPositive (prepare k f) with
  | none => exact UniformAutarky.runPositive_exact (by simpa [run,hit] using reply)
  | some answer =>
    have actual : UniformAutarky.runPositive (prepare k f) = some b := by simpa [run,hit] using reply
    exact (UniformAutarky.runPositive_exact actual).trans (prepare_sat k f)

theorem run_preserves {k : Nat} {f : CNF Nat} {b : Bool} (old : UniformAutarky.runPositive f = some b) :
    run k f = some b := by
  cases hit : UniformAutarky.runPositive (prepare k f) with
  | none => simp [run,hit,old]
  | some v =>
    have tested : v = true ↔ f.Satisfiable := (UniformAutarky.runPositive_exact hit).trans (prepare_sat k f)
    have same : v = b := Bool.eq_iff_iff.mpr (tested.trans (UniformAutarky.runPositive_exact old).symm)
    simp [run,hit,same]

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) C (encOption encBool) := by
  have prior := UniformAutarky.runPositive_poly
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (prior.comp (prepare_poly k)) prior ((optionSome encBool).comp (snd C encBool))
  exact machine.of_enc_eq (fun f => by cases hit : UniformAutarky.runPositive (prepare k f) <;> simp [run,hit])

end CanonicalResidual.SemanticSupport.TwoPortNeutral
