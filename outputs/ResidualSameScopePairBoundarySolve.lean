import ResidualSameScopePairBoundary

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000

def solvePrepared (ts : Tables) : Option Bool :=
  (Boundary.solvePrepared (reduce ts)).orElse (fun _ => Boundary.solvePrepared ts)

theorem solvePrepared_exact {ts : Tables} {out : Bool} (small : Small ts)
    (hit : solvePrepared ts = some out) :
    out = true ↔ ∃ a : Nat → Bool,Holds ts a := by
  unfold solvePrepared at hit
  cases projected : Boundary.solvePrepared (reduce ts) with
  | none => exact Boundary.solvePrepared_exact small (by simpa [projected] using hit)
  | some b =>
    have same : some b = some out := by simpa [projected] using hit
    rw [← Option.some.inj same]
    exact (Boundary.solvePrepared_exact (reduce_small small) projected).trans (reduce_sat ts)

theorem solvePrepared_total_of_binary_core {ts : Tables}
    (small : ∀ t ∈ Boundary.reduce (reduce ts),t.1.length ≤ 2) : (solvePrepared ts).isSome = true := by
  have hit := Boundary.solvePrepared_total_of_binary_core small
  cases h : Boundary.solvePrepared (reduce ts) <;> simp [h,solvePrepared] at hit ⊢

def run (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then solvePrepared (tables f) else none

theorem run_exact {f : CNF Nat} {out : Bool} (hit : run f = some out) :
    out = true ↔ f.Satisfiable := by
  unfold run at hit
  split at hit
  · rename_i valid
    have width : ∀ r ∈ f,r.length ≤ 3 := by simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using valid
    exact (solvePrepared_exact (tables_small width) hit).trans (exists_congr fun a => tables_exact width a)
  · contradiction

def runRecovered (g : CNF Nat) : Option Bool := (SinglePivotSemantic.recover g).bind run

theorem runRecovered_exact {g : CNF Nat} {out : Bool} (hit : runRecovered g = some out) :
    out = true ↔ ∃ a : Nat → Bool,a 2 = false ∧ g.eval a = true := by
  cases found : SinglePivotSemantic.recover g with
  | none => simp [runRecovered,found] at hit
  | some f =>
    have answer : run f = some out := by simpa [runRecovered,found] using hit
    rw [run_exact answer]
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨b,off,_,pred⟩ := (SinglePivotSemantic.recover_model_exact found a).mp model
      exact ⟨b,off,pred⟩
    · rintro ⟨a,off,model⟩
      exact ⟨_,(SinglePivotSemantic.recover_model_exact found _).mpr ⟨a,off,rfl,model⟩⟩

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary

