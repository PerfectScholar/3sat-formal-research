import ResidualSameScopeBinaryLeaf

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.Leaf

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8500
set_option maxHeartbeats 2250000

def dead (ts : Tables) : Bool := ts.any fun t => t.2.isEmpty

theorem dead_exact {ts : Tables} : dead ts = true ↔ ∃ t ∈ ts,t.2 = [] := by
  simp only [dead,List.any_eq_true,List.isEmpty_iff]

theorem peel_sat {ts : Tables} (fixed : step ts = ts) (live : ∀ t ∈ ts,t.2 ≠ []) :
    (∃ a : Nat → Bool,Holds (peel ts) a) ↔ ∃ a : Nat → Bool,Holds ts a := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,lifted⟩ := (peel_exact fixed live a).mp model
    exact ⟨b,lifted⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(peel_exact fixed live a).mpr ⟨a,fun _ _ _ _ => rfl,model⟩⟩

def solvePrepared (ts : Tables) : Option Bool :=
  if dead ts then some false else
    (solveClosed (peel ts)).orElse (fun _ => solveClosed ts)

theorem solvePrepared_exact {ts : Tables} {out : Bool} (fixed : step ts = ts) (small : Small ts)
    (hit : solvePrepared ts = some out) :
    out = true ↔ ∃ a : Nat → Bool,Holds ts a := by
  unfold solvePrepared at hit
  split at hit
  · rename_i empty
    obtain ⟨t,used,noWords⟩ := dead_exact.mp empty
    rw [← Option.some.inj hit]
    exact iff_of_false Bool.false_ne_true (fun ⟨a,model⟩ => by
      obtain ⟨w,hw,_⟩ := model t used
      simp [noWords] at hw)
  · rename_i noEmpty
    have live : ∀ t ∈ ts,t.2 ≠ [] := fun t used none => noEmpty (dead_exact.mpr ⟨t,used,none⟩)
    cases result : solveClosed (peel ts) with
    | none => exact solveClosed_exact small (by simpa [result] using hit)
    | some b =>
      have same : some b = some out := by simpa [result] using hit
      have narrow : Small (peel ts) := fun t used => small t ((rounds_sublist ts ts.length).subset used)
      rw [← Option.some.inj same]
      exact (solveClosed_exact narrow result).trans (peel_sat fixed live)

theorem solves_if_empty_core {ts : Tables} (empty : peel ts = []) :
    (solvePrepared ts).isSome = true := by
  have accept : solveClosed [] = some true := by decide +kernel
  cases h : dead ts <;> simp [solvePrepared,h,empty,accept]

def run (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then solvePrepared (close (tables f)) else none

theorem run_exact {f : CNF Nat} {out : Bool} (hit : run f = some out) :
    out = true ↔ f.Satisfiable := by
  unfold run at hit
  split at hit
  · rename_i valid
    have width : ∀ r ∈ f,r.length ≤ 3 := by simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using valid
    exact (solvePrepared_exact (close_fixed _) (close_small (tables_small width)) hit).trans
      (exists_congr fun a => (close_exact _ a).trans (tables_exact width a))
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

end CanonicalResidual.SameScopeTrim.BinaryClosure.Leaf

