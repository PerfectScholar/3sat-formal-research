import ResidualProbeSharedSeedPairDoubleCover
import ResidualProbeSharedSeedPairMatchingCoverNative

/-! Compute the double-cover reduction and iterate it with the existing exact rules. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Function
open Pivot (Exact drop)
open Leaves.Closure (Packet)
open Leaves.Closure.Joint

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev P := encPair Es U
private abbrev O := encOption P
private abbrev D := encPair Es Ns

set_option maxHeartbeats 1600000

theorem left_poly : ComputableInPolyTime leftCopy N N :=
  (binary_add' (id' (encIn := N)) id').of_enc_eq
    (fun v => congrArg N (by unfold leftCopy; omega))

theorem right_poly : ComputableInPolyTime rightCopy N N :=
  binary_add' left_poly (const 1)

theorem lifted_poly : ComputableInPolyTime lifted Es Es := by
  let a := (snd Es E).fst'
  let b := (snd Es E).snd'
  let forward := (left_poly.comp a).prod (right_poly.comp b)
  let reverse := (left_poly.comp b).prod (right_poly.comp a)
  have block : ComputableInPolyTime (fun p : Edges × (Nat × Nat) =>
      [(leftCopy p.2.1,rightCopy p.2.2),(leftCopy p.2.2,rightCopy p.2.1)]) (encPair Es E) Es :=
    cons' forward (cons' reverse (const (encOut := Es) []))
  exact flatMapWithInput (f := fun (_ : Edges) e =>
    [(leftCopy e.1,rightCopy e.2),(leftCopy e.2,rightCopy e.1)])
    (id' (encIn := Es)) block

theorem pins_poly : ComputableInPolyTime (fun p : Edges × List Nat => pins p.1 p.2) D Ns := by
  let cover := (fst D N).snd'
  let v := snd D N
  let hit := bool_and' (contains cover (left_poly.comp v)) (contains cover (right_poly.comp v))
  exact filterWithInput (test := fun (p : Edges × List Nat) v =>
    p.2.contains (leftCopy v) && p.2.contains (rightCopy v))
    (vertices_poly.comp (fst Es Ns)) hit

theorem extra_poly : ComputableInPolyTime extra Es O := by
  let selected := pins_poly.comp (id'.prod (MatchingCover.recover_poly.comp lifted_poly))
  let ready := (listIsEmpty' N).comp (snd Es Ns)
  let packet := Components.drop_poly.prod ((length_list N).comp (snd Es Ns))
  exact (ready.ite (const none) ((optionSome P).comp packet)).comp (id'.prod selected)

def simplify (es : Edges) : Option Packet :=
  (Neighborhood.Crown.simplify es).orElse (fun _ => extra es)

theorem simplify_valid : Neighborhood.ValidRule simplify := by
  intro es q answer
  cases old : Neighborhood.Crown.simplify es with
  | none => exact extra_rule (by simpa [simplify,old] using answer)
  | some known => exact Neighborhood.Crown.simplify_valid (by simpa [simplify,old] using answer)

theorem simplify_poly : ComputableInPolyTime simplify Es O := by
  have run := optionElimWithInput (body := fun (_ : Edges) q => some q) Neighborhood.Crown.simplify_poly
    extra_poly ((optionSome P).comp (snd Es P))
  exact run.of_enc_eq (fun es => by cases h : Neighborhood.Crown.simplify es <;> simp [simplify,h])

def close (es : Edges) : Packet := Neighborhood.run simplify es

theorem close_exact {es : Edges} {n : Nat} (best : Exact (close es).1 n) : Exact es ((close es).2+n) :=
  Neighborhood.run_exact simplify_valid best

theorem close_poly : ComputableInPolyTime close Es P := Neighborhood.run_poly simplify_poly simplify_valid

theorem close_bound {es : Edges} {n : Nat} (best : Exact (close es).1 n) :
    (vertices (close es).1).length ≤ 2*n := by
  let rest := (close es).1
  let selected := pins rest (MatchingCover.recover (lifted rest))
  have stop := Neighborhood.run_stops simplify_valid es
  change (Neighborhood.Crown.simplify rest).orElse (fun _ => extra rest) = none at stop
  have noStep : extra rest = none := by
    cases h : Neighborhood.Crown.simplify rest <;> simp [h] at stop
    exact stop
  have empty : selected = [] := by
    change (if selected.isEmpty then none else some (drop rest selected,selected.length)) = none at noStep
    cases h : selected <;> simp [h] at noStep ⊢
  have unchanged : drop rest selected = rest := by simp [empty,drop]
  have size := residual_bound (recovered_optimal rest) (unchanged.symm ▸ best : Exact (drop rest selected) n)
  change (vertices (drop rest selected)).length ≤ 2*n at size
  rw [unchanged] at size
  exact size

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover
