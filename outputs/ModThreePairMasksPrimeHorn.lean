import ModThreePairMasksPrime
import ResidualColourPaletteBoundaryGateHorn

namespace CanonicalResidual.ModThreeDense.PairMasks.Prime

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Horn
  (signedMeet pair_members eval_signedMeet)

set_option maxHeartbeats 2200000
set_option maxRecDepth 17500

def MeetClosed (n : Nat) (r : Row) (mask : Nat → Bool) : Prop :=
  ∀ a b,value r (seed n a) ≠ 2 → value r (seed n b) ≠ 2 →
    value r (seed n (signedMeet mask a b)) ≠ 2

theorem horn_iff_of_erasures (f : CNF Nat) (mask : Nat → Bool)
    (witnesses : ∀ c ∈ f,c.Nodup ∧ ∀ l ∈ c,∃ a,f.eval a = true ∧ Clause.eval a (c.erase l) = false) :
    (PolarityChange.formula mask f).IsHorn ↔
      ∀ a b,f.eval a = true → f.eval b = true → f.eval (signedMeet mask a b) = true := by
  constructor
  · intro horn a b ma mb
    have turned (w : Nat → Bool) (m : f.eval w = true) :
        (PolarityChange.formula mask f).eval (PolarityChange.assignment mask w) = true := by
      rw [PolarityChange.formula_eval,PolarityChange.assignment_inverse]
      exact m
    have closed := (isPolymorphism_and_iff _).mp (CNF.isPolymorphism_and horn) _ (turned a ma) _ (turned b mb)
    change (PolarityChange.formula mask f).eval
      (fun x => PolarityChange.assignment mask a x && PolarityChange.assignment mask b x) = true at closed
    rw [PolarityChange.formula_eval] at closed
    exact closed
  · intro closed
    apply (Orientation.checks_exact mask f).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro p hp
    obtain ⟨c,inside,pair⟩ := List.mem_flatMap.mp hp
    obtain ⟨nodup,prime⟩ := witnesses c inside
    obtain ⟨l,hl,t,ht,apart,rfl⟩ := pair_members nodup pair
    by_contra failed
    have both : (l.eval mask || t.eval mask) = false := by
      simpa [Clause.eval_cons] using Bool.eq_false_iff.mpr failed
    have masks := Bool.or_eq_false_iff.mp both
    obtain ⟨a,ma,amiss⟩ := prime l hl
    obtain ⟨b,mb,bmiss⟩ := prime t ht
    have off {k h : Literal Nat} {v : Nat → Bool} (inside : k ∈ c) (apart : k ≠ h)
        (miss : Clause.eval v (c.erase h) = false) : k.eval v = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have old : Clause.eval v (c.erase h) = true := (Clause.eval_eq_true_iff ..).mpr
        ⟨k,(List.mem_erase_of_ne apart).mpr inside,(Literal.eval_eq_true_iff ..).mp yes⟩
      rw [miss] at old
      cases old
    have good := (CNF.eval_eq_true_iff ..).mp (closed a b ma mb) c inside
    obtain ⟨x,hx,xYes⟩ := (Clause.eval_eq_true_iff ..).mp good
    have xFalse : x.eval (signedMeet mask a b) = false := by
      rw [eval_signedMeet]
      by_cases xl : x = l
      · subst x
        simp [masks.1,off hl apart bmiss]
      by_cases xt : x = t
      · subst x
        simp [masks.2,off ht apart.symm amiss]
      simp [off hx xl amiss,off hx xt bmiss]
    have trueLit := (Literal.eval_eq_true_iff ..).mpr xYes
    rw [xFalse] at trueLit
    cases trueLit

theorem local_horn_iff {n : Nat} {r : Row} (size : r.coeffs.length = n)
    (cap : (support r).length ≤ 4) (mask : Nat → Bool) :
    (PolarityChange.formula mask (localCNF r)).IsHorn ↔ MeetClosed n r mask := by
  rw [horn_iff_of_erasures _ _ (fun c hc => local_erasure size cap hc)]
  simp only [local_exact size cap,MeetClosed]

theorem compile_common_iff {n : Nat} {rows : System} (size : Width n rows) {f : CNF Nat}
    (hit : compile rows = some f) (mask : Nat → Bool) :
    (PolarityChange.formula mask f).IsHorn ↔ ∀ r ∈ rows,MeetClosed n r mask := by
  unfold compile at hit
  split at hit
  · rename_i cap
    obtain rfl := (Option.some.inj hit).symm
    have blocks :
        (PolarityChange.formula mask (rows.flatMap localCNF)).IsHorn ↔
        ∀ r ∈ rows,(PolarityChange.formula mask (localCNF r)).IsHorn := by
      simp only [CNF.IsHorn,PolarityChange.formula,List.forall_mem_map,List.forall_mem_flatMap]
    rw [blocks]
    exact forall₂_congr fun r hr => local_horn_iff (size r hr)
      (of_decide_eq_true (List.all_eq_true.mp cap r hr)) mask
  · simp at hit

def solveRows (rows : System) : Option Bool := (compile rows).bind Orientation.decideHorn

theorem solveRows_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : solveRows rows = some b) : b = true ↔ Peel.Accepts n rows := by
  obtain ⟨f,found,answer⟩ := Option.bind_eq_some_iff.mp hit
  rw [((Orientation.decideHorn_spec f b).mp answer).2]
  exact exists_congr (compile_exact size found)

theorem solveRows_available {n : Nat} {rows : System} (size : Width n rows) {f : CNF Nat}
    (compiled : compile rows = some f) :
    (solveRows rows).isSome = true ↔ ∃ m,∀ r ∈ rows,MeetClosed n r m := by
  rw [solveRows,compiled,Option.bind_some,Option.isSome_iff_exists]
  constructor
  · rintro ⟨b,hit⟩
    obtain ⟨m,h⟩ := ((Orientation.decideHorn_spec f b).mp hit).1
    exact ⟨m,(compile_common_iff size compiled m).mp h⟩
  · rintro ⟨m,h⟩
    have renamed : Orientation.Renamable f := ⟨m,(compile_common_iff size compiled m).mpr h⟩
    have ready := (Orientation.solve_checks f).mpr renamed
    exact ⟨HornSAT.solve (Orientation.oriented f),by simp [Orientation.decideHorn,ready]⟩

end CanonicalResidual.ModThreeDense.PairMasks.Prime
