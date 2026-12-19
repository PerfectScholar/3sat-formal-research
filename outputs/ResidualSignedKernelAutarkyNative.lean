import ResidualSignedKernelAutarky
import ResidualProjectedAffineDeficiencyNative
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination

namespace CanonicalResidual.SignedKernelAutarky

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open CNFPinHall.AffineHallCore.Deficiency (run_exact run_poly)

set_option maxHeartbeats 5000000

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev E := encRat
private abbrev W := encList E
private abbrev Ws := encList W
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair C Ns
private abbrev Ix := encPair N U
private abbrev Ixs := encList Ix
private abbrev O := encOption B

theorem columns_poly : ComputableInPolyTime columns P Ns := by
  have all := (CNF.computableInPolyTime_distinctVars N).comp (fst C Ns)
  let free := bool_not.comp (contains (fst P N).snd' (snd P N))
  exact filterWithInput (test := fun (p : Problem) v => !p.2.contains v) all free

private def count (p : Clause Nat × Nat) (bit : Bool) : Nat := (p.1.filter fun l => l == (p.2,bit)).length

private theorem entry_counts (r : Clause Nat) (v : Nat) : entry r v = (count (r,v) true : ℚ) - (count (r,v) false : ℚ) := by
  induction r with
  | nil => simp [entry,count]
  | cons l r ih =>
    rcases l with ⟨w,b⟩
    have cons_eq : entry ((w,b) :: r) v = coefficient (w,b) v + entry r v := rfl
    rw [cons_eq,ih]
    by_cases eq : w = v
    · subst w
      cases b <;> simp [count,coefficient,signed,Nat.cast_add] <;> ring
    · cases b <;> simp [count,coefficient,eq]

private theorem count_poly (bit : Bool) : ComputableInPolyTime (fun p : Clause Nat × Nat => (count p bit : ℚ))
    (encPair R N) E := by
  let p := fst (encPair R N) L
  let l := snd (encPair R N) L
  have hits := filterWithInput (test := fun (p : Clause Nat × Nat) l => l == (p.2,bit))
    (fst R N) (beq l (p.snd'.prod (const bit)))
  exact rat_natCast.comp (unary_to_binary.comp ((length_list L).comp hits))

theorem entry_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => entry p.1 p.2) (encPair R N) E :=
  (rat_sub' (count_poly true) (count_poly false)).of_enc_eq (fun p => congrArg E (entry_counts p.1 p.2))

theorem table_poly : ComputableInPolyTime table P RatTable.enc := by
  let H := encPair C Ns
  let z := fst H R
  have row := mapWithInput (f := fun (p : (CNF Nat × List Nat) × Clause Nat) v => entry p.2 v) z.snd'
    (entry_poly.comp ((fst (encPair H R) N).snd'.prod (snd (encPair H R) N)))
  have rows := mapWithInput (f := fun (p : CNF Nat × List Nat) r => p.2.map (entry r)) (fst C Ns) row
  let nr := (length_list R).comp (fst C Ns)
  let nc := (length_list N).comp (snd C Ns)
  exact (RatTable.enc_mk_polyTime nr nc rows).comp ((fst C Ns).prod columns_poly)

theorem basis_poly : ComputableInPolyTime basis P Ws := ratKernelBasis_computableInPolyTime.comp table_poly

theorem marked_poly : ComputableInPolyTime marked P Ns := by
  let H := encPair Ixs Ws
  let I := encPair H Ix
  let ctx := fst I W
  let word := snd I W
  let index := ctx.snd'.snd'
  let weight := listGetDWithInput word index (0 : ℚ)
  have nonzero : ComputableInPolyTime (fun p : ((List (Nat × Nat) × List (List ℚ)) × (Nat × Nat)) × List ℚ =>
      p.2.getD p.1.2.2 0 != 0) (encPair I W) B := bool_not.comp (beq weight (const 0))
  have live := anyWithInput (test := fun (p : (List (Nat × Nat) × List (List ℚ)) × (Nat × Nat)) (w : List ℚ) =>
    w.getD p.2.2 0 != 0) (fst H Ix).snd' nonzero
  have chosen := filterWithInput (test := fun (p : List (Nat × Nat) × List (List ℚ)) e =>
    p.2.any (fun w => w.getD e.2 0 != 0)) (fst Ixs Ws) live
  let gather := ((zipIdx N).comp columns_poly).prod basis_poly
  exact ((map (fst N U)).comp chosen).comp gather

theorem erase_poly : ComputableInPolyTime erase P C := by
  let H := encPair C Ns
  let I := encPair H R
  let c := snd H R
  let state := fst I L
  let v := (snd I L).fst'
  have touches : ComputableInPolyTime (fun p : (CNF Nat × List Nat) × Clause Nat =>
      p.2.any (fun l => p.1.2.contains l.1)) I B :=
    anyWithInput (test := fun (p : (CNF Nat × List Nat) × Clause Nat) (l : Literal Nat) => p.1.2.contains l.1)
    c (contains state.fst'.snd' v)
  have keeps := filterWithInput (test := fun (p : CNF Nat × List Nat) (c : Clause Nat) => !(c.any (fun l => p.2.contains l.1)))
    (fst C Ns) (bool_not.comp touches)
  exact keeps.comp ((fst C Ns).prod marked_poly)

def simplify (f : CNF Nat) : CNF Nat := erase (f,[])

def finish (p : CNF Nat × CNF Nat) : Option Bool :=
  (CNFPinHall.AffineHallCore.Deficiency.run p.2).orElse (fun _ =>
    if p.2 == p.1 then none else CNFPinHall.AffineHallCore.Deficiency.run p.1)

def run (f : CNF Nat) : Option Bool := finish (f,simplify f)

theorem run_sound {f : CNF Nat} {ans : Bool} (hit : run f = some ans) : ans = true ↔ f.Satisfiable := by
  cases trial : CNFPinHall.AffineHallCore.Deficiency.run (simplify f) with
  | some a =>
    have solved : CNFPinHall.AffineHallCore.Deficiency.run (simplify f) = some ans := by
      simpa [run,finish,trial] using hit
    exact (run_exact solved).trans (erase_sat (f,[]))
  | none =>
    by_cases same : simplify f = f
    · exact run_exact (by simpa [run,finish,same] using hit)
    · exact run_exact (by simpa [run,finish,trial,same] using hit)

theorem run_polynomial : ComputableInPolyTime run C O := by
  let I := encPair C C
  let original := fst C C
  let reduced := snd C C
  let prior := run_poly.comp original
  let trial := run_poly.comp reduced
  let retry := (beq reduced original).ite (const none) prior
  let branch := optionElimWithInput (body := fun (_ : CNF Nat × CNF Nat) b => some b)
    trial retry ((optionSome B).comp (snd I B))
  have finishCode : ComputableInPolyTime finish I O := branch.of_enc_eq
    (fun p => by cases h : CNFPinHall.AffineHallCore.Deficiency.run p.2 <;> simp [finish,h])
  let reduce := erase_poly.comp (id'.prod (const []))
  exact finishCode.comp (id'.prod reduce)

#print axioms basis_poly
#print axioms erase_poly
#print axioms run_sound
#print axioms run_polynomial

end CanonicalResidual.SignedKernelAutarky
