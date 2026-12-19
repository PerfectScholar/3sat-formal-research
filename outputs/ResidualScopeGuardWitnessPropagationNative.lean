import ResidualScopeGuardWitnessPropagation
import ResidualScopeGuardImplicationTableNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardImplicationTable (encRows graph_poly collect_poly path path_poly)
open Obligations (Input)
open TernaryTable (Sample assignment)

set_option maxHeartbeats 1100000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev I := encPair C Ns
private abbrev ORow := encPair R R
abbrev encBoard := encList ORow
private abbrev Y := encPair Ns R
private abbrev D := encPair encBoard Ns

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem part_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => part p.1 p.2) Y ORow := by
  let q := fst Y L
  have member := contains q.fst' (snd Y L).fst'
  have inside := filterWithInput (test := fun (p : List Nat × Clause Nat) l => p.1.contains l.1) (snd Ns R) member
  have outside := filterWithInput (test := fun (p : List Nat × Clause Nat) l => !p.1.contains l.1)
    (snd Ns R) (bool_not.comp member)
  exact outside.prod ((map negate_poly).comp inside)

private theorem localOK_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => localOK p.1 p.2) Y B := by
  have pos := (filter (snd N B)).comp part_poly.snd'
  exact unary_le' ((length_list L).comp pos) (const 1)

private theorem base_poly : ComputableInPolyTime base I C := by
  let q := fst I R
  exact filterWithInput (test := fun (p : Input) r => localOK p.2 r) (fst C Ns)
    (localOK_poly.comp (q.snd'.prod (snd I R)))

private theorem removed_poly : ComputableInPolyTime removed I C := by
  let q := fst I R
  exact filterWithInput (test := fun (p : Input) r => !localOK p.2 r) (fst C Ns)
    (bool_not.comp (localOK_poly.comp (q.snd'.prod (snd I R))))

private theorem guarded_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Rows × Clause Nat => guarded p.1 p.2)
    (encPair encRows R) B := by
  let Q := encPair encRows R
  let U := encPair Q L
  let q := fst U L
  let ls := (negate_poly.comp q.snd').prod (snd U L)
  have relation := path_poly.comp (q.fst'.fst'.prod ls)
  have mate := anyWithInput (test := fun (p : (GuardImplicationTable.Rows × Clause Nat) × Literal Nat) u =>
    path p.1.1 p.2.negate u) (fst Q L).snd' relation
  exact anyWithInput (test := fun (p : GuardImplicationTable.Rows × Clause Nat) (l : Literal Nat) => p.2.any (path p.1 l.negate))
    (snd encRows R) mate

theorem safe_poly : ComputableInPolyTime safe I B := by
  have binary : ComputableInPolyTime Obligations.frame C C := filter (unary_le' (length_list L) (const 2))
  let Q := encPair encRows C
  have synopsis := (collect_poly.comp (graph_poly.comp (binary.comp base_poly))).prod removed_poly
  have test := guarded_poly.comp ((fst Q R).fst'.prod (snd Q R))
  have all := allWithInput (test := fun (p : GuardImplicationTable.Rows × CNF Nat) r => guarded p.1 r)
    (snd encRows C) test
  have empty : ComputableInPolyTime (List.isEmpty : CNF Nat → Bool) C B := by fun_prop
  exact ((empty.comp removed_poly).ite (const true) (all.comp synopsis)).of_enc_eq (fun _ => rfl)

theorem compile_poly : ComputableInPolyTime compile I (encOption encBoard) := by
  have make := mapWithInput (f := fun (p : Input) r => part p.2 r) base_poly
    (part_poly.comp ((fst I R).snd'.prod (snd I R)))
  exact safe_poly.ite ((optionSome encBoard).comp make) (const none)

theorem residual_poly : ComputableInPolyTime (fun p : Board × Sample => residual p.1 (assignment p.2)) D C := by
  let recordCode := snd D ORow
  have a : ComputableInPolyTime (fun p : (Board × Sample) × Record => Clause.eval (assignment p.1.2) p.2.1)
      (encPair D ORow) B := Clause.computableInPolyTime_eval recordCode.fst'
    (contains (fst (encPair D ORow) N).fst'.snd' (snd (encPair D ORow) N))
  have notHold : ComputableInPolyTime (fun p : (Board × Sample) × Record => !Clause.eval (assignment p.1.2) p.2.1)
      (encPair D ORow) B := bool_not.comp a
  have keep := filterWithInput (test := fun (p : Board × Sample) r => !Clause.eval (assignment p.2) r.1)
    (fst encBoard Ns) notHold
  exact (map (snd R R)).comp keep

theorem eval_poly : ComputableInPolyTime (fun p : Board × Sample => eval p.1 (assignment p.2)) D B :=
  HornSAT.computableInPolyTime_solve.comp residual_poly

def run (p : Input × Sample) : Option Bool := (compile p.1).map (fun cs => eval cs (assignment p.2))

theorem run_exact {p : Input} {xs : Sample} {answer : Bool} (h : run (p,xs) = some answer) :
    answer = true ↔ ∃ b : Nat → Bool, (∀ v, v ∉ p.2 → b v = assignment xs v) ∧ p.1.eval b = true := by
  cases admitted : compile p with
  | none => simp [run,admitted] at h
  | some board =>
    have eq : eval board (assignment xs) = answer := by simpa [run,admitted] using h
    exact eq ▸ projection_exact admitted (assignment xs)

theorem run_poly : ComputableInPolyTime run (encPair I Ns) (encOption B) := by
  let Q := encPair I Ns
  have board := compile_poly.comp (fst I Ns)
  have solve := eval_poly.comp ((snd Q encBoard).prod (fst Q encBoard).snd')
  exact optionMapWithInput (f := fun (p : Input × Sample) cs => eval cs (assignment p.2)) board solve

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation
