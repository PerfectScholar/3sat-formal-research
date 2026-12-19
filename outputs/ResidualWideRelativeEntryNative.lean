import ResidualWideRelativeEntry

namespace CanonicalResidual.WideRelativeCompletion.Entry

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.AffineRows (encEqn)

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev I := encPair (encPair Ns Ws) Ws
private abbrev R := BatchBinary.encRow
private abbrev Rs := encList R
private abbrev Rep := encPair Ns (encPair Rs Rs)
private abbrev Reps := encList Rep
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Ms := encList M
private abbrev O := encOption M
private abbrev Os := encList O
private abbrev T := encPair C Reps
private abbrev OT := encOption T
private abbrev A := encPair C Os
private abbrev Answer := encOption B

set_option maxHeartbeats 1650000

theorem word_poly : ComputableInPolyTime word R W :=
  map (snd N B)

theorem request_poly : ComputableInPolyTime requestOf Rep I := by
  let bits := map word_poly
  let pos := bits.comp (snd Ns (encPair Rs Rs)).snd'
  let neg := bits.comp Exterior.negative_poly
  exact ((fst Ns (encPair Rs Rs)).prod pos).prod neg

theorem compileReport_poly : ComputableInPolyTime compileReport Rep O :=
  compile_poly.comp request_poly

private theorem merge_poly :
    ComputableInPolyTime (fun p : CNF Nat × List State => merge p.1 p.2) (encPair C Ms) M := by
  have boards : ComputableInPolyTime (fun xs : List State => xs.flatMap Prod.fst) Ms G :=
    flatMapWithInput (f := fun (_ : List State) s => s.1)
      (id' (encIn := Ms)) (snd Ms M).fst'
  have ordinary : ComputableInPolyTime (fun xs : List State => xs.flatMap Prod.snd) Ms C :=
    flatMapWithInput (f := fun (_ : List State) s => s.2)
      (id' (encIn := Ms)) (snd Ms M).snd'
  let parts := snd C Ms
  exact (boards.comp parts).prod (listAppend' (fst C Ms) (ordinary.comp parts))

private theorem unpack_poly : ComputableInPolyTime (Option.toList (α := State)) O Ms := by
  let item := snd O M
  have emit : ComputableInPolyTime (fun p : Option State × State => [p.2]) (encPair O M) Ms :=
    cons' item (const (encOut := Ms) [])
  exact (optionElimWithInput (body := fun (_ : Option State) s => [s]) id'
    (const (encOut := Ms) []) emit).of_enc_eq (fun p => by cases p <;> rfl)

theorem merge_polytime : ComputableInPolyTime (fun p : CNF Nat × List State => merge p.1 p.2) (encPair C Ms) M :=
  merge_poly

theorem option_state_to_list_poly : ComputableInPolyTime (Option.toList (α := State)) O Ms := unpack_poly

theorem assemble_poly : ComputableInPolyTime assemble T O := by
  let xs := snd C Os
  let pass := allWithInput (test := fun (_ : CNF Nat × List (Option State)) s => s.isSome)
    xs ((snd A O).optionIsSome)
  have keep : ComputableInPolyTime (fun rs : List (Option State) => rs.filterMap id) Os Ms :=
    (flatMapWithInput (f := fun (_ : List (Option State)) s => s.toList)
      (id' (encIn := Os)) (unpack_poly.comp (snd Os O))).of_enc_eq
      (fun _ => by rw [List.filterMap_eq_flatMap_toList]; rfl)
  let out := (optionSome M).comp (merge_poly.comp ((fst C Os).prod (keep.comp xs)))
  exact ((pass.ite out (const (encOut := O) none)).comp
    ((fst C Reps).prod ((map compileReport_poly).comp (snd C Reps)))).of_enc_eq (fun _ => rfl)

theorem attempt_poly (rankCap phaseCap : Nat) : ComputableInPolyTime (attempt rankCap phaseCap) M Answer := by
  let decision := (MixedSolver.attempt_poly rankCap).comp (snd T M)
  have finish : ComputableInPolyTime (fun batch : Exterior.Batch =>
      (assemble batch).bind (MixedSolver.attempt rankCap)) T Answer :=
    (optionElimWithInput (body := fun (_ : Exterior.Batch) s => MixedSolver.attempt rankCap s)
      assemble_poly (const (encOut := Answer) none) decision).of_enc_eq
      (fun b => by cases assemble b <;> simp)
  exact (optionElimWithInput (body := fun (_ : State) batch => (assemble batch).bind (MixedSolver.attempt rankCap))
    (Exterior.collect_poly rankCap phaseCap) (const (encOut := Answer) none)
    (finish.comp (snd M T))).of_enc_eq (fun s => by cases observed : Exterior.collect rankCap phaseCap s <;> simp [attempt,observed])

end CanonicalResidual.WideRelativeCompletion.Entry

