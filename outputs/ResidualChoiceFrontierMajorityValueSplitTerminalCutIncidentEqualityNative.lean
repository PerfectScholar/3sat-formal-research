import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityQuotient
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsScheduleNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

open SignedSharing (Form Triple encForm encTriple)
open Ports.Closure (cleanStep quotient)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Rows encRows)

set_option maxHeartbeats 2000000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev L := encList N
private abbrev C := encCNF
private abbrev F := encForm
private abbrev Q := encPair F E
private abbrev T := encTriple
private abbrev A := encPair N F
private abbrev W := encPair N (encPair L encRows)
private abbrev O := encOption Q
private abbrev PairOption := encOption E

theorem clause_poly : ComputableInPolyTime (fun p : Nat × Triple => clause p.1 p.2)
    (encPair N T) BatchBinary.encRow := by
  let P := encPair N T
  let r := snd N T
  let x := r.fst'
  let y := r.snd'.fst'
  let z := r.snd'.snd'
  let p := fst N T
  let no := const (encIn := P) (encOut := B) false
  let yes := const (encIn := P) (encOut := B) true
  let tail := const (encIn := P) (encOut := BatchBinary.encRow) ([] : Clause Nat)
  have first := cons' (y.prod no) (cons' (z.prod no) tail)
  have second := cons' (x.prod no) (cons' (z.prod yes) tail)
  have last := cons' (x.prod no) (cons' (y.prod yes) tail)
  exact ((beq x p).ite first ((beq y p).ite second last)).of_enc_eq (fun v => by
    by_cases h : v.2.1 = v.1 <;> by_cases k : v.2.2.1 = v.1 <;> simp [clause,h,k])

theorem encode_poly : ComputableInPolyTime (fun p : Nat × Form => encode p.1 p.2) A C := by
  have unit := cons' ((fst N F).prod (const false)) (const (encOut := BatchBinary.encRow) ([] : Clause Nat))
  have body := mapWithInput (f := fun (v : Nat × Form) r => clause v.1 r) (snd N F)
    (clause_poly.comp ((fst A T).fst'.prod (snd A T)))
  exact cons' unit body

theorem table_poly : ComputableInPolyTime (fun p : Nat × Form => table p.1 p.2) A encRows :=
  GuardImplicationTable.collect_poly.comp (GuardImplicationTable.graph_poly.comp encode_poly)

theorem forces_poly : ComputableInPolyTime (fun p : Rows × Nat => forces p.1 p.2) (encPair encRows N) B := by
  let x := snd encRows N
  exact GuardImplicationTable.path_poly.comp ((fst encRows N).prod
    ((x.prod (const true)).prod (x.prod (const false))))

theorem search_poly : ComputableInPolyTime (fun w : Nat × List Nat × Rows => search w.1 w.2.1 w.2.2) W
    (encOption N) := by
  let w := fst W N
  let x := snd W N
  have apart := ComputableInPolyTime.bne w.fst' x
  have forced := forces_poly.comp (w.snd'.snd'.prod x)
  exact findWithInput (test := fun (w : Nat × List Nat × Rows) x => w.1 != x && forces w.2.2 x)
    (snd N (encPair L encRows)).fst' (bool_and' apart forced)

private theorem names_poly : ComputableInPolyTime (fun f : Form => (Pivot.names f).dedup) F L :=
  (AutarkyProfile.dedup_poly N).comp Pivot.names_poly

theorem candidate_poly : ComputableInPolyTime (fun p : Form × Nat => candidate p.1 p.2)
    (encPair F N) PairOption := by
  let I := encPair F N
  let p := snd F N
  have localRows := Pivot.incident_poly
  have packed := p.prod ((names_poly.comp localRows).prod (table_poly.comp (p.prod localRows)))
  have found := search_poly.comp packed
  have make := (optionSome E).comp ((fst I N).snd'.prod (snd I N))
  have paired := optionElimWithInput (body := fun (v : Form × Nat) x => some (v.2,x))
    found (const none) make
  refine paired.of_enc_eq ?_
  rintro ⟨f,p⟩
  cases h : search p (targets f p) (table p (Pivot.incident f p)) <;>
    simp [candidate,targets] at h ⊢ <;> simp [h]

theorem first_poly : ComputableInPolyTime first F PairOption := by
  let list := encList PairOption
  have all := mapWithInput (f := fun (f : Form) p => candidate f p) names_poly candidate_poly
  have active := findWithInput (test := fun (_ : List (Option (Nat × Nat))) v => v.isSome)
    (id' (encIn := list)) (optionIsSome (snd list PairOption))
  have pick := optionElimWithInput (body := fun (_ : List (Option (Nat × Nat))) p => p)
    active (const none) (snd list PairOption)
  have same (xs : List Nat) (visit : Nat → Option (Nat × Nat)) :
      ((xs.map visit).find? Option.isSome).elim none id = xs.findSome? visit := by
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      cases h : visit p with
      | none => simpa [h] using ih
      | some pair => simp [h]
  exact (pick.comp all).of_enc_eq (fun f => congrArg PairOption (same _ _).symm)

theorem select_poly : ComputableInPolyTime select Q O := by
  have found := first_poly.comp (fst F E)
  have clean := Ports.Closure.cleanStep_poly.comp Ports.Closure.quotient_poly
  have after := optionElimWithInput (body := fun (q : Query) p => cleanStep (quotient q p))
    found (const none) clean
  have run := optionElimWithInput (body := fun (_ : Query) q => some q)
    Ports.Closure.cleanStep_poly after ((optionSome Q).comp (snd Q Q))
  exact run.of_enc_eq (fun q => by cases h : cleanStep q <;> cases h' : first q.1 <;> simp [select,h,h'])

theorem step_bits (q : Query) : (Q (step q)).length ≤ (Q q).length := by
  cases h : select q with
  | none => simp [step,h]
  | some out =>
    rw [step,h,Option.getD_some]
    rcases select_cases h with first | ⟨p,x,_,second⟩
    · exact Ports.Closure.cleanStep_bits first
    · exact (Ports.Closure.cleanStep_bits second).trans (Ports.Closure.quotient_bits q (p,x))

theorem step_poly : ComputableInPolyTime step Q Q := by
  have run := optionElimWithInput (body := fun (_ : Query) q => q) select_poly id' (snd Q Q)
  exact run.of_enc_eq (fun q => by cases h : select q <;> simp [step,h])

theorem core_poly : ComputableInPolyTime core Q Q :=
  iterate_of_bounded_growth ((length_list T).comp (fst F E)) id' step_poly (growth := 0)
    (fun q => by simpa only [Nat.add_zero] using step_bits q)

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := by
  have run := optionElimWithInput (body := fun (_ : Query) b => some b)
    (Wires.solve_poly.comp core_poly) Wires.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by cases h : Wires.solve (core q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
