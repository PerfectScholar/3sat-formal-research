import ResidualSemanticSupportSignedFlood
import ResidualSemanticSupportFloodClosureNative
import ResidualHornPairSaturationNative

/-! Charge discovery, all four phase tests, and the shared signed rewrite. -/
namespace CanonicalResidual.SemanticSupport.SignedFlood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names Ends)
open ParityReach (Edge encEdge encEdges)

set_option maxHeartbeats 650000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Ph := encPair encBool encBool
private abbrev Phs := encList Ph
private abbrev Pool := encList Ns
private abbrev Q := encPair C E
private abbrev H := encPair Q Pool
private abbrev Pr := encPair E (encPair Ns Phs)
private abbrev Prs := encList Pr
private abbrev Pl := encPair Ns C
private abbrev Pls := encList Pl

theorem certified_poly (k : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × Ends => certified k p.1 p.2) Q Pool := by
  let form := fst C E
  have names := (CNF.computableInPolyTime_distinctVars N).comp form
  have floodInput : ComputableInPolyTime (fun p : (CNF Nat × Ends) × Nat => (p.1.1,(p.1.2,p.2)))
      (encPair Q N) (encPair C (encPair E N)) :=
    (fst Q N).fst'.prod ((fst Q N).snd'.prod (snd Q N))
  have one : ComputableInPolyTime (fun p : (CNF Nat × Ends) × Nat => TwoTerminal.flood k p.1.1 p.1.2 p.2)
      (encPair Q N) Ns := ((TwoTerminal.flood_poly k).comp floodInput).of_enc_eq (fun _ => rfl)
  have pool := mapWithInput (f := fun (p : CNF Nat × Ends) s => TwoTerminal.flood k p.1 p.2 s)
    names one
  have layout := (fst Q Ns).fst'.prod ((fst Q Ns).snd'.prod (snd Q Ns))
  have test : ComputableInPolyTime (fun p : (CNF Nat × Ends) × Names =>
      TwoTerminal.valid k p.1.1 (p.1.2,p.2)) (encPair Q Ns) encBool :=
    (TwoTerminal.valid_poly k).comp layout
  have run := filterWithInput (test := fun (p : CNF Nat × Ends) ns =>
    TwoTerminal.valid k p.1 (p.2,ns)) pool test
  exact run.of_enc_eq (fun _ => rfl)

theorem rejects_poly (k : Nat) : ComputableInPolyTime
    (fun p : ((CNF Nat × Ends) × List Names) × Phase => rejects k p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair H Ph) encBool := by
  let input := encPair H Ph
  let data := fst input Ns
  let raw := data.fst'.fst'
  let region := raw.snd'.prod (snd input Ns)
  let packed := (raw.fst'.prod region).prod data.snd'
  have test := (Probe.scan_poly k).comp (TwoTerminal.specification_poly.comp packed)
  exact anyWithInput (fst H Ph).snd' test

theorem packet_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Ends => packet k p.1 p.2) Q Pr := by
  let names := (flatten N).comp (snd Q Pool)
  have rejected := filterWithInput (test := fun (v : (CNF Nat × Ends) × List Names) p =>
    rejects k v.1.1 v.1.2 v.2 p) (const TwoTerminal.bits) (rejects_poly k)
  have form := (fst Q Pool).snd'.prod (names.prod rejected)
  have packed : ComputableInPolyTime (fun p : CNF Nat × Ends => (p,certified k p.1 p.2)) Q H :=
    id'.prod (certified_poly k)
  exact (form.comp packed).of_enc_eq (fun _ => rfl)

theorem packets_poly (k : Nat) : ComputableInPolyTime (packets k) C Prs := by
  have pairs := TwoTerminal.endpointPairs_poly.comp (CNF.computableInPolyTime_distinctVars N)
  have unequal : ComputableInPolyTime (fun e : Ends => e.1 != e.2) E encBool :=
    bool_not.comp (beq (fst N N) (snd N N))
  exact mapWithInput ((filter unequal).comp pairs) (packet_poly k)

private theorem summary_poly : ComputableInPolyTime summary Pr C := by
  let entry := fst Pr Ph
  let border := entry.fst'
  let phase := snd Pr Ph
  have first := border.fst'.prod (bool_not.comp phase.fst')
  have second := border.snd'.prod (bool_not.comp phase.snd')
  exact mapWithInput (snd E (encPair Ns Phs)).snd'
    (cons' first (cons' second (const [])))

private theorem toPlans_poly :
    ComputableInPolyTime (fun ps : List Profile => ps.map asPlan) Prs Pls :=
  map ((snd E (encPair Ns Phs)).fst'.prod summary_poly)

theorem planList_poly (k : Nat) : ComputableInPolyTime (planList k) C Pls :=
  toPlans_poly.comp (packets_poly k)

theorem edgeFor_poly : ComputableInPolyTime edgeFor Pr (encOption encEdge) := by
  let x := fst E (encPair Ns Phs)
  let phases := (snd E (encPair Ns Phs)).snd'
  let label (b : Bool) := (optionSome encEdge).comp (x.fst'.prod (x.snd'.prod (const b)))
  let tests (b : Bool) := bool_and' (contains phases (const (false,b)))
    (contains phases (const (true,!b)))
  exact (tests true).ite (label false) ((tests false).ite (label true) (const none))

private def emit (p : Profile) : List Edge :=
  match edgeFor p with | none => [] | some e => [e]

private theorem emit_poly : ComputableInPolyTime emit Pr encEdges := by
  have run := optionElimWithInput (body := fun (_ : Profile) e => [e]) edgeFor_poly (const [])
    (cons' (snd Pr encEdge) (const []))
  exact run.of_enc_eq (fun p => by cases e : edgeFor p <;> simp [emit,e])

private theorem allEdges_poly :
    ComputableInPolyTime (fun ps : List Profile => ps.filterMap edgeFor) Prs encEdges := by
  have compute := flatMapWithInput (f := fun (_ : List Profile) p => emit p) id'
    (emit_poly.comp (snd Prs Pr))
  apply compute.of_enc_eq
  intro ps
  congr 1
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases e : edgeFor p <;> simp [emit,e,ih]

theorem prepare_poly (k : Nat) : ComputableInPolyTime (prepare k) C C := by
  let ps := snd C Prs
  have framedBits := ForcedFlood.finish_poly.comp ((fst C Prs).prod (toPlans_poly.comp ps))
  have edgeBits := allEdges_poly.comp ps
  have batch : ComputableInPolyTime (fun f : CNF Nat => (f,packets k f)) C (encPair C Prs) :=
    id'.prod (packets_poly k)
  have transform := HornPair.quotientWith_poly.comp (framedBits.prod edgeBits)
  exact (HornPair.clean_poly.comp (transform.comp batch)).of_enc_eq (fun _ => rfl)

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (FloodClosure.solve k f).orElse (fun _ => FloodClosure.solve k (prepare k f))

theorem solve_sound {k : Nat} {f : CNF Nat} {b : Bool} (h : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : FloodClosure.solve k f with
  | none =>
    have found : FloodClosure.solve k (prepare k f) = some b := by simpa [solve,old] using h
    exact (FloodClosure.solve_sound found).trans (prepare_sat k f)
  | some _ => exact FloodClosure.solve_sound (old.trans (by simpa [solve,old] using h))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C (encOption encBool) := by
  have first := FloodClosure.solve_poly k
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) first
    (first.comp (prepare_poly k)) ((optionSome encBool).comp (snd C encBool))
  exact run.of_enc_eq (fun f => by cases old : FloodClosure.solve k f <;> simp [solve,old])

theorem solve_preserves {k : Nat} {f : CNF Nat} {b : Bool} (old : FloodClosure.solve k f = some b) :
    solve k f = some b := by simp [solve,old]

end CanonicalResidual.SemanticSupport.SignedFlood
