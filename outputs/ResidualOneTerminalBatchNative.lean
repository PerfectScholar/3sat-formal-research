import ResidualOneTerminalBatch
import ResidualTwoTerminalNative

namespace CanonicalResidual.OneTerminalBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows outsideRows)

set_option maxHeartbeats 1100000

private abbrev B := encBool
private abbrev N := encNat
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev NS := encList N
private abbrev P := encPair N N
private abbrev E := encPair N NS
private abbrev ES := encList E
private abbrev I := encPair C E

private theorem inScope_poly : ComputableInPolyTime (fun p : Region × Clause Nat => inScope p.1 p.2)
    (encPair E R) B := by
  let Q := encPair (encPair E R) L
  let v := (snd (encPair E R) L).fst'
  let q := (fst (encPair E R) L).fst'
  have accept := bool_or' (contains q.snd' v) (beq v q.fst')
  exact allWithInput (snd E R) accept

private theorem layout_poly (cap : Nat) : ComputableInPolyTime (fun p : CNF Nat × Region => layout cap p.1 p.2) I B := by
  let g := fst C E
  let q := snd C E
  let ns := q.snd'
  have suitable := bool_not.comp (contains ns q.fst')
  have size := unary_le' ((length_list N).comp ns) (const cap)
  have rows := TwoTerminal.localRows_poly.comp (g.prod ns)
  let J := encPair E C
  have all := allWithInput (test := fun (p : Region × CNF Nat) r => inScope p.1 r) (snd E C)
    (inScope_poly.comp ((fst J R).fst'.prod (snd J R)))
  exact (bool_and' suitable (bool_and' size (all.comp (q.prod rows)))).of_enc_eq (fun _ => rfl)

private theorem phase_poly (bit : Bool) : ComputableInPolyTime (fun p : CNF Nat × Region => phase p.1 p.2 bit) I C := by
  let q := snd C E
  have rows := TwoTerminal.localRows_poly.comp ((fst C E).prod q.snd')
  exact TwoTerminal.restrict_poly.comp (rows.prod (q.fst'.prod (const bit)))

theorem check_poly (cap : Nat) : ComputableInPolyTime (fun p : CNF Nat × Region => check cap p.1 p.2) I B := by
  let accepts (bit : Bool) := bool_not.comp ((Probe.scan_poly cap).comp (phase_poly bit))
  exact bool_and' (layout_poly cap) (bool_and' (accepts false) (accepts true))

private theorem seeds_poly : ComputableInPolyTime seeds NS (encList P) := by
  have forRoot : ComputableInPolyTime (fun p : Names × Nat => p.1.map (p.2,·)) (encPair NS N) (encList P) :=
    mapWithInput (fst NS N) ((fst (encPair NS N) N).snd'.prod (snd (encPair NS N) N))
  exact flatMapWithInput id' forRoot

theorem discover_poly (cap : Nat) : ComputableInPolyTime (discover cap) C ES := by
  let q := snd C P
  have layoutInput := (fst C P).prod ((q.fst'.prod q.fst').prod q.snd')
  have flood := (TwoTerminal.flood_poly cap).comp layoutInput
  have build : ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) =>
      (p.2.1,TwoTerminal.flood cap p.1 (p.2.1,p.2.1) p.2.2)) (encPair C P) E := q.fst'.prod flood
  have active : ComputableInPolyTime (fun f : CNF Nat => seeds f.distinctVars) C (encList P) :=
    seeds_poly.comp (CNF.computableInPolyTime_distinctVars encNat)
  have candidates := mapWithInput (f := fun (f : CNF Nat) p =>
    (p.1,TwoTerminal.flood cap f (p.1,p.1) p.2)) active build
  exact ((AutarkyProfile.dedup_poly E).comp candidates).of_enc_eq (fun _ => rfl)

theorem selected_poly (cap : Nat) : ComputableInPolyTime (selected cap) C ES :=
  filterWithInput (discover_poly cap) (check_poly cap)

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) C C := by
  have listed := (map (snd N NS)).comp (selected_poly cap)
  have allNames := (flatten N).comp listed
  exact (TwoTerminal.outsideRows_poly.comp (id'.prod allNames)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.OneTerminalBatch
