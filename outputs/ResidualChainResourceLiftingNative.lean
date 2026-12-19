import ResidualChainResourceLifting
import ResidualBinaryTorsoPathActual

namespace CanonicalResidual.ChainMatching.Resources.Lifting

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 530000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N (encPair N N)
private abbrev Es := encList E
private abbrev W := encPair Es Ns
private abbrev P := encPair W (encPair Ns C)
private abbrev B := encBool
private abbrev O := encOption B

theorem coversClause_poly : ComputableInPolyTime coversClause R B := by
  let start := (optionIsSome (id' (encIn := encOption N))).comp (readUnit_poly true)
  let stop := (optionIsSome (id' (encIn := encOption N))).comp (readUnit_poly false)
  let edge := (optionIsSome (id' (encIn := encOption E))).comp readEdge_poly
  exact bool_or' (bool_or' (bool_or' start stop) edge) negativePair_poly

theorem functional_poly : ComputableInPolyTime functional Es B := by
  let K := encPair Es E
  let p := (fst K E).snd'
  let d := snd K E
  let apart := bool_not.comp (beq p.fst' d.fst')
  let ok := bool_or' apart (beq p d)
  let inner := allWithInput (test := fun (r : List Edge × Edge) (e : Edge) =>
    r.2.1 != e.1 || r.2 == e) (fst Es E) ok
  exact allWithInput (test := fun (r : List Edge) (d : Edge) =>
    r.all fun e => d.1 != e.1 || d == e) id' inner

private theorem names_poly : ComputableInPolyTime (fun f : CNF Nat => (f.flatten.map Prod.fst)) C Ns :=
  (ComputableInPolyTime.map (fst N B)).comp (flatten L)

private theorem packet_poly :
    ComputableInPolyTime (fun f => (network f,(roots f,collisionTable f))) C P :=
  network_poly.prod (roots_poly.prod collisionTable_poly)

private theorem carriers_packet_poly :
    ComputableInPolyTime (fun p : Network × List Nat × CNF Nat =>
      p.2.1 ++ (p.1.2 ++ (p.1.1.map Prod.fst ++ p.1.1.map (fun e => e.2.2)))) P Ns := by
  let g := fst W (encPair Ns C)
  let h := snd W (encPair Ns C)
  let arcs := g.fst'
  let left := (ComputableInPolyTime.map (fst N (encPair N N))).comp arcs
  let right := (ComputableInPolyTime.map (snd N (encPair N N)).snd').comp arcs
  exact listAppend' h.fst' (listAppend' g.snd' (listAppend' left right))

theorem carriers_poly : ComputableInPolyTime carriers C Ns := carriers_packet_poly.comp packet_poly

private theorem separated_packet_poly :
    ComputableInPolyTime (fun p : Network × List Nat × CNF Nat =>
      let flags := p.2.1 ++ (p.1.2 ++ (p.1.1.map Prod.fst ++ p.1.1.map (fun e => e.2.2)))
      let seats := p.1.1.map (fun e => e.2.1) ++ p.2.2.flatten.map Prod.fst
      flags.all fun v => !seats.contains v) P B := by
  let pairN := encPair Ns Ns
  let g := fst W (encPair Ns C)
  let h := snd W (encPair Ns C)
  let arcs := g.fst'
  let extra := names_poly.comp h.snd'
  let offers := (ComputableInPolyTime.map (snd N (encPair N N)).fst').comp arcs
  let seats := listAppend' offers extra
  let read := contains (fst pairN N).snd' (snd pairN N)
  let gate := allWithInput (test := fun (p : List Nat × List Nat) v => !p.2.contains v)
    (fst Ns Ns) (bool_not.comp read)
  exact (gate.comp (carriers_packet_poly.prod seats)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] coversClause functional network roots collisionTable in
theorem checked_poly : ComputableInPolyTime checked C B := by
  let packet := snd C P
  let every := allWithInput (test := fun (_ : CNF Nat) r => coversClause r)
    id' (coversClause_poly.comp (snd C R))
  let cover := every.comp (fst C P)
  let determinate := functional_poly.comp packet.fst'.fst'
  let distinct := separated_packet_poly.comp packet
  exact ((bool_and' (bool_and' cover determinate) distinct).comp (id'.prod packet_poly)).of_enc_eq
    (fun _ => rfl)

def inspect (f : CNF Nat) : Option Bool :=
  (attempt f (demands f)).bind fun b =>
    if b then if checked f then some true else none else some false

attribute [local irreducible] attempt checked in
theorem inspect_exact {f : CNF Nat} {b : Bool} (found : inspect f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨answer,matched,returned⟩ := Option.bind_eq_some_iff.mp found
  cases answer
  · have no : ¬ f.Satisfiable :=
      Resources.reject_sound (beq_iff_eq.mpr matched)
    have result : b = false := by simpa using returned.symm
    simp [result,no]
  · by_cases ok : checked f = true
    · have result : b = true := by simpa [ok] using returned.symm
      rw [result]
      exact (attempt_exact matched).trans (checked_sat ok)
    · simp [ok] at returned

attribute [local irreducible] attempt demands checked in
theorem inspect_poly : ComputableInPolyTime inspect C O := by
  let entered := attempt_poly.comp (id'.prod demands_poly)
  let ok := checked_poly.comp (fst C B)
  let yes := ok.ite (const (encOut := O) (some true)) (const none)
  let no := const (encIn := encPair C B) (encOut := O) (some false)
  let choose := (snd C B).ite yes no
  exact (optionElimWithInput (body := fun f b =>
    if b then if checked f then some true else none else some false)
    entered (const none) choose).of_enc_eq (fun f => by
      unfold inspect
      simp only [Function.comp_apply]
      cases attempt f (demands f) <;> rfl)

def solve (f : CNF Nat) : Option Bool := (inspect f).orElse (fun _ => ChainMatching.solve f)

attribute [local irreducible] inspect ChainMatching.solve in
theorem solve_exact {f : CNF Nat} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : inspect f with
  | none => exact ChainMatching.solve_exact (by simpa [solve,h] using found)
  | some answer =>
    have same : answer = b := by simpa [solve,h] using found
    exact same ▸ inspect_exact h

attribute [local irreducible] inspect attempt ChainMatching.solve in
theorem solve_extends {f : CNF Nat} {b : Bool} (old : Resources.solve f = some b) : solve f = some b := by
  cases h : inspect f with
  | none =>
    have oldReject : Resources.reject f = false := by
      apply Bool.eq_false_of_not_eq_true
      intro rejected
      have noMatch : attempt f (demands f) = some false := beq_iff_eq.mp rejected
      simp [inspect,noMatch] at h
    simpa [solve,h,Resources.solve,oldReject] using old
  | some answer =>
    have same : answer = b := Bool.eq_iff_iff.mpr ((inspect_exact h).trans (Resources.solve_exact old).symm)
    simp [solve,h,same]

theorem solve_poly : ComputableInPolyTime solve C O :=
  BinaryTorsoPath.Mixed.orElse_poly inspect_poly ChainMatching.solve_poly

end CanonicalResidual.ChainMatching.Resources.Lifting
