import ResidualIncidenceSaturated

namespace CanonicalResidual.IncidenceSaturated

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Ns := encList N
private abbrev I := encPair C (encPair N N)
private abbrev O := encOption C
private abbrev BitResult := encOption B

private theorem pairNames_poly : ComputableInPolyTime pairNames I Ns := by
  let pair := snd C (encPair N N)
  exact cons' pair.fst' (cons' pair.snd' (const []))

private theorem touches_poly : ComputableInPolyTime
    (fun p : Input × Clause Nat => IncidenceAutarky.touch (pairNames p.1) p.2) (encPair I R) B := by
  let J := encPair I R
  let part := pairNames_poly.comp (fst J L).fst'
  have present := UniformAutarky.member_poly.comp (part.prod (snd J L).fst')
  exact anyWithInput (test := fun (p : Input × Clause Nat) (l : Literal Nat) => (pairNames p.1).contains l.1)
    (snd I R) present

theorem touched_poly : ComputableInPolyTime touched I C :=
  filterWithInput (test := fun p r => IncidenceAutarky.touch (pairNames p) r)
    (fst C (encPair N N)) touches_poly

theorem retained_poly : ComputableInPolyTime retained I C :=
  filterWithInput (test := fun p r => !IncidenceAutarky.touch (pairNames p) r)
    (fst C (encPair N N)) (bool_not.comp touches_poly)

theorem frame_poly (x y : Bool) : ComputableInPolyTime (fun p => frame p x y) I C := by
  let pair := snd C (encPair N N)
  have first := TwoTerminal.restrict_poly.comp (touched_poly.prod (pair.fst'.prod (const x)))
  exact TwoTerminal.restrict_poly.comp (first.prod (pair.snd'.prod (const y)))

theorem ready_poly : ComputableInPolyTime ready I B := by
  let names := snd C (encPair N N)
  have diff := ComputableInPolyTime.bne names.fst' names.snd'
  let unary (x y : Bool) := (computableInPolyTime_all_length_le 1).comp (frame_poly x y)
  let checks (x : Bool) := bool_and' (unary x false) (unary x true)
  apply (bool_and' diff (bool_and' (checks false) (checks true))).of_enc_eq
  intro p
  simp [ready,bits]

theorem cube_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => cube p.1 p.2) (encPair N C) R := by
  let name := fst N C
  let clauses := snd N C
  have falseTerm := cons' (name.prod (const (encOut := B) false))
    (cons' (name.prod (const (encOut := B) true)) (const (encOut := R) []))
  exact (contains clauses (const (encOut := R) [])).ite falseTerm ((flatten L).comp clauses)

theorem bundle_poly : ComputableInPolyTime bundle I FourCube.encQuad := by
  let name := (snd C (encPair N N)).fst'
  let phase (x y : Bool) := cube_poly.comp (name.prod (frame_poly x y))
  exact (phase false false).prod ((phase false true).prod ((phase true false).prod (phase true true)))

theorem finish_poly : ComputableInPolyTime (fun p : Input × CNF Nat => finish p.1 p.2) (encPair I C) C := by
  let data := fst I C
  let names := data.snd'
  let g := snd I C
  have first := TwoTerminal.restrict_poly.comp (g.prod (names.fst'.prod (const false)))
  have second := TwoTerminal.restrict_poly.comp (first.prod (names.snd'.prod (const false)))
  exact listAppend' (retained_poly.comp data) second

theorem compile_poly : ComputableInPolyTime compile I O := by
  have build := optionMapWithInput (f := finish) (FourCube.synth_poly.comp bundle_poly) finish_poly
  exact ready_poly.ite build (const none)

theorem entry_poly : ComputableInPolyTime entry (encPair C Ns) O := by
  let ns := snd C Ns
  let first := listGetDWithInput ns (const 0) 0
  let second := listGetDWithInput ns (const 1) 0
  have synthesis := compile_poly.comp ((fst C Ns).prod (first.prod second))
  exact (beq ((length_list N).comp ns) (const 2)).ite synthesis (const none)

private theorem find_poly : ComputableInPolyTime find C (encOption Ns) :=
  findWithInput (test := fun f ns => (entry (f,ns)).isSome) IncidenceAutarky.zones_poly (optionIsSome entry_poly)

theorem reduce_poly : ComputableInPolyTime reduce C O :=
  optionGetDWithInput (optionMapWithInput (f := fun f ns => entry (f,ns)) find_poly entry_poly) (const none)

def binary (f : CNF Nat) : Option Bool := (reduce f).elim none TwoTerminal.finishBinary

theorem binary_exact {f : CNF Nat} {b : Bool} (out : binary f = some b) : b = true ↔ f.Satisfiable := by
  cases hit : reduce f with
  | none => simp [binary,hit] at out
  | some g =>
    have done : TwoTerminal.finishBinary g = some b := by simpa [binary,hit] using out
    exact (TwoTerminal.finishBinary_sound done).trans (reduce_sat hit)

theorem binary_poly : ComputableInPolyTime binary C BitResult :=
  optionElimWithInput (body := fun (_ : CNF Nat) g => TwoTerminal.finishBinary g) reduce_poly
    (const none) (TwoTerminal.finishBinary_poly.comp (snd C C))

def probe (f : CNF Nat) : Option Bool := (IncidenceAutarky.probe f).orElse
  (fun _ => binary (IncidenceAutarky.residual f))

attribute [local irreducible] IncidenceAutarky.probe IncidenceAutarky.residual binary in
theorem probe_exact {f : CNF Nat} {b : Bool} (out : probe f = some b) : b = true ↔ f.Satisfiable := by
  cases h : IncidenceAutarky.probe f with
  | none =>
    have new : binary (IncidenceAutarky.residual f) = some b := by simpa [probe,h] using out
    exact (binary_exact new).trans (IncidenceAutarky.residual_exact f)
  | some q => exact IncidenceAutarky.probe_exact (h.trans (by simpa [probe,h] using out))

attribute [local irreducible] IncidenceAutarky.probe IncidenceAutarky.residual binary in
theorem probe_poly : ComputableInPolyTime probe C BitResult := by
  let old := IncidenceAutarky.probe_poly
  let next := binary_poly.comp IncidenceAutarky.residual_poly
  have check : ComputableInPolyTime (fun f : CNF Nat => if (IncidenceAutarky.probe f).isSome
    then IncidenceAutarky.probe f else binary (IncidenceAutarky.residual f)) C BitResult :=
    (optionIsSome old).ite old next
  apply check.of_enc_eq
  intro f
  cases h : IncidenceAutarky.probe f <;> simp [probe,h]

end CanonicalResidual.IncidenceSaturated
