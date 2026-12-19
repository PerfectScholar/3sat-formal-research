import ResidualScopeGuardWitnessPropagationSignalsCatalogNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Signals

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Envelope (head)

set_option maxHeartbeats 1250000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev T := encBoard
private abbrev Row := encPair R R
private abbrev Key := encPair N (encOption encTerm)
abbrev encTable := encList Key

private theorem head_poly : ComputableInPolyTime head Row B :=
  anyWithInput (test := fun (_ : Propagation.Record) (l : Literal Nat) => l.2) (snd R R) (snd Row L).snd'

private theorem denials_poly : ComputableInPolyTime denials T T := filter (bool_not.comp head_poly)

private theorem wanted_poly : ComputableInPolyTime wanted T Ns :=
  (CNF.computableInPolyTime_distinctVars N).comp ((map (snd R R)).comp denials_poly)

private abbrev EvalNames := encPair encCatalog Ns

private def entries (p : Catalog × List Nat) : Table := p.2.map (fun v => (v,select p.1 v))

private theorem entries_poly : ComputableInPolyTime entries EvalNames encTable := by
  let D := EvalNames
  let v := snd D N
  have selectAt : ComputableInPolyTime (fun p : (Catalog × List Nat) × Nat => select p.1.1 p.2)
      (encPair D N) (encOption encTerm) := select_poly.comp ((fst D N).fst'.prod v)
  have entry : ComputableInPolyTime (fun p : (Catalog × List Nat) × Nat => (p.2,select p.1.1 p.2)) (encPair D N) Key :=
    v.prod selectAt
  unfold entries
  exact mapWithInput (f := fun (p : Catalog × List Nat) v => (v,select p.1 v)) (snd encCatalog Ns) entry

theorem schedule_poly : ComputableInPolyTime schedule T encTable :=
  (entries_poly.comp (catalog_poly.prod wanted_poly)).of_enc_eq (fun _ => rfl)

private theorem lookup_poly : ComputableInPolyTime (fun p : Table × Nat => lookup p.1 p.2)
    (encPair encTable N) encTerm := by
  let P := encPair encTable N
  let r := snd P Key
  let q := fst P Key
  have pick := findWithInput (test := fun (p : Table × Nat) r => r.1 == p.2) (fst encTable N) (beq r.fst' q.snd')
  have read := optionMapWithInput (f := fun (_ : Table × Nat) (r : Nat × Option Term) => r.2) pick r.snd'
  have first := optionGetDWithInput read (const none)
  exact optionGetDWithInput first (const (none,false))

private theorem releases_poly : ComputableInPolyTime releases encTerm B := by
  have code := bool_and' (bool_not.comp (optionIsSome (fst (encOption L) B))) (bool_not.comp (snd (encOption L) B))
  exact code.of_enc_eq (fun ⟨l,b⟩ => by cases l <;> rfl)

private theorem negateTerm_poly : ComputableInPolyTime negateTerm encTerm R := by
  let l := snd encTerm L
  have negate := l.fst'.prod (bool_not.comp l.snd')
  have row : ComputableInPolyTime (fun p : Term × Literal Nat => [p.2.negate]) (encPair encTerm L) R :=
    cons' negate (const [])
  exact optionElimWithInput (body := fun (_ : Term) (l : Literal Nat) => [l.negate])
    (fst (encOption L) B) (const []) row

private theorem emit_poly : ComputableInPolyTime (fun p : Table × Propagation.Record => emit p.1 p.2)
    (encPair encTable Row) C := by
  let P := encPair encTable Row
  let q := fst P L
  let l := snd P L
  let inside := (snd encTable Row).snd'
  have expr : ComputableInPolyTime (fun p : (Table × Propagation.Record) × Literal Nat => lookup p.1.1 p.2.1)
      (encPair P L) encTerm := lookup_poly.comp (q.fst'.prod l.fst')
  have release : ComputableInPolyTime (fun p : (Table × Propagation.Record) × Literal Nat => releases (lookup p.1.1 p.2.1))
      (encPair P L) B := releases_poly.comp expr
  have rendered : ComputableInPolyTime (fun p : (Table × Propagation.Record) × Literal Nat => negateTerm (lookup p.1.1 p.2.1))
      (encPair P L) R := negateTerm_poly.comp expr
  have hit := anyWithInput (test := fun (p : Table × Propagation.Record) (l : Literal Nat) => releases (lookup p.1 l.1))
    inside release
  have tails := flatMapWithInput (f := fun (p : Table × Propagation.Record) (l : Literal Nat) => negateTerm (lookup p.1 l.1))
    inside rendered
  have row := listAppend' (snd encTable Row).fst' tails
  exact hit.ite (const (encOut := C) []) (cons' row (const []))

theorem render_poly : ComputableInPolyTime render (encPair T encTable) C := by
  let P := encPair T encTable
  have selected := denials_poly.comp (fst T encTable)
  have out := emit_poly.comp ((fst P Row).snd'.prod (snd P Row))
  exact flatMapWithInput (f := fun (p : Board × Table) r => emit p.2 r) selected out

private theorem ready_poly : ComputableInPolyTime ready encTable B :=
  allWithInput (test := fun (_ : Table) (r : Nat × Option Term) => r.2.isSome)
    id' (optionIsSome (snd encTable Key).snd')

theorem project_poly : ComputableInPolyTime project T (encOption C) := by
  let p := snd T encTable
  have accept := (ready_poly.comp p).ite ((optionSome C).comp render_poly) (const none)
  exact accept.comp (id'.prod schedule_poly)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Signals
