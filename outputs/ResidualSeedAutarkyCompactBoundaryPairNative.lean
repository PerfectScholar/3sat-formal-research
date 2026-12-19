import ResidualSeedAutarkyCompactBoundaryPair
import ResidualSeedAutarkyCompactSeparatorViewsNative
import ResidualSignedIncidenceProjectionNative
import ResidualUniqueAutarky

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.PairCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (bits)
open SeparatorProjection (Arm)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open Paired.RegionalProjection (buildBank_poly live live_poly)

set_option maxRecDepth 24000
set_option maxHeartbeats 8700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := encPair N N
private abbrev M := encPair B B
private abbrev I := encPair C E
private abbrev A := encPair Ns C
private abbrev As := encList A
private abbrev Y := encPair E (encPair C As)
private abbrev S := encPair M As
private abbrev Ss := encList S
private abbrev O := GuardImplicationTable.encOracle
private abbrev J := encPair Ns (encList O)
private abbrev G := encPair O (encList J)
private abbrev Gs := encList G
private abbrev P := encPair C (encOption Gs)
private abbrev Ps := encList P
abbrev encRoute := encPair E (encPair Ss Ps)

private theorem ports_poly : ComputableInPolyTime ports E Ns :=
  cons' (fst N N) (cons' (snd N N) (const []))

private theorem value_poly :
    ComputableInPolyTime (fun p : (TwoTerminal.Ends × Mode) × Nat => value p.1.1 p.1.2 p.2)
      (encPair (encPair E M) N) B := by
  let keys := fst (encPair E M) N
  let obs := snd (encPair E M) N
  unfold value
  exact (beq obs keys.fst'.fst').ite keys.snd'.fst' keys.snd'.snd'

theorem cutQuery_poly :
    ComputableInPolyTime BoundaryProjection.query (encPair C Ns) (encPair C Ns) := by
  let i := encPair C Ns
  let f := fst C Ns
  let vars := (CNF.computableInPolyTime_distinctVars N).comp f
  let q := fst i N
  let v := snd i N
  unfold BoundaryProjection.query
  exact f.prod (filterWithInput (test := fun (p : BoundaryProjection.Query) v => !p.2.contains v)
    vars (bool_not.comp (contains q.snd' v)))

theorem guard_poly : ComputableInPolyTime guard (encPair C Ns) C := by
  let d := encPair C Ns
  let ctx := fst (encPair d R) L
  let lit := (snd (encPair d R) L).fst'
  let test := allWithInput (test := fun (p : BoundaryProjection.Query × Clause Nat) l => p.1.2.contains l.1)
    (snd d R) (contains ctx.fst'.snd' lit)
  unfold guard
  exact filterWithInput (test := fun (p : BoundaryProjection.Query) r => r.all (fun l => p.2.contains l.1))
    (fst C Ns) test

theorem layout_poly : ComputableInPolyTime layout I Y := by
  let d := encPair C Ns
  let cut := (fst C E).prod (ports_poly.comp (snd C E))
  let scan := TwoTerminal.localRows_poly.comp ((fst d Ns).fst'.prod (snd d Ns))
  let certified := mapWithInput (f := fun (q : BoundaryProjection.Query) s => (s,TwoTerminal.localRows q.1 s))
    (discover_poly.comp cutQuery_poly) ((snd d Ns).prod scan)
  unfold layout
  exact (snd C E).prod ((guard_poly.prod certified).comp cut)

private theorem cofactor_poly :
    ComputableInPolyTime (fun p : (CNF Nat × TwoTerminal.Ends) × Mode => cofactor p.1.1 p.1.2 p.2)
      (encPair I M) C := by
  let base := fst I M
  let signs := snd I M
  let left := TwoTerminal.restrict_poly.comp (base.fst'.prod (base.snd'.fst'.prod signs.fst'))
  unfold cofactor
  exact TwoTerminal.restrict_poly.comp (left.prod (base.snd'.snd'.prod signs.snd'))

theorem scheduled_poly : ComputableInPolyTime scheduled Y Ss := by
  let d := encPair Y M
  let y := fst Y M
  let m := snd Y M
  let obs := ((fst d N).fst'.fst'.prod (fst d N).snd').prod (snd d N)
  have ground : ComputableInPolyTime (fun p : Layout × Mode => p.1.2.1.eval (value p.1.1 p.2)) d B :=
    CNF.computableInPolyTime_eval (σ := fun p : Layout × Mode => value p.1.1 p.2)
      y.snd'.fst' (value_poly.comp obs)
  let modes := filterWithInput (test := fun (l : Layout) m => l.2.1.eval (value l.1 m))
    (const (encIn := Y) (encOut := encList M) bits) ground
  let ctx := fst d A
  let arm := snd d A
  let restrict := cofactor_poly.comp ((arm.snd'.prod ctx.fst'.fst').prod ctx.snd')
  let fixed := mapWithInput (f := fun (p : Layout × Mode) a => (a.1,cofactor a.2 p.1.1 p.2))
    y.snd'.snd' (arm.fst'.prod restrict)
  unfold scheduled
  exact mapWithInput (f := fun (l : Layout) m =>
    (m,l.2.2.map fun p => (p.1,cofactor p.2 l.1 m))) modes (m.prod fixed)

theorem requests_poly : ComputableInPolyTime requests Ss (encList C) := by
  let item := snd Ss S
  let forms := (map (snd Ns C)).comp item.snd'
  let all := flatMapWithInput (f := fun (_ : Schedule) s => s.2.map Prod.snd)
    (id' (encIn := Ss)) forms
  exact (AutarkyProfile.dedup_poly C).comp all

private theorem reply_poly : ComputableInPolyTime reply C P := by
  let W := GuardedRegions.encViews
  let banks := map buildBank_poly
  unfold reply
  exact id'.prod ((optionMapWithInput (f := fun (_ : CNF Nat) xs => xs.map Paired.RegionalProjection.buildBank)
    SeparatorProjection.leaf_poly (banks.comp (snd C W))))

theorem answers_poly : ComputableInPolyTime answers Ss Ps :=
  (map reply_poly).comp requests_poly

private theorem lookup_poly :
    ComputableInPolyTime (fun p : Table × CNF Nat => lookup p.1 p.2) (encPair Ps C) (encOption Gs) := by
  let d := encPair Ps C
  let row := snd d P
  let key := (fst d P).snd'
  let found := findWithInput (test := fun (p : Table × CNF Nat) r => r.1 == p.2)
    (fst Ps C) (beq row.fst' key)
  refine (optionElimWithInput (body := fun (_ : Table × CNF Nat) r => r.2)
    found (const none) row.snd').of_enc_eq ?_
  intro p
  unfold lookup
  cases p.1.find? (fun e => e.1 == p.2) <;> rfl

private theorem hit_poly :
    ComputableInPolyTime (fun p : Table × (CNF Nat × Nat) => hit p.1 p.2.1 p.2.2)
      (encPair Ps (encPair C N)) B := by
  let d := encPair Ps (encPair C N)
  let cached := lookup_poly.comp ((fst Ps (encPair C N)).prod (snd Ps (encPair C N)).fst')
  let banks := optionGetDWithInput cached (const [])
  unfold hit
  exact anyWithInput (test := fun (p : Table × (CNF Nat × Nat)) g => live g p.2.2)
    banks (live_poly.comp ((snd d G).prod ((fst d G).snd'.snd')))

private theorem reads_poly :
    ComputableInPolyTime (fun p : (Table × (Nat × Nat)) × Arm =>
      reads p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair (encPair Ps E) A) B := by
  let input := fst (encPair Ps E) A
  let arm := snd (encPair Ps E) A
  let probe := hit_poly.comp (input.fst'.prod (arm.snd'.prod input.snd'.fst'))
  let yes := hit_poly.comp (input.fst'.prod (arm.snd'.prod input.snd'.snd'))
  let needed := contains arm.fst' input.snd'.snd'
  unfold reads
  exact bool_and' probe (needed.ite yes (const true))

theorem reach_poly :
    ComputableInPolyTime (fun p : Route × Nat => reach p.1 p.2) (encPair encRoute N) B := by
  let d := encPair encRoute N
  let ctx := fst d S
  let s := snd d S
  let endpoints := ctx.fst'.fst'
  let name := ctx.snd'
  let keys := (ctx.fst'.snd'.snd'.prod (endpoints.fst'.prod name))
  let check := allWithInput (test := fun (p : (Route × Nat) × (Mode × List Arm)) a =>
    reads p.1.1.2.2 p.1.1.1.1 p.1.2 a) s.snd'
    (reads_poly.comp ((keys.comp (fst (encPair d S) A)).prod (snd (encPair d S) A)))
  let cut := contains (ports_poly.comp endpoints) name
  let eval := value_poly.comp ((endpoints.prod s.fst').prod name)
  let bit := cut.ite eval (const true)
  unfold reach
  exact anyWithInput (test := fun (p : Route × Nat) (s : Mode × List Arm) =>
    (if (ports p.1.1).contains p.2 then value p.1.1 s.1 p.2 else true) &&
      s.2.all (reads p.1.2.2 p.1.1.1 p.2))
    (fst encRoute N).snd'.fst' (bool_and' bit check)

private theorem offerLayout_poly :
    ComputableInPolyTime (fun l : Layout =>
      if l.1.1 == l.1.2 || l.2.2.length < 2 then none else
        let xs := scheduled l
        let t := answers xs
        if t.all (fun p => p.2.isSome) then some (l.1,xs,t) else none)
      Y (encOption encRoute) := by
  let d := encPair Y Ss
  let l := fst Y Ss
  let xs := snd Y Ss
  let t := answers_poly.comp xs
  let stage := encPair d Ps
  let row := snd stage P
  let table := snd d Ps
  let ready := allWithInput (test := fun (_ : (Layout × Schedule) × Table) row => row.2.isSome)
    table (optionIsSome row.snd')
  let fields := (fst d Ps).fst'.fst'.prod ((fst d Ps).snd'.prod table)
  let made := (ready.ite ((optionSome encRoute).comp fields) (const none)).comp
    ((id' (encIn := d)).prod t)
  let same := beq (fst E (encPair C As)).fst' (fst E (encPair C As)).snd'
  let count := (length_list A).comp (snd E (encPair C As)).snd'
  let small := bool_not.comp (unary_le' (const 2) count)
  have remove := (bool_or' same small).ite (const none)
    (made.comp ((id' (encIn := Y)).prod scheduled_poly))
  refine remove.of_enc_eq ?_
  intro l
  by_cases h : 2 ≤ l.2.2.length
  · have no : ¬ l.2.2.length < 2 := Nat.not_lt.mpr h
    simp [no,h,Function.comp_def]
  · have yes : l.2.2.length < 2 := Nat.lt_of_not_ge h
    simp [yes,h]

theorem offer_poly : ComputableInPolyTime offer I (encOption encRoute) :=
  offerLayout_poly.comp layout_poly

theorem attempt_poly : ComputableInPolyTime attempt C (encOption encRoute) := by
  let names := CNF.computableInPolyTime_distinctVars N
  let context := encPair C N
  let data := fst context N
  let w := snd context N
  have inside := findSome_poly (offer := fun (p : CNF Nat × Nat) w => offer (p.1,p.2,w))
    (names.comp (fst C N)) (offer_poly.comp (data.fst'.prod (data.snd'.prod w)))
  exact findSome_poly (offer := fun (f : CNF Nat) v => f.distinctVars.findSome? fun w => offer (f,v,w))
    names inside

#print axioms layout_poly
#print axioms scheduled_poly
#print axioms requests_poly
#print axioms answers_poly
#print axioms reach_poly
#print axioms offer_poly
#print axioms attempt_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.PairCut
