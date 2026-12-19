import ResidualCommonBoundaryForcedDirectoryHardness
import ResidualSeedDomainImplicationCoverNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketCachedChecks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover
  (falsifiable falsifiable_exact falsifiable_poly)
open PacketSharing (Packet Input Binary fits Independent)
open PacketOrientation (orient indices lookup forbid)

def context (b : CNF Nat) (g h : Packet) : CNF Nat := b ++ g.2 ++ h.1

def scan (o : GuardImplicationTable.Oracle) (left right : CNF Nat) : Bool :=
  left.any fun l => right.any fun r => falsifiable o (l ++ r)

def bad (b : CNF Nat) (g h : Packet) : Bool :=
  if g.1.isEmpty || h.2.isEmpty then false else
    let table := GuardImplicationTable.build (context b g h)
    scan table g.1 h.2

private theorem context_binary {b : CNF Nat} {g h : Packet}
    (hb : Binary b) (hg : Binary g.2) (hh : Binary h.1) : Binary (context b g h) := by
  intro r used
  rcases List.mem_append.mp used with front | last
  · exact (List.mem_append.mp front).elim (hb r) (hg r)
  · exact hh r last

private theorem falsifying_pair {f : CNF Nat} (width : Binary f) (l r : Clause Nat) :
    falsifiable (GuardImplicationTable.build f) (l ++ r) = true ↔
      ∃ a, f.eval a = true ∧ l.eval a = false ∧ r.eval a = false := by
  rw [falsifiable_exact width]
  simp only [Clause.eval,List.any_append,Bool.or_eq_false_iff]

theorem pins_per_trial {l r : Clause Nat} (smallL : l.length ≤ 2) (smallR : r.length ≤ 2) :
    ((l ++ r).map Std.Sat.Literal.negate).length ≤ 4 := by
  simp only [List.length_map,List.length_append]
  omega

/-- Every choice of two rejected rows uses the same binary context. -/
theorem scan_exact {b : CNF Nat} {g h : Packet}
    (hb : Binary b) (hg : Binary g.2) (hh : Binary h.1) :
    scan (GuardImplicationTable.build (context b g h)) g.1 h.2 = true ↔
      ∃ a, PacketSharing.Disagreement b g h a := by
  have small := context_binary hb hg hh
  simp only [scan,List.any_eq_true,falsifying_pair small]
  constructor
  · rintro ⟨l,hl,r,hr,a,model,lf,rf⟩
    simp only [context,CNF.eval_append,Bool.and_eq_true] at model
    exact ⟨a,model.1.1,model.1.2,model.2,
      fun on => Bool.false_ne_true (lf.symm.trans ((CNF.eval_eq_true_iff ..).mp on l hl)),
      fun on => Bool.false_ne_true (rf.symm.trans ((CNF.eval_eq_true_iff ..).mp on r hr))⟩
  · rintro ⟨a,bOn,gOn,hOn,gOff,hOff⟩
    have failed (f : CNF Nat) (off : f.eval a ≠ true) : ∃ r ∈ f, r.eval a = false := by
      classical
      by_contra empty
      exact off ((CNF.eval_eq_true_iff ..).mpr (fun r hr => by
        cases check : r.eval a
        · exact False.elim (empty ⟨r,hr,check⟩)
        · rfl))
    obtain ⟨l,hl,lf⟩ := failed g.1 gOff
    obtain ⟨r,hr,rf⟩ := failed h.2 hOff
    have model : (context b g h).eval a = true := by
      simpa only [context,CNF.eval_append,Bool.and_eq_true] using ⟨⟨bOn,gOn⟩,hOn⟩
    exact ⟨l,hl,r,hr,a,model,lf,rf⟩

theorem bad_eq {b : CNF Nat} {g h : Packet}
    (hb : Binary b) (hg : Binary g.2) (hh : Binary h.1) :
    bad b g h = PacketSharing.bad b g h := by
  unfold bad
  split
  · rename_i empty
    rw [Bool.or_eq_true] at empty
    rcases empty with a | a
    · rw [List.isEmpty_iff] at a
      simp [PacketSharing.bad,a]
    · rw [List.isEmpty_iff] at a
      simp [PacketSharing.bad,a]
  · exact Bool.eq_iff_iff.mpr ((scan_exact hb hg hh).trans (PacketSharing.bad_iff hb hg hh).symm)

private theorem binary_at {p : Input} (small : fits p = true) {i : Nat} (hi : i ∈ indices p) (bit : Bool) :
    Binary (orient (lookup p i) bit).1 ∧ Binary (orient (lookup p i) bit).2 := by
  have h : i < p.2.length := List.mem_range.mp hi
  have there : lookup p i ∈ p.2 := by
    simp [lookup,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  have both := ((PacketSharing.fits_iff ..).mp small).2 _ there
  cases bit
  · exact both
  · exact both.symm

def entry (p : Input) (i j : Nat) (a b : Bool) : CNF Nat :=
  if bad p.1 (orient (lookup p i) a) (orient (lookup p j) b) then [forbid i j a b] else []

private def flags : List Bool := [false,true]

def edge (p : Input) (i j : Nat) : CNF Nat :=
  flags.flatMap fun a => flags.flatMap fun b => entry p i j a b

def chart (p : Input) : CNF Nat :=
  (indices p).flatMap fun i => (indices p).flatMap fun j => edge p i j

theorem chart_eq {p : Input} (small : fits p = true) : chart p = PacketOrientation.chart p := by
  apply List.flatMap_congr
  intro i hi
  apply List.flatMap_congr
  intro j hj
  change edge p i j = ((flags).flatMap fun a => flags.flatMap fun b => PacketOrientation.entry p i j a b)
  apply List.flatMap_congr
  intro x _
  apply List.flatMap_congr
  intro y _
  unfold entry PacketOrientation.entry
  rw [bad_eq ((PacketSharing.fits_iff ..).mp small).1 (binary_at small hi x).2 (binary_at small hj y).1]

def holds (ts : Clause Nat) (f : CNF Nat) : Bool :=
  f.eval (fun v => ts.contains (v,true))

def solve (f : CNF Nat) : Bool :=
  if f.all RawPacketEntry.short then
    let ts := TwoSAT.chosenLiterals f
    holds ts f
  else false

theorem solve_eq (f : CNF Nat) : solve f = TwoSAT.solve f := by
  cases seen : f.all RawPacketEntry.short
  · have gate : (f.all fun r => decide (r.length ≤ 2)) = false := seen
    simp [solve,TwoSAT.solve,seen,gate]
  · have gate : (f.all fun r => decide (r.length ≤ 2)) = true := seen
    rw [solve,ite_eq_left seen,TwoSAT.solve,gate,Bool.true_and]
    rfl

def realign (p : Input) (c : CNF Nat) : Input :=
  let ts := TwoSAT.chosenLiterals c
  PacketOrientation.shifted p (fun i => ts.contains (i,true))

theorem realign_eq (p : Input) (c : CNF Nat) :
    realign p c = PacketOrientation.realign p c := rfl

def panelSat (p : Input) : Bool :=
  solve (PacketSharing.panel p false) || solve (PacketSharing.panel p true)

theorem panelSat_eq (p : Input) : panelSat p = PacketSharing.panelSat p := by
  simp [panelSat,PacketSharing.panelSat,solve_eq]

def run (p : Input) : Option Bool :=
  if fits p then
    let c := chart p
    if solve c then some (panelSat (realign p c))
    else if panelSat p then some true else none
  else none

theorem failed_chart_no_fixed_certificate {p : Input}
    (no : TwoSAT.solve (PacketOrientation.chart p) ≠ true) :
    PacketSharing.compatible p = false :=
  Bool.eq_false_iff.mpr (fun yes => no (PacketOrientation.chart_covers_fixed yes))

theorem run_eq (p : Input) : run p = PacketOrientation.run p := by
  by_cases small : fits p = true
  · by_cases hit : TwoSAT.solve (PacketOrientation.chart p) = true
    · simp [run,PacketOrientation.run,small,hit,solve_eq,chart_eq small,realign_eq,panelSat_eq]
    · have failed := failed_chart_no_fixed_certificate hit
      cases panel : PacketSharing.panelSat p <;>
        simp [run,PacketOrientation.run,PacketSharing.run,small,hit,solve_eq,chart_eq small,
          panelSat_eq,failed,panel]
  · simp [run,PacketOrientation.run,small]

theorem run_correct {p : Input} {b : Bool} (out : run p = some b) :
    b = true ↔ ∃ a, Independent p a := by
  rw [run_eq] at out
  exact PacketOrientation.run_correct out

def extract (p : RawPacketEntry.Parts) (c : CNF Nat) : Input :=
  let ts := TwoSAT.chosenLiterals c
  RawPacketEntry.organize p (fun v => ts.contains (v,true))

theorem extract_eq (p : RawPacketEntry.Parts) (c : CNF Nat) : extract p c = RawPacketEntry.extract p c := rfl

def raw (f : CNF Nat) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then
    let p := RawPacketEntry.splitRows f
    let c := RawPacketEntry.chart p
    if solve c then run (extract p c) else none
  else none

theorem raw_eq (f : CNF Nat) : raw f = RawPacketEntry.run f := by
  simp [raw,RawPacketEntry.run,solve_eq,run_eq,extract_eq]

theorem raw_correct {f : CNF Nat} {b : Bool} (out : raw f = some b) :
    b = true ↔ f.Satisfiable := RawPacketEntry.run_correct ((raw_eq f) ▸ out)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev G := encPair C C
private abbrev GS := encList G
private abbrev I := PacketSharing.encInput
private abbrev O := GuardImplicationTable.encOracle
private abbrev D := encPair C (encPair G G)
private abbrev S := encPair O G
private abbrev Sr := encPair S R
private abbrev Srr := encPair Sr R

attribute [local irreducible] ComputableInPolyTime

private theorem context_poly :
    ComputableInPolyTime (fun q : CNF Nat × (Packet × Packet) => context q.1 q.2.1 q.2.2) D C := by
  let args := snd C (encPair G G)
  exact listAppend' (listAppend' (fst C (encPair G G)) args.fst'.snd') args.snd'.fst'

private theorem scan_poly :
    ComputableInPolyTime (fun q : GuardImplicationTable.Oracle × (CNF Nat × CNF Nat) =>
      scan q.1 q.2.1 q.2.2) S B := by
  let ctx := fst Sr R
  let tails := listAppend' ctx.snd' (snd Sr R)
  let probe := falsifiable_poly.comp (ctx.fst'.fst'.prod tails)
  have right := anyWithInput (test := fun (q : (GuardImplicationTable.Oracle × (CNF Nat × CNF Nat)) ×
      Clause Nat) r => falsifiable q.1.1 (q.2 ++ r)) (fst S R).snd'.snd' probe
  exact anyWithInput (snd O G).fst' right

theorem bad_poly :
    ComputableInPolyTime (fun q : CNF Nat × (Packet × Packet) => bad q.1 q.2.1 q.2.2) D B := by
  let args := snd C (encPair G G)
  let l := args.fst'.fst'
  let r := args.snd'.snd'
  let empty := decide_eq' (length_list R) (const (encOut := U) 0)
  have emptyTest : ComputableInPolyTime (fun f : CNF Nat => f.isEmpty) C B :=
    empty.of_enc_eq (fun f => by cases f <;> rfl)
  let table := GuardImplicationTable.build_poly.comp context_poly
  exact (bool_or' (emptyTest.comp l) (emptyTest.comp r)).ite (const false)
    (scan_poly.comp (table.prod (l.prod r)))

private abbrev Q := encPair I U
private abbrev IJ := encPair Q U
private abbrev IJL := encPair IJ B
private abbrev IJLR := encPair IJL B
private abbrev E := encPair I C

private theorem indices_poly : ComputableInPolyTime indices I (encList U) :=
  unary_range' ((length_list G).comp (snd C GS))

private theorem lookup_poly : ComputableInPolyTime (fun q : Input × Nat => lookup q.1 q.2) Q G :=
  listGetDWithInput (fst I U).snd' (snd I U) ([],[])

private theorem orient_poly :
    ComputableInPolyTime (fun q : Packet × Bool => orient q.1 q.2) (encPair G B) G := by
  let original := fst G B
  exact (snd G B).ite (original.snd'.prod original.fst') original

private theorem entry_poly :
    ComputableInPolyTime (fun q : (((Input × Nat) × Nat) × Bool) × Bool =>
      entry q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) IJLR C := by
  let ctx := fst IJL B
  let ij := ctx.fst'
  let q := ij.fst'
  let left := orient_poly.comp ((lookup_poly.comp q).prod ctx.snd')
  let right := orient_poly.comp ((lookup_poly.comp (q.fst'.prod ij.snd')).prod (snd IJL B))
  let blocked := bad_poly.comp (q.fst'.fst'.prod (left.prod right))
  let li := (unary_to_binary.comp q.snd').prod (bool_not.comp ctx.snd')
  let lj := (unary_to_binary.comp ij.snd').prod (bool_not.comp (snd IJL B))
  exact blocked.ite (cons' (cons' li (cons' lj (const []))) (const [])) (const [])

private theorem edge_poly :
    ComputableInPolyTime (fun q : (Input × Nat) × Nat => edge q.1.1 q.1.2 q.2) IJ C := by
  have right := flatMapWithInput (f := fun (q : ((Input × Nat) × Nat) × Bool) r =>
    entry q.1.1.1 q.1.1.2 q.1.2 q.2 r) (const (encOut := encList B) flags) entry_poly
  exact flatMapWithInput (const (encOut := encList B) flags) right

theorem chart_poly : ComputableInPolyTime chart I C := by
  have right := flatMapWithInput (f := fun (q : Input × Nat) j => edge q.1 q.2 j)
    (indices_poly.comp (fst I U)) edge_poly
  exact flatMapWithInput indices_poly right

private theorem holds_poly :
    ComputableInPolyTime (fun q : Clause Nat × CNF Nat => holds q.1 q.2) (encPair R C) B := by
  let T := encPair R C
  let Row := encPair T R
  let ctx := fst Row L
  let literal := snd Row L
  let fact := contains ctx.fst'.fst' (literal.fst'.prod (const (encOut := B) true))
  let test := beq fact literal.snd'
  have checkRow := anyWithInput (test := fun (q : (Clause Nat × CNF Nat) × Clause Nat) l =>
    (q.1.1.contains (l.1,true)) == l.2) (snd T R) test
  exact allWithInput (snd R C) checkRow

theorem solve_poly : ComputableInPolyTime solve C B :=
  (computableInPolyTime_all_length_le 2).ite
    (holds_poly.comp (TwoSAT.computableInPolyTime_chosenLiterals.prod id')) (const false)

theorem realign_poly :
    ComputableInPolyTime (fun q : Input × CNF Nat => realign q.1 q.2) E I := by
  let T := encPair I R
  let data := fst T U
  let idx := snd T U
  let g := lookup_poly.comp (data.fst'.prod idx)
  let sign := contains data.snd' ((unary_to_binary.comp idx).prod (const (encOut := B) true))
  let step := orient_poly.comp (g.prod sign)
  have packets := mapWithInput (f := fun (q : Input × Clause Nat) i =>
    orient (lookup q.1 i) (q.2.contains (i,true))) (indices_poly.comp (fst I R)) step
  exact ((fst I R).fst'.prod packets).comp
    ((fst I C).prod (TwoSAT.computableInPolyTime_chosenLiterals.comp (snd I C)))

private theorem panel_poly (bit : Bool) :
    ComputableInPolyTime (fun p => PacketSharing.panel p bit) I C := by
  cases bit
  · exact listAppend' (fst C GS) (((flatten R).comp (map (fst C C))).comp (snd C GS))
  · exact listAppend' (fst C GS) (((flatten R).comp (map (snd C C))).comp (snd C GS))

private theorem panelSat_poly : ComputableInPolyTime panelSat I B :=
  bool_or' (solve_poly.comp (panel_poly false)) (solve_poly.comp (panel_poly true))

private theorem fits_poly : ComputableInPolyTime fits I B := by
  let thin := computableInPolyTime_all_length_le 2
  let ok := bool_and' (thin.comp (fst C C)) (thin.comp (snd C C))
  exact bool_and' (thin.comp (fst C GS)) (allWithInput (snd C GS) (ok.comp (snd I G)))

set_option maxHeartbeats 1500000 in
theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  let someB := optionSome B
  let data := id'.prod chart_poly
  let good := solve_poly.comp (snd I C)
  let shared := someB.comp (panelSat_poly.comp realign_poly)
  have fallback : ComputableInPolyTime (fun p : Input =>
      if panelSat p then some true else none) I (encOption B) :=
    panelSat_poly.ite (const (some true)) (const none)
  exact fits_poly.ite ((good.ite shared (fallback.comp (fst I C))).comp data) (const none)

theorem raw_poly : ComputableInPolyTime raw C (encOption B) := by
  let P := encPair C C
  let short : ComputableInPolyTime RawPacketEntry.short R B := unary_le' (length_list L) (const 2)
  have split : ComputableInPolyTime RawPacketEntry.splitRows C P :=
    (filter short).prod (filter (bool_not.comp short))
  have emit : ComputableInPolyTime (fun p : RawPacketEntry.Parts × CNF Nat => extract p.1 p.2)
      (encPair P C) I := RawPacketEntry.extract_poly.of_enc_eq (fun q => by rw [extract_eq])
  have gate : ComputableInPolyTime (fun p : RawPacketEntry.Parts × CNF Nat =>
      if solve p.2 then run (extract p.1 p.2) else none) (encPair P C) (encOption B) :=
    (solve_poly.comp (snd P C)).ite (run_poly.comp emit) (const none)
  exact (computableInPolyTime_all_length_le 3).ite
    (gate.comp ((id'.prod RawPacketEntry.chart_poly).comp split)) (const none)

private def oneSource : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def fiveSource : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,false),(2,false)],
   [(0,false),(1,true),(2,true)],[(0,false),(1,false),(2,true)],
   [(3,true),(4,true),(5,true)]]

theorem larger_control_sat : (ForcedDirectoryHardness.compile fiveSource).Satisfiable :=
  ForcedDirectoryHardness.five_control_forced_sat.2

#eval (raw (ForcedDirectoryHardness.compile oneSource), raw (ForcedDirectoryHardness.compile fiveSource))

#print axioms pins_per_trial
#print axioms scan_exact
#print axioms bad_eq
#print axioms chart_eq
#print axioms solve_eq
#print axioms failed_chart_no_fixed_certificate
#print axioms run_eq
#print axioms raw_eq
#print axioms raw_correct
#print axioms bad_poly
#print axioms chart_poly
#print axioms solve_poly
#print axioms run_poly
#print axioms raw_poly
#print axioms larger_control_sat

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.PacketCachedChecks
