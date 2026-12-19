import ResidualWideRelativeReportElimination

namespace CanonicalResidual.WideRelativeCompletion.ReportElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open SameScopeTrim (Names)
open Entry.Exterior (Batch Report collect collect_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle precedes_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ps := encList Ns
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Rs := encList R
private abbrev E := encPair L N
private abbrev Es := encList E
private abbrev OE := encOption E
private abbrev OEList := encOption Es
private abbrev SE := encPair L L
private abbrev SEs := encList SE
private abbrev OSE := encOption SE
private abbrev Rep := encPair Ns (encPair Rs Rs)
private abbrev Reps := encList Rep
private abbrev C := encCNF
private abbrev OC := encOption C
private abbrev T := encPair C Reps
private abbrev O := encOption T
private abbrev I := encOracle
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Answer := encOption B

set_option maxHeartbeats 1700000

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem touches_poly : ComputableInPolyTime (fun q : Names × Clause Nat => touches q.1 q.2)
    (encPair Ns R) B := by
  let Q := encPair Ns R
  exact anyWithInput (test := fun (q : Names × Clause Nat) (l : Literal Nat) => q.1.contains l.1)
    (snd Ns R) (contains (fst Q L).fst' (snd Q L).fst')

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem leaves_poly : ComputableInPolyTime (fun q : Names × Clause Nat => leaves q.1 q.2)
    (encPair Ns R) B := by
  let Q := encPair Ns R
  exact anyWithInput (test := fun (q : Names × Clause Nat) (l : Literal Nat) => !q.1.contains l.1)
    (snd Ns R) (bool_not.comp (contains (fst Q L).fst' (snd Q L).fst'))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem outside_poly : ComputableInPolyTime (fun q : Names × CNF Nat => outside q.1 q.2)
    (encPair Ns C) C := by
  let Q := encPair Ns C
  let args := (fst Q R).fst'.prod (snd Q R)
  exact filterWithInput (test := fun (q : Names × CNF Nat) c => !(touches q.1 c))
    (snd Ns C) (bool_not.comp (touches_poly.comp args))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem directed_poly : ComputableInPolyTime (fun q : Names × Clause Nat => directed q.1 q.2)
    (encPair Ns R) OE := by
  let row := snd Ns R
  let get (i : Nat) := listGetDWithInput row (const (encOut := encUnary) i) (0,false)
  let args := (fst Ns R).prod ((get 0).prod (get 1))
  let ns := fst Ns (encPair L L)
  let l := (snd Ns (encPair L L)).fst'
  let r := (snd Ns (encPair L L)).snd'
  let il := contains ns l.fst'
  let ir := contains ns r.fst'
  let left := bool_and' (bool_and' il (bool_not.comp ir)) r.snd'
  let right := bool_and' (bool_and' ir (bool_not.comp il)) l.snd'
  let someL := (optionSome E).comp (l.prod r.fst')
  let someR := (optionSome E).comp (r.prod l.fst')
  let orient := left.ite someL (right.ite someR (const (encOut := OE) none))
  let width := decide_eq' ((length_list L).comp row) (const (encOut := encUnary) 2)
  exact (width.ite (orient.comp args) (const (encOut := OE) none)).of_enc_eq (fun q => by
    rcases q with ⟨ns,_ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩⟩ <;> rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem signed_directed_poly : ComputableInPolyTime (fun q : Names × Clause Nat => signedDirected q.1 q.2)
    (encPair Ns R) OSE := by
  let row := snd Ns R
  let get (i : Nat) := listGetDWithInput row (const (encOut := encUnary) i) (0,false)
  let args := (fst Ns R).prod ((get 0).prod (get 1))
  let ns := fst Ns (encPair L L)
  let l := (snd Ns (encPair L L)).fst'
  let r := (snd Ns (encPair L L)).snd'
  let il := contains ns l.fst'
  let ir := contains ns r.fst'
  let left := bool_and' il (bool_not.comp ir)
  let right := bool_and' ir (bool_not.comp il)
  let someL := (optionSome SE).comp (l.prod r)
  let someR := (optionSome SE).comp (r.prod l)
  let orient := left.ite someL (right.ite someR (const (encOut := OSE) none))
  let width := decide_eq' ((length_list L).comp row) (const (encOut := encUnary) 2)
  exact (width.ite (orient.comp args) (const (encOut := OSE) none)).of_enc_eq (fun q => by
    rcases q with ⟨ns,_ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩⟩ <;> rfl)

private theorem singleton_poly {α : Type} (A : α ↪ List Bool) :
    ComputableInPolyTime (Option.toList (α := α)) (encOption A) (encList A) := by
  let one := cons' (snd (encOption A) A) (const (encOut := encList A) [])
  exact (optionElimWithInput (body := fun (_ : Option α) e => [e]) id'
    (const (encOut := encList A) []) one).of_enc_eq (fun q => by cases q <;> rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem extract_route_poly {α : Type} (A : α ↪ List Bool)
    (route : Names → Clause Nat → Option α)
    (machine : ComputableInPolyTime (fun q : Names × Clause Nat => route q.1 q.2) (encPair Ns R) (encOption A)) :
    ComputableInPolyTime (fun q : Names × CNF Nat =>
      let cross := q.2.filter fun c => touches q.1 c && leaves q.1 c
      let opts := cross.map (route q.1)
      if opts.all Option.isSome then some (opts.filterMap id) else none) (encPair Ns C) (encOption (encList A)) := by
  let Q := encPair Ns C
  let AO := encOption A
  let AOs := encList AO
  let As := encList A
  let args := (fst Q R).fst'.prod (snd Q R)
  let touchesSome := touches_poly.comp args
  let touchesOther := leaves_poly.comp args
  let routed := filterWithInput (test := fun (q : Names × CNF Nat) r => touches q.1 r && leaves q.1 r)
    (snd Ns C) (bool_and' touchesSome touchesOther)
  let offers := mapWithInput (f := fun (q : Names × CNF Nat) r => route q.1 r)
    routed (machine.comp args)
  let item := snd AOs AO
  let key := allWithInput (test := fun (_ : List (Option α)) e => e.isSome) id' (optionIsSome item)
  have pack : ComputableInPolyTime (fun rs : List (Option α) => rs.filterMap id) AOs As :=
    (flatMapWithInput (f := fun (_ : List (Option α)) e => e.toList)
      (id' (encIn := AOs)) ((singleton_poly A).comp item)).of_enc_eq
        (fun _ => by rw [List.filterMap_eq_flatMap_toList]; rfl)
  exact (key.ite ((optionSome As).comp pack) (const (encOut := encOption As) none)).comp offers

theorem extract_poly : ComputableInPolyTime (fun q : Names × CNF Nat => extract q.1 q.2)
    (encPair Ns C) OEList :=
  extract_route_poly E directed directed_poly

theorem signed_extract_poly : ComputableInPolyTime (fun q : Names × CNF Nat => signedExtract q.1 q.2)
    (encPair Ns C) (encOption SEs) :=
  extract_route_poly SE signedDirected signed_directed_poly

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem packet_route_poly {α : Type} (A : α ↪ List Bool) :
    ComputableInPolyTime (fun q : List (Literal Nat × α) × Clause Nat =>
      (q.1.filter fun e => !q.2.contains e.1).map Prod.snd)
      (encPair (encList (encPair L A)) R) (encList A) := by
  let edgeEnc := encPair L A
  let es := encList edgeEnc
  let Q := encPair es R
  let edge := snd Q edgeEnc
  let has := contains (fst Q edgeEnc).snd' edge.fst'
  let kept := filterWithInput (test := fun (q : List (Literal Nat × α) × Clause Nat) e => !q.2.contains e.1)
    (fst es R) (bool_not.comp has)
  exact (map (snd L A)).comp kept

theorem packet_poly : ComputableInPolyTime (fun q : List Edge × Clause Nat => packet q.1 q.2)
    (encPair Es R) Ns := packet_route_poly N

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem packets_poly : ComputableInPolyTime (fun q : List Edge × Report => packets q.1 q.2)
    (encPair Es Rep) Ps := by
  let Q := encPair Es Rep
  exact mapWithInput (f := fun (q : List Edge × Report) p => packet q.1 p)
    (snd Es Rep).snd'.snd' (packet_poly.comp ((fst Q R).fst'.prod (snd Q R)))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem signed_packets_poly : ComputableInPolyTime (fun q : List SignedEdge × Report => signedPackets q.1 q.2)
    (encPair SEs Rep) Rs := by
  let Q := encPair SEs Rep
  exact mapWithInput (f := fun (q : List SignedEdge × Report) p => signedPacket q.1 p)
    (snd SEs Rep).snd'.snd' ((packet_route_poly L).comp ((fst Q R).fst'.prod (snd Q R)))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem others_poly : ComputableInPolyTime (fun q : Batch × Report => others q.1 q.2)
    (encPair T Rep) Reps := by
  let Q := encPair T Rep
  let keep := bool_not.comp (beq (snd Q Rep) (fst Q Rep).snd')
  exact filterWithInput (test := fun (q : Batch × Report) t => t != q.2) (fst T Rep).snd' keep

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem separated_poly : ComputableInPolyTime (fun q : Batch × Report => separated q.1 q.2)
    (encPair T Rep) B := by
  let Q := encPair T Rep
  let P := encPair Q Rep
  let input := fst P N
  let check := bool_not.comp (contains input.fst'.snd'.fst' (snd P N))
  let apart := allWithInput (test := fun (q : (Batch × Report) × Report) v => !q.1.2.1.contains v)
    (snd Q Rep).fst' check
  exact allWithInput (test := fun (q : Batch × Report) t => t.1.all fun v => !q.2.1.contains v)
    others_poly apart

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem check_poly :
    ComputableInPolyTime (fun q : Oracle × Clause Nat => ProjectedPins.Shared.check q.1 q.2)
      (encPair I R) B := by
  let S := encPair I L
  let A := encPair S R
  let head := (fst A L).fst'
  let right := snd A L
  let flip := right.fst'.prod (bool_not.comp right.snd')
  let check := bool_not.comp (precedes_poly.comp (head.fst'.prod (head.snd'.prod flip)))
  let perHead := allWithInput
    (test := fun (q : (Oracle × Literal Nat) × Clause Nat) r =>
      ProjectedPins.Shared.compatible q.1.1 q.1.2 r) (snd S R) check
  let Q := encPair I R
  let info := fst Q L
  let all := allWithInput
    (test := fun (q : Oracle × Clause Nat) l => q.2.all (ProjectedPins.Shared.compatible q.1 l))
    (snd I R) (perHead.comp ((info.fst'.prod (snd Q L)).prod info.snd'))
  exact bool_and' (bool_not.comp (fst I R).fst') all

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem trim_poly : ComputableInPolyTime (fun q : Oracle × Report => trim q.1 q.2)
    (encPair I Rep) Rep := by
  let Q := encPair I Rep
  let r := snd I Rep
  let query := (fst Q R).fst'.prod (snd Q R)
  let live := filterWithInput
    (test := fun (q : Oracle × Report) p => ProjectedPins.Shared.check q.1 p)
    r.snd'.fst' (check_poly.comp query)
  let F := encPair Rep Rs
  let keep := filterWithInput (test := fun (q : Report × List (Clause Nat)) p => q.2.contains p)
    (fst Rep Rs).snd'.snd' (contains (fst F R).snd' (snd F R))
  let pos := keep.comp (r.prod live)
  exact r.fst'.prod (live.prod pos)

attribute [local irreducible] ComputableInPolyTime encPair encList outside trim others GuardImplicationTable.build in
theorem finish_poly :
    ComputableInPolyTime (fun q : (Batch × Report) × CNF Nat => finish q.1.1 q.1.2 q.2)
      (encPair (encPair T Rep) C) T := by
  let Q := encPair T Rep
  let P := encPair Q C
  let input := fst Q C
  let outer : ComputableInPolyTime (fun q : (Batch × Report) × CNF Nat =>
      outside q.1.2.1 q.1.1.1) P C :=
    outside_poly.comp (input.snd'.fst'.prod input.fst'.fst')
  let base : ComputableInPolyTime (fun q : (Batch × Report) × CNF Nat =>
      outside q.1.2.1 q.1.1.1 ++ q.2) P C := listAppend' outer (snd Q C)
  let F := encPair I Reps
  let args : ComputableInPolyTime (fun q : (Batch × Report) × CNF Nat =>
      (GuardImplicationTable.build (outside q.1.2.1 q.1.1.1 ++ q.2),others q.1.1 q.1.2)) P F :=
    (GuardImplicationTable.build_poly.comp base).prod (others_poly.comp input)
  let step := trim_poly.comp ((fst F Rep).fst'.prod (snd F Rep))
  let new := mapWithInput (f := fun (q : Oracle × List Report) r => trim q.1 r) (snd I Reps) step
  exact base.prod (new.comp args)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem eliminate_poly : ComputableInPolyTime (fun q : Batch × Report => eliminate q.1 q.2)
    (encPair T Rep) O := by
  let Q := encPair T Rep
  let X := encPair Q Es
  let base := (fst T Rep).fst'
  let reduce := extract_poly.comp ((snd T Rep).fst'.prod base)
  let ps := packets_poly.comp ((snd Q Es).prod (fst Q Es).snd')
  let compiled := PositiveBoundary.compile_poly.comp ps
  let received := (optionSome T).comp (finish_poly.comp
    ((fst X C).fst'.prod (snd X C)))
  have withEdges : ComputableInPolyTime (fun q : (Batch × Report) × List Edge =>
      (PositiveBoundary.compile (packets q.2 q.1.2)).map (finish q.1.1 q.1.2)) X O :=
    (optionElimWithInput (body := fun (q : (Batch × Report) × List Edge) g => some (finish q.1.1 q.1.2 g))
      compiled (const (encOut := O) none) received).of_enc_eq
      (fun q => by simp only [Function.comp_apply]; cases PositiveBoundary.compile (packets q.2 q.1.2) <;> rfl)
  let compile := optionElimWithInput
    (body := fun (q : Batch × Report) es =>
      (PositiveBoundary.compile (packets es q.2)).map (finish q.1 q.2))
    reduce (const (encOut := O) none) withEdges
  exact (separated_poly.ite compile (const (encOut := O) none)).of_enc_eq (fun q => by
    simp only [eliminate,Function.comp_apply]
    cases separated q.1 q.2 <;> cases extract q.2.1 q.1.1 <;> rfl)

theorem decide_rebased_poly (rankCap : Nat) : ComputableInPolyTime (decideRebased rankCap) T Answer :=
  BinaryTorsoPath.Mixed.orElse_poly (SharedPivot.decide_poly rankCap) (PairCut.decide_poly rankCap)

theorem try_report_poly (rankCap : Nat) :
    ComputableInPolyTime (fun q : Batch × Report => tryReport rankCap q.1 q.2) (encPair T Rep) Answer :=
  (optionElimWithInput (body := fun (_ : Batch × Report) out => decideRebased rankCap out)
    eliminate_poly (const (encOut := Answer) none)
    ((decide_rebased_poly rankCap).comp (snd (encPair T Rep) T))).of_enc_eq
    (fun q => by unfold tryReport; cases eliminate q.1 q.2 <;> rfl)

theorem scan_poly (rankCap : Nat) : ComputableInPolyTime (scan rankCap) T Answer :=
  findSome_poly (snd C Reps) (try_report_poly rankCap)

theorem decide_poly (rankCap : Nat) : ComputableInPolyTime (decide rankCap) T Answer :=
  BinaryTorsoPath.Mixed.orElse_poly (scan_poly rankCap) (PairCut.decide_poly rankCap)

theorem attempt_poly (rankCap phaseCap : Nat) : ComputableInPolyTime (attempt rankCap phaseCap) M Answer :=
  (optionElimWithInput (body := fun (_ : State) b => decide rankCap b)
    (collect_poly rankCap phaseCap) (const (encOut := Answer) none)
    ((decide_poly rankCap).comp (snd M T))).of_enc_eq
    (fun s => by unfold attempt; cases collect rankCap phaseCap s <;> rfl)

end CanonicalResidual.WideRelativeCompletion.ReportElimination
