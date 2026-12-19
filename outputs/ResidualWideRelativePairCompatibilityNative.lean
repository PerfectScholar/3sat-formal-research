import ResidualWideRelativePairCompatibility

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CompatibilityClosure (Domain Domains)
open Entry.Exterior (Batch Report)
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared
  renaming check -> checkPins

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev D := encList R
private abbrev Ds := encList D
private abbrev V := encPair N D
private abbrev Vs := encList V
private abbrev E := encPair N R
private abbrev Es := encList E
private abbrev P := encPair E E
private abbrev Ps := encList P
private abbrev S := encPair Vs Ps
private abbrev OS := encOption S
private abbrev State := encPair B S
private abbrev Answer := encOption B
private abbrev I := encOracle
private abbrev Q := encPair I Ds
private abbrev C := encCNF
private abbrev Rep := encPair Ns (encPair D D)
private abbrev BatchEnc := encPair C (encList Rep)

set_option maxHeartbeats 1900000

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem allowed_poly : ComputableInPolyTime (fun q : Board × Pair => allowed q.1 q.2.1 q.2.2)
    (encPair S P) B := by
  let data := (fst S P).snd'
  let both := snd S P
  exact bool_and' (contains data both) (contains data (both.snd'.prod both.fst'))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem live_rows_poly : ComputableInPolyTime (fun q : Board × Vertex => liveRows q.1 q.2)
    (encPair S V) D := by
  let W := encPair S V
  let input := fst W R
  let row := input.snd'.fst'.prod (snd W R)
  exact filterWithInput (test := fun (q : Board × Vertex) p => allowed q.1 (q.2.1,p) (q.2.1,p))
    (snd S V).snd' (allowed_poly.comp (input.fst'.prod (row.prod row)))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem others_poly : ComputableInPolyTime (fun q : Board × Vertex => others q.1 q.2)
    (encPair S V) Vs := by
  let W := encPair S V
  let input := fst W V
  let differs := bool_not.comp (beq (snd W V).fst' input.snd'.fst')
  exact filterWithInput (test := fun (q : Board × Vertex) (v : Vertex) => v.1 != q.2.1)
    (fst S V).fst' differs

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem interacts_poly : ComputableInPolyTime (fun q : Board × Vertex × Vertex => interacts q.1 q.2.1 q.2.2)
    (encPair S (encPair V V)) B := by
  let X := encPair S (encPair V V)
  let Y := encPair X R
  let both := (fst Y R).fst'
  let left := both.snd'.fst'.fst'.prod (fst Y R).snd'
  let right := both.snd'.snd'.fst'.prod (snd Y R)
  let test := bool_not.comp (allowed_poly.comp (both.fst'.prod (left.prod right)))
  let info := fst X R
  let rightRows := live_rows_poly.comp (info.fst'.prod info.snd'.snd')
  let accepts := anyWithInput (test := fun (q : (Board × Vertex × Vertex) × Clause Nat) p =>
    !(allowed q.1.1 (q.1.2.1.1,q.2) (q.1.2.2.1,p))) rightRows test
  let leftRows := live_rows_poly.comp ((fst S (encPair V V)).prod (snd S (encPair V V)).fst')
  exact anyWithInput (test := fun (q : Board × Vertex × Vertex) p =>
    (liveRows q.1 q.2.2).any (fun r => !(allowed q.1 (q.2.1.1,p) (q.2.2.1,r)))) leftRows accepts

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem neighbors_poly : ComputableInPolyTime (fun q : Board × Vertex => neighbors q.1 q.2)
    (encPair S V) Vs := by
  let src := fst (encPair S V) V
  let arg := src.fst'.prod (src.snd'.prod (snd (encPair S V) V))
  exact filterWithInput (test := fun (q : Board × Vertex) w => interacts q.1 q.2 w)
    others_poly (interacts_poly.comp arg)

theorem eligible_poly : ComputableInPolyTime (fun q : Board × Vertex => eligible q.1 q.2) (encPair S V) B :=
  unary_le' ((length_list V).comp neighbors_poly) (const (encOut := encUnary) 2)

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem covered_poly : ComputableInPolyTime (fun q : List Nat × Pair => covered q.1 q.2.1 q.2.2)
    (encPair Ns P) B := by
  let src := (fst (encPair Ns P) N).snd'
  let key := snd (encPair Ns P) N
  exact allWithInput (test := fun (q : List Nat × Pair) v => v == q.2.1.1 || v == q.2.2.1)
    (fst Ns P) (bool_or' (beq key src.fst'.fst') (beq key src.snd'.fst'))

private abbrev Inputs := encPair (encPair S V) (encPair Ns P)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem through_poly : ComputableInPolyTime (fun q : (Board × Vertex) × List Nat × Pair =>
    through q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2) Inputs B := by
  let input := fst Inputs R
  let vs := input.fst'
  let live := live_rows_poly.comp (fst (encPair S V) (encPair Ns P))
  let chosen := vs.snd'.fst'.prod (snd Inputs R)
  let near := input.snd'.fst'
  let left := input.snd'.snd'.fst'
  let right := input.snd'.snd'.snd'
  let testL := allowed_poly.comp (vs.fst'.prod (chosen.prod left))
  let testR := allowed_poly.comp (vs.fst'.prod (chosen.prod right))
  let bypassL := bool_not.comp (contains near left.fst')
  let bypassR := bool_not.comp (contains near right.fst')
  exact anyWithInput (test := fun (q : (Board × Vertex) × List Nat × Pair) w =>
    (!q.2.1.contains q.2.2.1.1 || allowed q.1.1 (q.1.2.1,w) q.2.2.1) &&
    (!q.2.1.contains q.2.2.2.1 || allowed q.1.1 (q.1.2.1,w) q.2.2.2))
    live (bool_and' (bool_or' bypassL testL) (bool_or' bypassR testR))

private theorem permits_poly : ComputableInPolyTime (fun q : (Board × Vertex) × List Nat × Pair =>
    permits q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2) Inputs B :=
  (covered_poly.comp (snd (encPair S V) (encPair Ns P))).ite through_poly (const (encOut := B) true)

attribute [local irreducible] ComputableInPolyTime encPair encList neighbors permits in
theorem retire_poly : ComputableInPolyTime (fun q : Board × Vertex => retire q.1 q.2)
    (encPair S V) S := by
  let X := encPair S V
  let Y := encPair X Ns
  let near := (map (fst N D)).comp neighbors_poly
  let src := fst Y P
  let keep := permits_poly.comp (src.fst'.prod (src.snd'.prod (snd Y P)))
  let pairs := filterWithInput (test := fun (q : (Board × Vertex) × List Nat) (pq : Pair) =>
    permits q.1.1 q.1.2 q.2 pq.1 pq.2) (fst X Ns).fst'.snd' keep
  exact others_poly.prod (pairs.comp (id'.prod near))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem dead_poly : ComputableInPolyTime dead S B := by
  have empty : ComputableInPolyTime (List.isEmpty : Domain → Bool) D B := by fun_prop
  exact anyWithInput (test := fun (s : Board) v => (liveRows s v).isEmpty) (fst Vs Ps)
    (empty.comp live_rows_poly)

attribute [local irreducible] ComputableInPolyTime encPair encList retire eligible in
theorem step_poly : ComputableInPolyTime step S OS := by
  let selected := findWithInput (test := fun (s : Board) v => eligible s v) (fst Vs Ps) eligible_poly
  let next := optionMapWithInput (f := fun (s : Board) v => retire s v) selected retire_poly
  exact dead_poly.ite (const (encOut := OS) none) next

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem tickWith_poly {next : Board → Option Board} (nextTime : ComputableInPolyTime next S OS) :
    ComputableInPolyTime (tickWith next) State State := by
  let carried := snd B S
  let halt := (const (encOut := B) true).prod carried
  let advance := (const (encOut := B) false).prod (snd State S)
  let follow := optionElimWithInput (body := fun (_ : Loop) s => (false,s))
    (nextTime.comp carried) halt advance
  exact ((fst B S).ite id' follow).of_enc_eq (fun s => by
    simp only [tickWith,Function.comp_apply]
    cases a : s.1 <;> cases h : next s.2 <;> rfl)

theorem tick_poly : ComputableInPolyTime tick State State := tickWith_poly step_poly

private theorem traceWith_bits {next : Board → Option Board}
    (shrinks : ∀ {s out : Board},next s = some out → out.1.Sublist s.1 ∧ out.2.Sublist s.2)
    (s : Board) (n : Nat) :
    (State ((tickWith next)^[n] (false,s))).length ≤ 3 + (S s).length := by
  induction n with
  | zero =>
    simp only [State,Function.iterate_zero,id_eq,length_encPair,encBool_apply,List.length_singleton]
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply le_trans _ ih
    let prev := (tickWith next)^[n] (false,s)
    have a : (Vs (tickWith next prev).2.1).length ≤ (Vs prev.2.1).length :=
      length_encList_sublist V (tickWith_sublist shrinks prev).1
    have b : (Ps (tickWith next prev).2.2).length ≤ (Ps prev.2.2).length :=
      length_encList_sublist P (tickWith_sublist shrinks prev).2
    change (State (tickWith next prev)).length ≤ (State prev).length
    simp only [State,S,length_encPair,encBool_apply,List.length_singleton]
    omega

theorem closeWith_poly {next : Board → Option Board}
    (nextTime : ComputableInPolyTime next S OS)
    (shrinks : ∀ {s out : Board},next s = some out → out.1.Sublist s.1 ∧ out.2.Sublist s.2) :
    ComputableInPolyTime (closeWith next) S S := by
  let count := unary_add' ((length_list V).comp (fst Vs Ps)) (const (encOut := encUnary) 1)
  let start := (const (encIn := S) (encOut := B) false).prod (id' (encIn := S))
  have bound : PolyBounded (fun s => (S s).length) (fun s => 3 + (S s).length) :=
    (PolyBounded.const 3).add PolyBounded.self
  exact (iterate count start (tickWith_poly nextTime) bound (fun s n _ => traceWith_bits shrinks s n)).snd'

theorem close_poly : ComputableInPolyTime close S S := closeWith_poly step_poly step_sublist

theorem inspect_poly : ComputableInPolyTime inspect S Answer := by
  have empty : ComputableInPolyTime (List.isEmpty : List Vertex → Bool) Vs B := by fun_prop
  exact dead_poly.ite (const (encOut := Answer) (some false))
    ((empty.comp (fst Vs Ps)).ite (const (encOut := Answer) (some true)) (const (encOut := Answer) none))

theorem vertices_poly : ComputableInPolyTime vertices Ds Vs := by
  let item := (unary_to_binary.comp (snd D encUnary)).prod (fst D encUnary)
  exact (map item).comp (zipIdx D)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem endpoints_poly : ComputableInPolyTime endpoints Vs Es := by
  let input := snd Vs V
  let item := ((fst V R).fst'.prod (snd V R))
  let block := mapWithInput (f := fun (v : Vertex) p => (v.1,p)) (snd N D) item
  exact flatMapWithInput (f := fun (_ : List Vertex) v => v.2.map (v.1,·)) id' (block.comp input)

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem catalog_poly :
    ComputableInPolyTime (fun q : Oracle × List Endpoint =>
      q.2.flatMap fun p => (q.2.filter fun e => checkPins q.1 (p.2 ++ e.2)).map (p,·))
      (encPair I Es) Ps := by
  let X := encPair I Es
  let Y := encPair X E
  let inPair := fst Y E
  let units := listAppend' inPair.snd'.snd' (snd Y E).snd'
  let check := ReportElimination.check_poly.comp (inPair.fst'.fst'.prod units)
  let keep := filterWithInput (test := fun (q : (Oracle × List Endpoint) × Endpoint) (e : Endpoint) =>
    checkPins q.1.1 (q.2.2 ++ e.2)) (fst X E).snd' check
  let row := mapWithInput (f := fun (q : (Oracle × List Endpoint) × Endpoint) e => (q.2,e))
    keep ((fst Y E).snd'.prod (snd Y E))
  exact flatMapWithInput (f := fun (q : Oracle × List Endpoint) p =>
    (q.2.filter fun e => checkPins q.1 (p.2 ++ e.2)).map (p,·)) (snd I Es) row

attribute [local irreducible] ComputableInPolyTime encPair encList vertices endpoints in
theorem prepare_poly : ComputableInPolyTime (fun q : Oracle × Domains => prepare q.1 q.2) Q S := by
  let list : ComputableInPolyTime (fun q : Oracle × Domains => vertices q.2) Q Vs :=
    vertices_poly.comp (snd I Ds)
  let es : ComputableInPolyTime (fun q : Oracle × Domains => endpoints (vertices q.2)) Q Es :=
    endpoints_poly.comp list
  exact list.prod (catalog_poly.comp ((fst I Ds).prod es))

theorem decide_domains_poly : ComputableInPolyTime (fun q : Oracle × Domains => decideDomains q.1 q.2) Q Answer := by
  let active := ReportElimination.check_poly.comp ((fst I Ds).prod (const (encOut := R) []))
  exact active.ite (inspect_poly.comp (close_poly.comp prepare_poly)) (const (encOut := Answer) (some false))

theorem decide_poly : ComputableInPolyTime decide BatchEnc Answer := by
  let positives := (map (snd Ns (encPair D D)).snd').comp (snd C (encList Rep))
  let setup := (build_poly.comp (fst C (encList Rep))).prod positives
  let closed := (fst I Ds).prod CompatibilityClosure.close_poly
  let evaluate := BinaryTorsoPath.Mixed.orElse_poly CompatibilityClosure.inspect_poly decide_domains_poly
  exact evaluate.comp (closed.comp setup)

end CanonicalResidual.WideRelativeCompletion.PairCompatibility
