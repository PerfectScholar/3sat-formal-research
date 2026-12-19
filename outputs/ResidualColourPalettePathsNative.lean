import ResidualColourPalettePathsDiscovery

namespace CanonicalResidual.ColourApexFold.PalettePaths

open CrownRecovery (degree)
open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open TerminalPadding.PairBank.Choice

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es
private abbrev Tr := encPair N (encPair N N)
private abbrev S := encPair G (encPair Tr Tr)
private abbrev W := encPair S N
private abbrev I := encPair G V
private abbrev IN := encPair I N
private abbrev O := encOption G

set_option maxHeartbeats 1000000

private theorem slots_poly : ComputableInPolyTime slots Tr V := by
  let p := id' (encIn := Tr)
  exact cons' p.fst' (cons' p.snd'.fst' (cons' p.snd'.snd' (const [])))

private theorem anchor_slots_poly : ComputableInPolyTime (fun p : Setup => slots p.2.1) S V :=
  slots_poly.comp (snd G (encPair Tr Tr)).fst'

private theorem stem_slots_poly : ComputableInPolyTime (fun p : Setup => slots p.2.2) S V :=
  slots_poly.comp (snd G (encPair Tr Tr)).snd'

private theorem links_poly : ComputableInPolyTime links S Es := by
  let p := snd G (encPair Tr Tr)
  let a := p.fst'
  let b := p.snd'
  exact cons' (a.fst'.prod b.fst') (cons' (a.snd'.fst'.prod b.snd'.fst') (cons' (a.snd'.snd'.prod b.snd'.snd') (const [])))

theorem others_poly : ComputableInPolyTime others S V := by
  let p := fst S N
  let u := snd S N
  let a := bool_not.comp (contains (anchor_slots_poly.comp p) u)
  let b := bool_not.comp (contains (stem_slots_poly.comp p) u)
  exact filterWithInput (test := fun (p : Setup) v => !(slots p.2.1).contains v && !(slots p.2.2).contains v)
    ((AutarkyProfile.dedup_poly N).comp (fst G (encPair Tr Tr)).fst') (bool_and' a b)

private theorem near_test_poly : ComputableInPolyTime
    (fun p : ((Graph × List Nat) × Nat) × Nat => adjacent p.1.1.1 p.1.2 p.2) (encPair IN N) B := by
  let p := fst IN N
  exact adjacent_poly.comp (p.fst'.fst'.prod (p.snd'.prod (snd IN N)))

private theorem near_poly : ComputableInPolyTime (fun p : (Graph × List Nat) × Nat => near p.1.1 p.1.2 p.2) IN V :=
  filterWithInput (test := fun (p : (Graph × List Nat) × Nat) v => adjacent p.1.1 p.2 v) (fst I N).snd' near_test_poly

private theorem any_near_poly : ComputableInPolyTime (fun p : (Graph × List Nat) × Nat => p.1.2.any (adjacent p.1.1 p.2)) IN B :=
  anyWithInput (test := fun (p : (Graph × List Nat) × Nat) v => adjacent p.1.1 p.2 v) (fst I N).snd' near_test_poly

private theorem pick_poly : ComputableInPolyTime (fun p : (Graph × List Nat) × Nat => pick p.1.1 p.1.2 p.2) IN N :=
  optionGetDWithInput (findWithInput (test := fun (p : (Graph × List Nat) × Nat) v => adjacent p.1.1 p.2 v)
    (fst I N).snd' near_test_poly) (snd I N)

theorem middles_poly : ComputableInPolyTime middles S V := by
  let i := (fst G (encPair Tr Tr)).prod stem_slots_poly
  exact filterWithInput (test := fun (p : Setup) v => (slots p.2.2).any (adjacent p.1 v)) others_poly
    (any_near_poly.comp ((i.comp (fst S N)).prod (snd S N)))

theorem terminals_poly : ComputableInPolyTime terminals S V :=
  filterWithInput (test := fun (p : Setup) v => !(middles p).contains v) others_poly
    (bool_not.comp (contains (middles_poly.comp (fst S N)) (snd S N)))

private theorem context_pick_poly {ns : Setup → List Nat} (list : ComputableInPolyTime ns S V) :
    ComputableInPolyTime (fun p : Setup × Nat => pick p.1.1 (ns p.1) p.2) W N :=
  pick_poly.comp ((((fst G (encPair Tr Tr)).prod list).comp (fst S N)).prod (snd S N))

private theorem stem_at_poly : ComputableInPolyTime (fun p : Setup × Nat => stemAt p.1 p.2) W N :=
  context_pick_poly stem_slots_poly
private theorem mate_poly : ComputableInPolyTime (fun p : Setup × Nat => mate p.1 p.2) W N :=
  context_pick_poly middles_poly
private theorem terminal_poly : ComputableInPolyTime (fun p : Setup × Nat => terminal p.1 p.2) W N :=
  context_pick_poly terminals_poly

private theorem all_pairs_poly {A : Type} {encA : A ↪ List Bool} {items : Setup → List A}
    (itemsPoly : ComputableInPolyTime items S (encList encA)) {check : Setup → A → A → Bool}
    (checkPoly : ComputableInPolyTime (fun q : (Setup × A) × A => check q.1.1 q.1.2 q.2)
      (encPair (encPair S encA) encA) B) :
    ComputableInPolyTime (fun p => (items p).all fun a => (items p).all fun b => check p a b) S B := by
  let row := allWithInput (test := fun (p : Setup × A) b => check p.1 p.2 b)
    (itemsPoly.comp (fst S encA)) checkPoly
  exact allWithInput (test := fun (p : Setup) a => (items p).all fun b => check p a b) itemsPoly row

private theorem clique_poly : ComputableInPolyTime (fun p : Setup => (slots p.2.1).all fun u =>
    (slots p.2.1).all fun v => adjacent p.1 u v == (u != v)) S B := by
  let h := fst W N
  let v := snd W N
  let edge := adjacent_poly.comp (h.fst'.fst'.prod (h.snd'.prod v))
  exact all_pairs_poly anchor_slots_poly (beq edge (bne h.snd' v))

private theorem independent_poly : ComputableInPolyTime (fun p : Setup => (slots p.2.2).all fun u =>
    (slots p.2.2).all fun v => !adjacent p.1 u v) S B := by
  let h := fst W N
  let v := snd W N
  let edge := adjacent_poly.comp (h.fst'.fst'.prod (h.snd'.prod v))
  exact all_pairs_poly stem_slots_poly (bool_not.comp edge)

private theorem paired_poly : ComputableInPolyTime (fun p : Setup => (links p).all fun a =>
    (links p).all fun b => adjacent p.1 a.2 b.1 == (a.1 != b.1)) S B := by
  let h := fst (encPair S E) E
  let b := snd (encPair S E) E
  let edge := adjacent_poly.comp (h.fst'.fst'.prod (h.snd'.snd'.prod b.fst'))
  exact all_pairs_poly links_poly (beq edge (bne h.snd'.fst' b.fst'))

private theorem outside_poly : ComputableInPolyTime (fun p : Setup => (others p).all fun v =>
    (slots p.2.1).all fun a => !adjacent p.1 v a) S B := by
  let h := fst W N
  let a := snd W N
  let edge := adjacent_poly.comp (h.fst'.fst'.prod (h.snd'.prod a))
  let inner := allWithInput (test := fun (p : Setup × Nat) v => !adjacent p.1.1 p.2 v)
    (anchor_slots_poly.comp (fst S N)) (bool_not.comp edge)
  exact allWithInput (test := fun (p : Setup) v => (slots p.2.1).all fun a => !adjacent p.1 v a) others_poly inner

theorem shell_poly : ComputableInPolyTime shellOK S B := by
  let all := listAppend' anchor_slots_poly stem_slots_poly
  let live := allWithInput (test := fun (p : Setup) x => p.1.1.contains x) all
    (contains (fst S N).fst'.fst' (snd S N))
  let count := beq (length_list_binary' ((AutarkyProfile.dedup_poly N).comp all)) (const 6)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' live count) clique_poly) independent_poly) paired_poly) outside_poly

private theorem one_near_poly {ns : Setup → List Nat} (list : ComputableInPolyTime ns S V) :
    ComputableInPolyTime (fun p : Setup × Nat => (near p.1.1 (ns p.1) p.2).length == 1) W B :=
  beq (length_list_binary' (near_poly.comp
    ((((fst G (encPair Tr Tr)).prod list).comp (fst S N)).prod (snd S N)))) (const 1)

private theorem legs_poly : ComputableInPolyTime (fun q : Setup × Nat => legOK q.1 q.2) W B := by
  let s := one_near_poly stem_slots_poly
  let m := one_near_poly middles_poly
  let t := one_near_poly terminals_poly
  let other := stem_at_poly.comp ((fst S N).prod mate_poly)
  exact bool_and' (bool_and' (bool_and' s m) t) (bne stem_at_poly other)

private abbrev KeyInput := encPair S E
private abbrev PairedKeys := encPair KeyInput E

private theorem supplies_poly : ComputableInPolyTime
    (fun p : ((Setup × Edge) × Edge) × Nat => supplies p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair PairedKeys N) B := by
  let p := fst PairedKeys N
  let input := p.fst'.fst'.prod (snd PairedKeys N)
  let mateInput := input.fst'.prod (mate_poly.comp input)
  let t := beq (terminal_poly.comp input) p.fst'.snd'.fst'
  let u := beq (terminal_poly.comp mateInput) p.fst'.snd'.snd'
  let first := beq (stem_at_poly.comp mateInput) p.snd'.fst'
  let second := beq (stem_at_poly.comp input) p.snd'.snd'
  exact bool_and' (bool_and' (bool_and' t u) first) second

private theorem supplied_poly : ComputableInPolyTime (fun p : (Setup × Edge) × Edge =>
    p.2.1 == p.2.2 || (middles p.1.1).any (supplies p.1.1 p.1.2 p.2)) PairedKeys B := by
  let pair := snd KeyInput E
  let known := anyWithInput (test := fun (p : (Setup × Edge) × Edge) w => supplies p.1.1 p.1.2 p.2 w)
    (middles_poly.comp (fst KeyInput E).fst') supplies_poly
  exact bool_or' (beq pair.fst' pair.snd') known

private theorem bank_key_poly : ComputableInPolyTime (fun p : Setup × Edge => (slots p.1.2.2).all fun s =>
    (slots p.1.2.2).all fun t => s == t || (middles p.1).any (supplies p.1 p.2 (s,t))) KeyInput B := by
  let p := fst (encPair KeyInput N) N
  let t := snd (encPair KeyInput N) N
  let list := stem_slots_poly.comp (fst S E)
  let row := allWithInput (test := fun (q : (Setup × Edge) × Nat) t =>
    q.2 == t || (middles q.1.1).any (supplies q.1.1 q.1.2 (q.2,t)))
    (list.comp (fst KeyInput N)) (supplied_poly.comp (p.fst'.prod (p.snd'.prod t)))
  exact allWithInput (test := fun (q : Setup × Edge) s => (slots q.1.2.2).all fun t =>
    s == t || (middles q.1).any (supplies q.1 q.2 (s,t))) list row

theorem bank_poly : ComputableInPolyTime (fun p : Setup × Nat => bankOK p.1 p.2) W B :=
  bank_key_poly.comp ((fst S N).prod (terminal_poly.prod
    (terminal_poly.comp ((fst S N).prod mate_poly))))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem ready_poly : ComputableInPolyTime ready S B :=
  bool_and' (bool_and' shell_poly (allWithInput (test := legOK) middles_poly legs_poly))
    (allWithInput (test := bankOK) middles_poly bank_poly)

private theorem equal_links_poly : ComputableInPolyTime (fun p : Setup => (middles p).map fun v =>
    (terminal p v,terminal p (mate p v),true)) S (encList SignedPairs.encLink) :=
  mapWithInput (f := fun (p : Setup) v => (terminal p v,terminal p (mate p v),true)) middles_poly
    (terminal_poly.prod ((terminal_poly.comp ((fst S N).prod mate_poly)).prod (const true)))

theorem reduced_poly : ComputableInPolyTime reduced S G := by
  let inner := induce_poly.comp ((fst G (encPair Tr Tr)).prod terminals_poly)
  let edge := id' (encIn := E)
  let neg := map (edge.fst'.prod (edge.snd'.prod (const (encOut := B) false)))
  let unequal := neg.comp inner.snd'
  exact SignedPairs.PaletteQuotient.graph_poly.comp (terminals_poly.prod (listAppend' equal_links_poly unequal))

theorem anchors_poly : ComputableInPolyTime anchors G V := by
  let test := beq CrownRecovery.degree_poly (const 4)
  exact filterWithInput (test := fun (g : Graph) v => degree g v == 4)
    ((AutarkyProfile.dedup_poly N).comp (fst V Es)) test

private theorem trio_poly : ComputableInPolyTime trio V (encOption Tr) := by
  let a := ComputableInPolyTime.headD (encA := N) (encL := V) 0
  let b := a.comp (listTail N)
  let c := b.comp (listTail N)
  let exactly := beq (length_list_binary' (id' (encIn := V))) (const 3)
  exact (exactly.ite ((optionSome Tr).comp (a.prod (b.prod c))) (const none)).of_enc_eq (fun xs => by
    cases xs with
    | nil => rfl
    | cons _ l => cases l with
      | nil => rfl
      | cons _ l => cases l with
        | nil => rfl
        | cons _ l => cases l <;> simp [trio])

private theorem stem_for_poly : ComputableInPolyTime (fun p : (Graph × List Nat) × Nat => stemFor p.1.1 p.1.2 p.2) IN N := by
  let p := fst IN N
  let v := snd IN N
  let seen := bool_not.comp (contains p.fst'.snd' v)
  let f := fst (encPair IN N) N
  let g := f.fst'.fst'.fst'
  let w := snd (encPair IN N) N
  let tags := bne f.fst'.snd' w
  let edge := adjacent_poly.comp (g.prod (f.snd'.prod w))
  let all := allWithInput (test := fun (q : ((Graph × List Nat) × Nat) × Nat) b =>
    adjacent q.1.1.1 q.2 b == (q.1.2 != b)) p.fst'.snd' (beq edge tags)
  let picked := findWithInput (test := fun (q : (Graph × List Nat) × Nat) v => fitsStem q.1.1 q.1.2 q.2 v)
    (fst I N).fst'.fst' (bool_and' seen all)
  exact optionGetDWithInput picked (snd I N)

attribute [local irreducible] ComputableInPolyTime encPair encList encOption in
theorem assemble_poly : ComputableInPolyTime assemble G (encOption S) := by
  let known := trio_poly.comp anchors_poly
  let input := fst G Tr
  let a := snd G Tr
  let ctx := input.prod (slots_poly.comp a)
  let s0 := stem_for_poly.comp (ctx.prod a.fst')
  let s1 := stem_for_poly.comp (ctx.prod a.snd'.fst')
  let s2 := stem_for_poly.comp (ctx.prod a.snd'.snd')
  exact optionMapWithInput (f := fun (g : Graph) (a : Trio) =>
    (g,a,(stemFor g (slots a) a.1,stemFor g (slots a) a.2.1,stemFor g (slots a) a.2.2)))
    known (input.prod (a.prod (s0.prod (s1.prod s2))))

theorem try_condense_poly : ComputableInPolyTime tryCondense G O := by
  let plan := snd G S
  let finish := (ready_poly.comp plan).ite ((optionSome G).comp (reduced_poly.comp plan)) (const (encOut := O) none)
  exact (optionElimWithInput (body := fun (_ : Graph) p => if ready p then some (reduced p) else none)
    assemble_poly (const (encOut := O) none) finish).of_enc_eq (fun g => by
      cases found : assemble g <;> simp [tryCondense,found])

private abbrev Verdict := encOption encBool

theorem solve_graph_poly : ComputableInPolyTime solveGraph G Verdict := by
  let next := optionElimWithInput (body := fun (_ : Graph) g => PairedRetraction.solveGraph g) try_condense_poly
    (const (encOut := Verdict) none) (PairedRetraction.solve_graph_poly.comp (snd G G))
  exact (optionElimWithInput (body := fun (_ : Graph) b => some b) PairedRetraction.solve_graph_poly next
    ((optionSome encBool).comp (snd G encBool))).of_enc_eq (fun g => by
    cases existing : PairedRetraction.solveGraph g <;> cases new : tryCondense g <;> simp [solveGraph,existing,new])

def solveCNF (f : CNF Nat) : Option Bool := solveGraph (WideRelativeCompletion.PairCompatibility.ObservedColour.compactAttack f)

theorem solve_cnf_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_graph_exact hit).trans (WideRelativeCompletion.PairCompatibility.ObservedColour.compact_attack_exact f)

theorem solve_cnf_poly : ComputableInPolyTime solveCNF encCNF Verdict :=
  solve_graph_poly.comp WideRelativeCompletion.PairCompatibility.ObservedColour.compact_attack_poly

end CanonicalResidual.ColourApexFold.PalettePaths
