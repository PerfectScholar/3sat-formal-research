import ResidualSplitPathBranchAgreement
import ResidualSplitPathSeedFeedbackNative

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names outsideRows_poly)
open TwoTerminal.SignedIncidence.Components (atSeed)
open SeedAutarky (Marks markNames trigger)
open SeedBoundary (Context keep)

set_option maxHeartbeats 2000000

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Z := encList K
private abbrev F := encPair B L
private abbrev A := encList F
private abbrev O := encOption A
private abbrev E := encPair L O
private abbrev T := encList E
private abbrev G := encPair C R
private abbrev J := encPair (encList (encPair (encPair N N) K)) K
private abbrev S := encPair G J
private abbrev U := encPair S A
private abbrev V := encPair U L
private abbrev Q := encPair S L
private abbrev W := encPair B A

private theorem mark_poly : ComputableInPolyTime mark L F := (const false).prod id'

private theorem roster_poly : ComputableInPolyTime roster K A := by
  have one (b s : Bool) : ComputableInPolyTime (fun v : Nat => (b,v,s)) N F :=
    (const b).prod (id'.prod (const s))
  have trio : ComputableInPolyTime (fun v => [ban v,mark (v,false),mark (v,true)]) N A :=
    cons' (one true false) (cons' (one false false) (cons' (one false true) (const [])))
  exact flatMapWithInput (f := fun (_ : Names) v => [ban v,mark (v,false),mark (v,true)])
    id' (trio.comp (snd K N))

private theorem chosen_poly : ComputableInPolyTime chosen A R :=
  (map (snd B L)).comp (filter (bool_not.comp (fst B L)))

private theorem forbidden_poly : ComputableInPolyTime forbidden A K :=
  (map (snd B L).fst').comp (filter (fst B L))

theorem exposed_poly : ComputableInPolyTime (fun p : Context × Facts => exposed p.1 p.2) U K := by
  let marks := (map (fst N B)).comp (chosen_poly.comp (snd S A))
  have widthBans := SeedBoundary.excluded_poly.comp (((fst S A).snd'.fst').prod marks)
  exact listAppend' (forbidden_poly.comp (snd S A)) widthBans

private theorem forced_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × (Marks × Names)) × Fact) => forced p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair C (encPair R K)) F) B := by
  let frame := encPair C (encPair R K)
  let data := encPair frame F
  let group := fst data R
  let lit := (snd frame F).snd'
  let q := lit.comp group
  let field := group.fst'.snd'
  let check := SeedFeedback.forced_poly.comp ((field.prod q).prod (snd data R))
  let rows := (fst frame F).fst'
  let search := anyWithInput (test := fun (p : (CNF Nat × (Marks × Names)) × Fact) r =>
    SeedFeedback.forced p.1.2.1 p.1.2.2 p.2.2 r) rows check
  exact (snd frame F).fst'.ite (contains (fst frame F).snd'.snd' lit.fst') search

attribute [local irreducible] exposed chosen ComputableInPolyTime in
theorem grow_poly : ComputableInPolyTime (fun p : Context × Facts => grow p.1 p.2) U A := by
  let frame := encPair C (encPair R K)
  let package := encPair U frame
  let state := fst package F
  let e := snd package F
  let like := forced_poly.comp (state.snd'.prod e)
  have scan := filterWithInput (test := fun (p : (Context × Facts) × (CNF Nat × (Marks × Names))) e =>
    p.1.2.contains e || forced p.2.1 p.2.2.1 p.2.2.2 e)
    (roster_poly.comp (fst U frame).fst'.snd'.snd') (bool_or' (contains state.fst'.snd' e) like)
  have setFrame := ((fst S A).fst'.fst').prod ((chosen_poly.comp (snd S A)).prod exposed_poly)
  exact scan.comp (id'.prod setFrame)

private theorem run_poly {X : Type} {enc : X ↪ List Bool} {ctx : X → Context} {init : X → Facts}
    (context : ComputableInPolyTime ctx enc S) (initial : ComputableInPolyTime init enc A)
    (step : Context → Facts → Facts) (stepCost : ComputableInPolyTime (fun p : Context × Facts => step p.1 p.2) U A)
    (size : ∀ c s, (step c s).Sublist (roster c.2.2)) :
    ComputableInPolyTime (fun p => run (step (ctx p)) (roster (ctx p).2.2).length (init p)) enc A := by
  let state := snd S W
  let original := state.snd'
  let candidate := stepCost.comp ((fst S W).prod original)
  have bitCost : ComputableInPolyTime (fun p : Context × (Bool × Facts) => tick (step p.1) p.2)
      (encPair S W) W := state.fst'.ite state ((beq candidate original).prod candidate)
  have pack : ComputableInPolyTime (fun p => (false,init p)) enc W := (const false).prod initial
  let rosterCost := roster_poly.comp (context.snd'.snd')
  have lengths (s : Bool × Facts) : (W s).length = (A s.2).length + 3 := by
    obtain ⟨b,s⟩ := s
    cases b <;> simp only [W,B,length_encPair,encBool_apply,List.length_singleton] <;> omega
  have growth (x : X) (s : Bool × Facts) :
      (W (tick (step (ctx x)) s)).length ≤ (W s).length + (A (roster (ctx x).2.2)).length := by
    by_cases done : s.1 = true
    · rw [tick,ite_eq_left done]
      exact Nat.le_add_right _ _
    · rw [tick,ite_eq_right done,lengths,lengths]
      change (A (step (ctx x) s.2)).length + 3 ≤ (A s.2).length + 3 + (A (roster (ctx x).2.2)).length
      have bound : (A (step (ctx x) s.2)).length ≤ (A (roster (ctx x).2.2)).length :=
        length_encList_sublist F (size (ctx x) s.2)
      omega
  have runCost := iterateWith_of_bounded_growth (step := fun c => tick (step c))
    context ((length_list F).comp rosterCost) pack bitCost rosterCost.polyBounded_length growth
  exact (snd B A).comp runCost

attribute [local irreducible] grow ComputableInPolyTime in
theorem split_poly : ComputableInPolyTime (fun p : (Context × Facts) × Lit => split p.1.1 p.1.2 p.2) V A :=
  run_poly (fst U L).fst' (cons' (mark_poly.comp (snd U L)) (fst U L).snd') grow grow_poly grow_sublist

private theorem impossible_poly : ComputableInPolyTime impossible A B := by
  let data := ((map (fst N B)).comp chosen_poly).prod forbidden_poly
  have overlap := anyWithInput (test := fun (p : Names × Names) v => p.2.contains v)
    (fst K K) (contains (fst (encPair K K) N).snd' (snd (encPair K K) N))
  exact bool_or' (SeedAutarky.clash_poly.comp chosen_poly) (overlap.comp data)

attribute [local irreducible] impossible split ComputableInPolyTime in
private theorem branch_poly : ComputableInPolyTime
    (fun p : (Context × Facts) × Lit => branch p.1.1 p.1.2 p.2) V O := by
  have certify : ComputableInPolyTime (fun s => if impossible s then none else some s) A O :=
    impossible_poly.ite (const none) (optionSome A)
  exact certify.comp split_poly

private theorem options_poly : ComputableInPolyTime (fun p : Context × Facts => options p.1 p.2) U R := by
  let ctx := fst S A
  let formulas := ctx.fst'.fst'
  let r := snd U R
  let seen := chosen_poly.comp (fst U R).snd'
  let touched := filterWithInput (test := fun (p : Context × Facts) r => trigger (chosen p.2) r)
    formulas (SeedAutarky.trigger_poly.comp (seen.prod r))
  let check := encPair C L
  have seenIn := anyWithInput (test := fun (p : CNF Nat × Lit) r => r.contains p.2)
    (fst C L) (contains (snd check R) (fst check R).snd')
  exact filterWithInput (test := fun (p : Context × Facts) l =>
    (p.1.1.1.filter (trigger (chosen p.2))).any (·.contains l)) ctx.fst'.snd'
    (seenIn.comp ((touched.comp (fst U L)).prod (snd U L)))

private theorem table_poly : ComputableInPolyTime (fun p : Context × Facts => table p.1 p.2) U T :=
  mapWithInput (f := fun (p : Context × Facts) l => (l,branch p.1 p.2 l))
    options_poly ((snd U L).prod branch_poly)

private theorem read_poly : ComputableInPolyTime (fun p : Table × Lit => read p.1 p.2)
    (encPair T L) O := by
  let q := encPair T L
  have pick := findWithInput (test := fun (p : Table × Lit) e => e.1 == p.2)
    (fst T L) (beq (snd q E).fst' (fst q E).snd')
  have mapped := optionMapWithInput (f := fun (_ : Table × Lit) e => e.2) pick (snd q E).snd'
  exact optionGetDWithInput mapped (const none)

private theorem common_poly : ComputableInPolyTime
    (fun p : (Table × Fact) × Clause Nat => common p.1.1 p.1.2 p.2)
    (encPair (encPair T F) R) B := by
  let H := encPair (encPair T F) R
  let src := fst H L
  let lookup := read_poly.comp (src.fst'.fst'.prod (snd H L))
  have yes := optionElimWithInput
    (body := fun (p : ((Table × Fact) × Clause Nat) × Lit) s => s.contains p.1.1.2) lookup
    (const true) (contains (snd (encPair H L) A) (fst (encPair H L) A).fst'.fst'.snd')
  exact allWithInput (test := fun (p : (Table × Fact) × Clause Nat) l =>
    (read p.1.1 l).elim true (·.contains p.1.2)) (snd (encPair T F) R) yes

attribute [local irreducible] table ComputableInPolyTime in
theorem share_poly : ComputableInPolyTime (fun p : Context × Facts => share p.1 p.2) U A := by
  let data := encPair T R
  let phase := encPair U data
  let subject := encPair phase F
  let ctx := fst phase F
  let src := fst subject R
  let r := snd subject R
  let fire := SeedAutarky.trigger_poly.comp (src.fst'.snd'.snd'.prod r)
  let test := common_poly.comp ((src.fst'.snd'.fst'.prod src.snd').prod r)
  have hit := anyWithInput (test := fun (p : ((Context × Facts) × (Table × Marks)) × Fact) r =>
    trigger p.1.2.2 r && common p.1.2.1 p.2 r) ctx.fst'.fst'.fst'.fst' (bool_and' fire test)
  have next := filterWithInput (test := fun (p : (Context × Facts) × (Table × Marks)) e =>
    p.1.2.contains e || p.1.1.1.1.any (fun r => trigger p.2.2 r && common p.2.1 e r))
    (roster_poly.comp (fst U data).fst'.snd'.snd') (bool_or' (contains ctx.fst'.snd' (snd phase F)) hit)
  exact next.comp (id'.prod (table_poly.prod (chosen_poly.comp (snd S A))))

attribute [local irreducible] share ComputableInPolyTime in
theorem close_poly : ComputableInPolyTime (fun p : Context × Lit => close p.1 p.2) Q A := by
  let rows := roster_poly.comp (fst S L).snd'.snd'
  have start : ComputableInPolyTime (fun p : Context × Lit => initial p.1 p.2) Q A :=
    filterWithInput (test := fun (p : Context × Lit) e => e == mark p.2) rows
      (beq (snd Q F) (mark_poly.comp (fst Q F).snd'))
  exact run_poly (fst S L) start share share_poly share_sublist

private theorem keep_poly : ComputableInPolyTime (fun p : Names × Names => keep p.1 p.2) (encPair K K) K := by
  let frame := encPair K K
  exact filterWithInput (test := fun (p : Names × Names) v => !p.2.contains v) (fst K K)
    (bool_not.comp (contains (fst frame N).snd' (snd frame N)))

attribute [local irreducible] atSeed exposed close ComputableInPolyTime in
theorem component_poly : ComputableInPolyTime (fun p : Context × Lit => component p.1 p.2) Q K := by
  let head := fst Q A
  let ctx := head.fst'
  let facts := snd Q A
  let out := exposed_poly.comp (ctx.prod facts)
  let keepNames := keep_poly.comp (ctx.snd'.snd'.prod out)
  have discover : ComputableInPolyTime
      (fun p : (Context × Lit) × Facts => atSeed (p.1.1.1.1,keep p.1.1.2.2 (exposed p.1.1 p.2)) p.1.2.1)
      (encPair Q A) K := PairBoundary.seed_poly.comp ((ctx.fst'.fst'.prod keepNames).prod head.snd'.fst')
  exact (((impossible_poly.comp facts).ite (const []) discover).comp (id'.prod close_poly))

attribute [local irreducible] component SeedBoundary.setup ComputableInPolyTime in
theorem regions_poly : ComputableInPolyTime regions C Z :=
  ((AutarkyProfile.dedup_poly K).comp
    (mapWithInput (f := component) (fst G J).snd' component_poly)).comp SeedBoundary.setup_poly

theorem selected_poly : ComputableInPolyTime selected C Z :=
  filterWithInput (test := passes) regions_poly BinaryAutarky.passes_poly

attribute [local irreducible] selected in
theorem erase_poly : ComputableInPolyTime erase C C :=
  outsideRows_poly.comp (id'.prod ((flatten N).comp selected_poly))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) SeedFeedback.attempt_poly
    (SeedFeedback.attempt_poly.comp erase_poly) ((optionSome B).comp (snd C B))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement
