import ResidualAffineBoundarySyndromeRun

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encEqn)
open CanonicalResidual.PinSummary.ExteriorScope.GuardComponents (splitComponents_poly)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options (wordTable)

set_option maxHeartbeats 1100000

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev W := encList B
private abbrev K := encList W
private abbrev Ks := encList K
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Cs := encList C
private abbrev Q := encPair G C
private abbrev Qs := encList Q
private abbrev O := encOption B
private abbrev A := encPair W O
private abbrev As := encList A
private abbrev Ass := encList As
private abbrev D := encPair G Qs

theorem parts_poly : ComputableInPolyTime parts C Cs := by
  let decorate := map ((id' (encIn := R)).prod (id' (encIn := R)))
  exact (map (map (fst R R))).comp (splitComponents_poly.comp decorate)

attribute [local irreducible] Separator.leftBoard in
theorem projectBoards_poly : ComputableInPolyTime (fun p : Equations × Blocks => projectBoards p.1 p.2)
    (encPair G Cs) Qs := by
  let i := encPair G Cs
  let f := snd i C
  let vars := (CNF.computableInPolyTime_vars N).comp f
  let scopedBoard := Separator.leftBoard_poly.comp (((fst i C).fst').prod vars)
  exact mapWithInput (f := fun (p : Equations × Blocks) (f : CNF Nat) => (Separator.leftBoard p.1 f.vars,f))
    (snd G Cs) (scopedBoard.prod f)

theorem mergeBoards_poly : ComputableInPolyTime mergeBoards Qs G :=
  flatMapWithInput (f := fun (_ : List State) (p : State) => p.1) (id' (encIn := Qs)) ((snd Qs Q).fst')

attribute [local irreducible] mergeBoards AffineRelativeBasis.select in
theorem bridge_poly : ComputableInPolyTime (fun p : Equations × List State => bridge p.1 p.2) D G :=
  AffineRelativeBasis.select_poly.comp ((mergeBoards_poly.comp (snd G Qs)).prod (fst G Qs))

attribute [local irreducible] parts bridge projectBoards in
theorem makePlan_poly : ComputableInPolyTime makePlan Q D := by
  let formula := parts_poly.comp (snd G C)
  let projected := projectBoards_poly.comp ((fst G C).prod formula)
  exact (bridge_poly.prod (snd G Qs)).comp ((fst G C).prod projected)

theorem addWord_poly : ComputableInPolyTime (fun p : Word × Word => addWord p.1 p.2) (encPair W W) W := by
  have eq (u v : Word) : addWord u v = (u.zip v).map fun p => p.1 ^^ p.2 := by
    induction u generalizing v with
    | nil => rfl
    | cons b u ih =>
      cases v with
      | nil => rfl
      | cons c v =>
        change (b + c) :: addWord u v = (b ^^ c) :: (u.zip v).map fun p => p.1 ^^ p.2
        rw [Bool.add_eq_xor,ih]
  exact ((map bool_xor).comp (ComputableInPolyTime.zip B B)).of_enc_eq
    (fun p => congrArg W (eq p.1 p.2))

private abbrev J := encPair K (encPair K K)

theorem joinWords_poly : ComputableInPolyTime (fun p : Pool × (Pool × Pool) => joinWords p.1 p.2.1 p.2.2) J K := by
  let x := encPair J W
  let y := encPair x W
  let left := (fst J W).snd'.fst'
  let right := (fst x W).fst'.snd'.snd'
  let both := addWord_poly.comp ((fst y W).snd'.prod (snd y W))
  let wanted := (fst y W).fst'.snd'
  let existsRight := anyWithInput (test := fun (p : ((Pool × (Pool × Pool)) × Word) × Word) v =>
    addWord p.2 v == p.1.2) right (beq both wanted)
  let existsLeft := anyWithInput (test := fun (p : (Pool × (Pool × Pool)) × Word) u =>
    p.1.2.2.any (fun v => addWord u v == p.2)) left existsRight
  exact filterWithInput (fst K (encPair K K)) existsLeft

private abbrev SumInput := (Pool × Word) × List Pool
private abbrev Z := encPair (encPair K W) Ks

theorem sums_poly : ComputableInPolyTime (fun p : SumInput => sums p.1.1 p.1.2 p.2) Z K := by
  let inputs := (listReverse K).comp (snd (encPair K W) Ks)
  let setup := cons' (fst (encPair K W) Ks).snd' (const ([] : Pool))
  let ctx := encPair Z K
  let outer := fst ctx K
  let next := joinWords_poly.comp (outer.fst'.fst'.fst'.prod ((snd ctx K).prod outer.snd'))
  have fold : ComputableInPolyTime (fun p : SumInput => p.2.reverse.foldl (fun a b => joinWords p.1.1 b a) [p.1.2]) Z K := by
    refine foldlWithInput_of_bounded_growth (encA := K) (encL := Ks) (encB := K)
      (list := fun p : SumInput => p.2.reverse) (step := fun (p : SumInput) a b => joinWords p.1.1 b a)
      (growth := fun p => (Z p).length) setup ⟨inputs,next,inferInstance,inferInstance⟩
      ⟨PolyBounded.self,?_⟩
    intro p a b _
    have sub : (joinWords p.1.1 b a).Sublist p.1.1 := List.filter_sublist
    have frame : (K (joinWords p.1.1 b a)).length ≤ (Z p).length := (length_encList_sublist W sub).trans
      ((length_le_encPair_left K W p.1).trans (length_le_encPair_left (encPair K W) Ks p))
    omega
  exact fold.of_enc_eq (fun _ => by rw [sums,List.foldr_eq_foldl_reverse])

private theorem conditioned_poly : ComputableInPolyTime
    (fun p : (Equations × State) × Word => conditioned p.1.1 p.1.2 p.2)
    (encPair (encPair G Q) W) Q := by
  let ctx := fst (encPair G Q) W
  let f := ctx.snd'.snd'
  let book := ctx.snd'.fst'
  let ns := (CNF.computableInPolyTime_vars N).comp f
  let ins := (Separator.pins_poly true).comp ((ctx.fst'.prod ns).prod (snd (encPair G Q) W))
  exact (listAppend' book ins).prod f

private theorem orElse_poly {T : Type} {enc : T ↪ List Bool} {first next : T → Option Bool}
    (a : ComputableInPolyTime first enc O) (b : ComputableInPolyTime next enc O) :
    ComputableInPolyTime (fun p => (first p).orElse fun _ => next p) enc O := by
  let stop := (optionSome B).comp (snd enc B)
  apply (optionElimWithInput (body := fun (_ : T) bit => some bit) a b stop).of_enc_eq
  intro x
  cases first x <;> simp

attribute [local irreducible] conditioned finishOne PairEnvelope.solve in
theorem checkLocal_poly : ComputableInPolyTime
    (fun p : (Equations × State) × Word => checkLocal p.1.1 p.1.2 p.2)
    (encPair (encPair G Q) W) O :=
  (orElse_poly finishOne_poly PairEnvelope.solve_poly).comp conditioned_poly

theorem cell_poly : ComputableInPolyTime (fun p : (Equations × State) × Pool => cell p.1.1 p.1.2 p.2) (encPair (encPair G Q) K) As := by
  let arg := encPair (encPair G Q) K
  let w := snd arg W
  let room := (fst arg W).fst'
  let reply := checkLocal_poly.comp (room.prod w)
  exact mapWithInput (f := fun (p : (Equations × State) × Pool) w => (w,checkLocal p.1.1 p.1.2 w))
    (snd (encPair G Q) K) (w.prod reply)

private theorem down_poly : ComputableInPolyTime down As K :=
  (map (fst W O)).comp (filter (beq (snd W O) (const (some true))))

private theorem up_poly : ComputableInPolyTime up As K :=
  (map (fst W O)).comp (filter (bool_not.comp (beq (snd W O) (const (some false)))))

private abbrev U := encPair (encPair G K) Ass

private theorem zero_poly : ComputableInPolyTime zero G W := map (const false)

private theorem target_poly : ComputableInPolyTime target G W := by
  have rhs : ComputableInPolyTime (fun e : AffineEquation Nat => e.rhs) E B := by fun_prop
  exact map rhs

theorem run_poly : ComputableInPolyTime run U O := by
  let p := fst (encPair G K) Ass
  let reports := snd (encPair G K) Ass
  let init := p.snd'.prod (zero_poly.comp p.fst')
  let lo := sums_poly.comp (init.prod ((map down_poly).comp reports))
  let hi := sums_poly.comp (init.prod ((map up_poly).comp reports))
  let final := target_poly.comp p.fst'
  exact (contains lo final).ite (const (some true)) ((contains hi final).ite (const none) (const (some false)))

theorem candidates_poly (cap : Nat) : ComputableInPolyTime (candidates cap) G K :=
  listGetDWithInput (const (encOut := Ks) (wordTable cap)) (length_list E) ([]) 

attribute [local irreducible] run candidates cell in
theorem inspect_poly (cap : Nat) : ComputableInPolyTime (inspect cap) D O := by
  let eg := fst G Qs
  let yes := unary_le' ((length_list E).comp eg) (const (encOut := encUnary) cap)
  let save := eg.prod ((candidates_poly cap).comp eg)
  let packed := save.prod (snd G Qs)
  let ready := encPair (encPair G K) Qs
  let common := fst ready Q
  let query := (common.fst'.fst'.prod (snd ready Q)).prod common.fst'.snd'
  let table := mapWithInput (f := fun (p : (Equations × Pool) × List State) q => cell p.1.1 q p.1.2)
    (snd (encPair G K) Qs) (cell_poly.comp query)
  let output := run_poly.comp (((fst (encPair G K) Qs).prod table).comp packed)
  exact (yes.ite output (const none)).of_enc_eq (fun _ => by simp only [inspect,Function.comp_apply,decide_eq_true_eq])

theorem direct_poly (cap : Nat) : ComputableInPolyTime (direct cap) Q O :=
  (inspect_poly cap).comp (makePlan_poly.comp trim_poly)

def choose (cap : Nat) (p : CNF Nat × State) : Option Bool :=
  (direct cap p.2).orElse fun _ => decideClosed p

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := choose cap (f,closure f)

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (got : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solveCNF choose at got
  cases h : direct cap (closure f) with
  | none => exact solve_exact (by simpa only [h,Option.orElse_none,solve] using got)
  | some v =>
    have same : v = b := by simpa only [h,Option.orElse_some,Option.some.injEq] using got
    rw [← same]
    exact (direct_exact h).trans (closure_sat f)

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (prior : solve f = some b) : solveCNF cap f = some b := by
  unfold solveCNF choose
  cases h : direct cap (closure f) with
  | none => simpa only [h,Option.orElse_none,solve] using prior
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr
      (((direct_exact h).trans (closure_sat f)).trans (solve_exact prior).symm)
    simp [same]

attribute [local irreducible] direct decideClosed closure in
theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  (orElse_poly ((direct_poly cap).comp (snd C Q)) decideClosed_poly).comp (id'.prod closure_poly)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
