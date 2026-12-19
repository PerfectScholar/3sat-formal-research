import ResidualHornSharedProductClosureSolve
import ResidualAffineClauseLearningNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open SharedJoinHardness (Frames Joint encFrames summarize)
open SharedClosure (Blocks encBlocks eligible)

set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev P := encPair N N
private abbrev Ps := encList P
private abbrev W := encPair B (encPair B B)
private abbrev Ws := encList W
private abbrev J := encPair G (encPair Ps G)
private abbrev S := encPair G B
private abbrev O := encOption B

private theorem request_poly :
    ComputableInPolyTime (fun p : Pair × Word => request p.1 p.2) (encPair P W) G := by
  let xy := fst P W
  let w := snd P W
  let a := AffineClauseLearning.pin_poly.comp ((SharedQuadratic.single_poly.comp xy.fst').prod w.fst')
  let b := AffineClauseLearning.pin_poly.comp ((SharedQuadratic.single_poly.comp xy.snd').prod w.snd'.fst')
  let c := AffineClauseLearning.pin_poly.comp ((SharedQuadratic.product_poly.comp xy).prod w.snd'.snd')
  exact cons' a (cons' b (cons' c (const [])))

private theorem values_poly :
    ComputableInPolyTime (fun p : Word × Word => value p.1 p.2) (encPair W W) B := by
  let m := fst W W
  let a := snd W W
  let x := bool_and' m.fst' a.fst'
  let y := bool_and' m.snd'.fst' a.snd'.fst'
  let z := bool_and' m.snd'.snd' a.snd'.snd'
  exact (bool_xor.comp (x.prod (bool_xor.comp (y.prod z)))).of_enc_eq
    (fun p => by simp [value,Bool.add_eq_xor])

private theorem selected_poly :
    ComputableInPolyTime (fun p : Bool × Nat => selected p.1 p.2) (encPair B N) K :=
  (fst B N).ite (cons' (snd B N) (const [])) (const [])

private theorem row_poly :
    ComputableInPolyTime (fun p : Pair × Word × Bool => row p.1 p.2.1 p.2.2) (encPair P (encPair W B)) E := by
  let p := fst P (encPair W B)
  let w := (snd P (encPair W B)).fst'
  let a := selected_poly.comp (w.fst'.prod (SharedQuadratic.single_poly.comp p.fst'))
  let b := selected_poly.comp (w.snd'.fst'.prod (SharedQuadratic.single_poly.comp p.snd'))
  let c := selected_poly.comp (w.snd'.snd'.prod (SharedQuadratic.product_poly.comp p))
  exact encAffineEquation_mk_polyTime N (listAppend' (listAppend' a b) c) (snd P (encPair W B)).snd'

private theorem possible_poly :
    ComputableInPolyTime (fun p : (Equations × Pair) × Word => possible p.1.1 p.1.2 p.2)
      (encPair (encPair G P) W) B := by
  let env := fst (encPair G P) W
  let w := snd (encPair G P) W
  exact XORSAT.computableInPolyTime_solve.comp (listAppend' (request_poly.comp (env.snd'.prod w)) env.fst')

private theorem allowed_poly :
    ComputableInPolyTime (fun p : Equations × Pair => allowed p.1 p.2) (encPair G P) Ws :=
  filterWithInput (test := fun (p : Equations × Pair) w => possible p.1 p.2 w) (const legalWords) possible_poly

theorem laws_poly :
    ComputableInPolyTime (fun p : Pair × List Word => laws p.1 p.2) (encPair P Ws) G := by
  let input := encPair P Ws
  let pm := encPair input W
  let branch := encPair pm B
  let data := fst branch W
  let normal := data.fst'.snd'
  let word := snd branch W
  let rhs := data.snd'
  let agrees := beq (values_poly.comp (normal.prod word)) rhs
  let valid := allWithInput (test := fun (p : ((Pair × List Word) × Word) × Bool) w => value p.1.2 w == p.2)
    (fst pm B).fst'.snd' agrees
  let chosen := filterWithInput (test := fun (p : (Pair × List Word) × Word) b => p.1.2.all (fun w => value p.2 w == b))
    (const (encOut := encList B) bits) valid
  let ctx := fst pm B
  let compile := row_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod (snd pm B)))
  let narrowed := mapWithInput (f := fun (p : (Pair × List Word) × Word) b => row p.1.1 p.2 b) chosen compile
  exact flatMapWithInput
    (f := fun (p : Pair × List Word) m => (bits.filter fun b => p.2.all (fun w => value m w == b)).map (row p.1 m))
    (const (encOut := Ws) masks) narrowed

theorem pairs_poly : ComputableInPolyTime pairs K Ps := by
  let input := encPair K N
  let ctx := fst input N
  let v := snd input N
  let close := binary_lt' ctx.snd' v
  let later := filterWithInput (test := fun (p : Names × Nat) v => decide (p.2 < v)) (fst K N) close
  let tagged := mapWithInput (f := fun (p : Names × Nat) v => (p.2,v)) later (ctx.snd'.prod v)
  exact flatMapWithInput (f := fun (ns : Names) u => (ns.filter fun v => decide (u < v)).map fun v => (u,v))
    id' tagged

theorem prepare_poly : ComputableInPolyTime prepare encFrames J := by
  let ps := pairs_poly.comp SharedQuadratic.coordinateNames_poly
  let basis := flatMapWithInput (f := fun (_ : List Pair) p => laws p []) (id' (encIn := Ps))
    (laws_poly.comp ((snd Ps P).prod (const (encOut := Ws) [])))
  exact SharedQuadratic.lift_poly.prod (ps.prod ((AutarkyProfile.dedup_poly E).comp (basis.comp ps)))

private theorem install_poly :
    ComputableInPolyTime (fun p : Job × Equations => install p.1 p.2) (encPair J G) G := by
  let input := encPair J G
  let env := fst input E
  let forgotten := filterWithInput (test := fun (p : Job × Equations) e => !p.2.contains e)
    (fst J G).snd'.snd' (bool_not.comp (contains env.snd' (snd input E)))
  exact listAppend' (fst J G).fst' forgotten

private theorem learn_poly :
    ComputableInPolyTime (fun p : Equations × List Pair => learn p.1 p.2) (encPair G Ps) G := by
  let p := snd (encPair G Ps) P
  let table := allowed_poly.comp ((fst (encPair G Ps) P).fst'.prod p)
  exact flatMapWithInput (f := fun (src : Equations × List Pair) p => laws p (allowed src.1 p)) (snd G Ps)
    (laws_poly.comp (p.prod table))

private theorem pass_poly :
    ComputableInPolyTime (fun p : Job × Equations => pass p.1 p.2) (encPair J G) G := by
  let stored := encPair G G
  let known := learn_poly.comp (install_poly.prod (fst J G).snd'.fst')
  let old := (snd J G).prod known
  let env := fst stored E
  let remaining := filterWithInput (test := fun (p : Equations × Equations) e => !p.2.contains e)
    (fst G G) (bool_not.comp (contains env.snd' (snd stored E)))
  exact remaining.comp old

private theorem tick_poly : ComputableInPolyTime (fun p : Job × Status => tick p.1 p.2) (encPair J S) S := by
  let prev := snd J S
  let next := pass_poly.comp ((fst J S).prod prev.fst')
  let flag := unary_lt' ((length_list E).comp (fst G G)) ((length_list E).comp (snd G G))
  let update := ((fst G G).prod flag).comp (next.prod prev.fst')
  exact prev.snd'.ite update prev

private theorem finish_poly : ComputableInPolyTime finish J S := by
  let pool := (snd G (encPair Ps G)).snd'
  let start := pool.prod (const (encOut := B) true)
  have size : PolyBounded (fun q : Job => (J q).length) (fun q => 2*(G q.2.2).length+2) :=
    ((PolyBounded.const 2).mul pool.polyBounded_length).add (.const 2)
  apply iterateWith (par := id) (step := tick) id' ((length_list E).comp pool) start tick_poly size
  intro q n _
  have short := length_encList_sublist E (iterate_sublist q n (q.2.2,true))
  change (G (((tick q)^[n] (q.2.2,true)).1)).length ≤ (G q.2.2).length at short
  have bit (v : Bool) : (B v).length = 1 := by cases v <;> rfl
  change (S ((tick q)^[n] (q.2.2,true))).length ≤ 2*(G q.2.2).length+2
  simp only [length_encPair,bit]
  omega

theorem board_poly :
    ComputableInPolyTime (fun q : Job => install q (finish q).1) J G :=
  install_poly.comp (id'.prod finish_poly.fst')

theorem close_poly : ComputableInPolyTime close encFrames G := board_poly.comp prepare_poly

theorem tight_poly :
    ComputableInPolyTime (fun p : Equations × List Pair => tight p.1 p.2) (encPair G Ps) B := by
  let input := encPair G Ps
  let uv := encPair input P
  let x := fst uv W
  let word := snd uv W
  let test := possible_poly.comp ((x.fst'.fst'.prod x.snd').prod word)
  let invalid := anyWithInput (test := fun (p : (Equations × List Pair) × Pair) w => possible p.1.1 p.2 w)
    (const (encOut := Ws) illegalWords) test
  exact allWithInput (test := fun (p : Equations × List Pair) uv => !(illegalWords.any (possible p.1 uv)))
    (snd G Ps) (bool_not.comp invalid)

theorem decide_poly : ComputableInPolyTime decideAt J O := by
  let input := encPair G Ps
  let reduced := board_poly.prod (snd G (encPair Ps G)).fst'
  let live := XORSAT.computableInPolyTime_solve.comp (fst G Ps)
  exact (live.ite (tight_poly.ite (const (encOut := O) (some true)) (const none)) (const (some false))).comp reduced

theorem solve_poly : ComputableInPolyTime solve encFrames O := by
  let guard := allWithInput (test := fun (_ : Frames) c => binaryCheck c) (fst C G)
    (SharedQuadratic.binaryCheck_poly.comp (snd encFrames R))
  exact guard.ite (decide_poly.comp prepare_poly) (const none)

def refutation (p : Frames) : Option Bool :=
  if solve p == some false then some false else none

def run (bs : Blocks) : Option Bool :=
  match SharedAffine.run 1 bs with
  | some b => some b
  | none => if bs.all (eligible 1) then refutation (summarize bs) else none

private theorem solve_false_on_refute {p : Frames} {b : Bool} (found : refute p = some b) : solve p = some b := by
  have no := SharedQuadratic.refute_only found
  subst b
  by_cases guard : p.1.all binaryCheck = true
  · have absent : XORSAT.solve (lift p) ≠ true := by simpa [refute,guard] using found
    have contradictionFound : XORSAT.solve (close p) ≠ true := by
      intro live
      obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp live
      exact absent ((XORSAT.solve_eq_true_iff _).mpr ⟨a,(finish_stable p a ha).1⟩)
    change (if p.1.all binaryCheck then (if XORSAT.solve (close p) then
      if tight (close p) (prepare p).2.1 then some true else none else some false) else none) = _
    simp [guard,contradictionFound]
  · simp [refute,guard] at found

theorem run_extends {bs : Blocks} {b : Bool} (got : SharedQuadratic.run bs = some b) : run bs = some b := by
  cases h : SharedAffine.run 1 bs with
  | some v => simpa [run,SharedQuadratic.run,h] using got
  | none =>
    by_cases allowed : bs.all (eligible 1) = true
    · have found : refute (summarize bs) = some b := by simpa [SharedQuadratic.run,h,allowed] using got
      have value := SharedQuadratic.refute_only found
      subst b
      simp [run,h,allowed,refutation,solve_false_on_refute found]
    · simp [SharedQuadratic.run,h,allowed] at got

theorem run_exact {bs : Blocks} {b : Bool} (got : run bs = some b) :
    b = true ↔ ∃ a,SharedClosure.boardModel bs a := by
  cases h : SharedAffine.run 1 bs with
  | some v =>
    have answer : v = b := by simpa [run,h] using got
    subst b
    exact SharedAffine.run_exact h
  | none =>
    by_cases allowed : bs.all (eligible 1) = true
    · by_cases no : solve (summarize bs) = some false
      · have result : b = false := by simpa [run,h,allowed,refutation,no,eq_comm] using got
        subst b
        simp only [Bool.false_eq_true,false_iff]
        exact fun model => Bool.false_ne_true ((solve_exact no).mpr
          (SharedQuadratic.summary_sound (List.all_eq_true.mp allowed) model))
      · simp [run,h,allowed,refutation,no] at got
    · simp [run,h,allowed] at got

theorem run_poly : ComputableInPolyTime run encBlocks O := by
  let first := SharedAffine.run_poly 1
  let guard := allWithInput (test := fun (_ : Blocks) b => eligible 1 b) (id' (encIn := encBlocks))
    ((SharedClosure.eligible_poly 1).comp (snd encBlocks (encPair G C)))
  have rejects : ComputableInPolyTime refutation encFrames O :=
    (beq solve_poly (const (encOut := O) (some false))).ite (const (some false)) (const none)
  exact ((optionIsSome first).ite first (guard.ite (rejects.comp SharedJoinHardness.summarize_poly) (const none))).of_enc_eq
    (fun bs => by cases h : SharedAffine.run 1 bs <;> simp [run,h])

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductClosure
