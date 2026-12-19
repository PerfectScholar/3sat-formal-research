import ResidualSemanticSupportPrivateWitnessFactored
import ResidualSemanticSupportPrivateWitnessLargeNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Factored

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)

set_option maxHeartbeats 1800000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Fs := encList C
private abbrev Item := encPair C Fs
private abbrev Plans := encList Item
private abbrev Answer := encOption Ns
private abbrev Replies := encOption Answer
private abbrev Result := encPair C Replies
private abbrev Pool := encList Result
private abbrev Record := encPair C Answer
private abbrev Memo := encList Record
private abbrev Q := encPair C (encPair Ns Ns)
private abbrev ProfileCode := encPair Q Memo

attribute [local irreducible] floodPieces in
theorem blocks_poly : ComputableInPolyTime blocks C Fs := by
  let hasEmpty := contains (id' (encIn := C)) (const ([] : Clause Nat))
  let special : ComputableInPolyTime (fun g : CNF Nat => if g.contains [] then [[[]]] else []) C Fs :=
    hasEmpty.ite (const [[[]]]) (const [])
  let ordinary := (map (snd Ns C)).comp flood_pieces_poly
  unfold blocks
  exact listAppend' special ordinary

private theorem clip_poly : ComputableInPolyTime
    (fun p : CNF Nat × Names => p.2.filter p.1.distinctVars.contains) (encPair C Ns) Ns := by
  let ctx := encPair C Ns
  let g := (fst ctx N).fst'
  let v := snd ctx N
  let live := (CNF.computableInPolyTime_distinctVars N).comp g
  exact filterWithInput (test := fun (p : CNF Nat × Names) v => p.1.distinctVars.contains v)
    (snd C Ns) (contains live v)

attribute [local irreducible] Large.localQuery in
theorem solve_block_poly (k : Nat) : ComputableInPolyTime (solveBlock k) C Replies := by
  let clipped := optionMapWithInput (f := fun (p : CNF Nat × Option Names) (w : Names) => w.filter p.1.distinctVars.contains)
    (snd C Answer) (clip_poly.comp ((fst (encPair C Answer) Ns).fst'.prod
      (snd (encPair C Answer) Ns)))
  unfold solveBlock
  exact optionMapWithInput (f := fun (g : CNF Nat) (w : Option Names) => w.map (fun word => word.filter g.distinctVars.contains))
    (Large.local_query_poly k) clipped

theorem choose_word_poly : ComputableInPolyTime chooseWord Replies Answer := by
  let machine := optionElimWithInput (body := fun (_ : Reply) w => w)
    (id' (encIn := Replies)) (const none) (snd Replies Answer)
  exact machine.of_enc_eq (fun r => by cases r <;> rfl)

attribute [local irreducible] chooseWord in
theorem assemble_poly : ComputableInPolyTime assemble (encList Replies) Replies := by
  let inCode := encList Replies
  let each := snd inCode Replies
  let impossible := anyWithInput (test := fun (_ : List Reply) r => r == some none)
    (id' (encIn := inCode)) (beq each (const (some (none : Option Names))))
  let word := choose_word_poly.comp each
  let available := allWithInput (test := fun (_ : List Reply) r => (chooseWord r).isSome)
    (id' (encIn := inCode)) (optionIsSome word)
  let packed := optionElimWithInput (body := fun (_ : List Reply × Reply) ns => ns)
    word (const ([] : Names)) (snd (encPair inCode Replies) Ns)
  have looked : ComputableInPolyTime (fun p : List Reply × Reply => (chooseWord p.2).getD [])
      (encPair inCode Replies) Ns := packed.of_enc_eq (fun p => by
    change Ns ((chooseWord p.2).getD []) = Ns ((chooseWord p.2).elim [] id)
    cases chooseWord p.2 <;> rfl)
  let joined := flatMapWithInput (f := fun (_ : List Reply) r => (chooseWord r).getD [])
    (id' (encIn := inCode)) looked
  let yes := (optionSome Answer).comp ((optionSome Ns).comp joined)
  unfold assemble
  exact impossible.ite (const (some none)) (available.ite yes (const none))

attribute [local irreducible] blocks in
theorem plan_poly : ComputableInPolyTime plan Fs Plans := by
  unfold plan
  exact map ((id' (encIn := C)).prod blocks_poly)

theorem block_keys_poly : ComputableInPolyTime blockKeys Plans Fs := by
  unfold blockKeys
  exact (AutarkyProfile.dedup_poly C).comp
    (flatMapWithInput (f := fun (_ : Plan) row => row.2) (id' (encIn := Plans)) (snd Plans Item).snd')

attribute [local irreducible] blockKeys solveBlock in
theorem solve_pool_poly (k : Nat) : ComputableInPolyTime (solvePool k) Plans Pool := by
  unfold solvePool
  exact (map ((id' (encIn := C)).prod (solve_block_poly k))).comp block_keys_poly

theorem fetch_poly : ComputableInPolyTime (fun p : BlockCache × CNF Nat => fetch p.1 p.2)
    (encPair Pool C) Replies := by
  let arg := encPair Pool C
  let ctx := fst arg Result
  let record := snd arg Result
  let search := findWithInput (test := fun (p : BlockCache × CNF Nat) r => r.1 == p.2)
    (fst Pool C) (beq record.fst' ctx.snd')
  let machine := optionElimWithInput (body := fun (_ : BlockCache × CNF Nat) r => r.2)
    search (const none) (snd arg Result).snd'
  apply machine.of_enc_eq
  intro p
  change Replies ((p.1.find? (fun r => r.1 == p.2)).bind Prod.snd) =
    Replies ((p.1.find? (fun r => r.1 == p.2)).elim none Prod.snd)
  cases p.1.find? (fun r => r.1 == p.2) <;> rfl

attribute [local irreducible] assemble fetch in
theorem responses_poly : ComputableInPolyTime (fun p : BlockCache × Plan => responses p.1 p.2)
    (encPair Pool Plans) Memo := by
  let p := encPair Pool Plans
  let scope := encPair p Item
  let row := snd p Item
  let searches := mapWithInput (f := fun (p : (BlockCache × Plan) × (CNF Nat × List (CNF Nat))) g => fetch p.1.1 g)
    row.snd' (fetch_poly.comp ((fst scope C).fst'.fst'.prod (snd scope C)))
  let choice := assemble_poly.comp searches
  let pair := ((fst scope Answer).snd'.fst').prod (snd scope Answer)
  let records := optionElimWithInput
    (body := fun (p : (BlockCache × Plan) × (CNF Nat × List (CNF Nat))) w => [(p.2.1,w)])
    choice (const []) (cons' pair (const []))
  have same : ComputableInPolyTime
      (fun p : (BlockCache × Plan) × (CNF Nat × List (CNF Nat)) =>
        ((assemble (p.2.2.map (fetch p.1.1))).map (fun w => (p.2.1,w))).toList) scope Memo :=
    records.of_enc_eq (fun p => by
      let outcome := assemble (p.2.2.map (fetch p.1.1))
      change Memo (outcome.map (fun w => (p.2.1,w))).toList =
        Memo (outcome.elim [] (fun w => [(p.2.1,w)]))
      cases outcome <;> rfl)
  unfold responses
  exact flatMapWithInput (snd Pool Plans) same

attribute [local irreducible] plan solvePool responses keys in
theorem make_poly (k : Nat) : ComputableInPolyTime (make k) Q (encOption ProfileCode) := by
  let traced := encPair Q Plans
  let packed := encPair traced Memo
  let ps := snd Q Plans
  let ca := (solve_pool_poly k).comp ps
  let returned := responses_poly.comp (ca.prod ps)
  let req := (fst traced Memo).fst'
  let values := snd traced Memo
  let count := (length_list Item).comp (fst traced Memo).snd'
  let countValues := (length_list Record).comp values
  let same := beq countValues count
  let accept := (optionSome ProfileCode).comp (req.prod values)
  let check := same.ite accept (const none)
  let start := (id' (encIn := Q)).prod (plan_poly.comp keys_poly)
  let run := (check.comp ((id' (encIn := traced)).prod returned)).comp start
  apply run.of_enc_eq
  intro p
  change (encOption ProfileCode) (make k p) = (encOption ProfileCode)
    (if (responses (solvePool k (plan (keys p))) (plan (keys p))).length == (plan (keys p)).length
      then some (p,responses (solvePool k (plan (keys p))) (plan (keys p))) else none)
  simp [make]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Factored
