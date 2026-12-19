import ResidualSemanticSupportPrivateWitnessConnectorJoin

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1950000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

abbrev encNames := encList encNat
abbrev encFactor := encPair encNames (encList encNames)
abbrev encBoard := encList encFactor

private abbrev Q := encNames
private abbrev F := encFactor
private abbrev B := encBoard
private abbrev N := encNat
private abbrev G := encPair F F
private abbrev O := encOption B

theorem common_poly : ComputableInPolyTime (fun p : Names × Board => common p.1 p.2)
    (encPair Q B) Q := by
  let context := encPair Q B
  let arg := encPair context N
  let owner := fst arg F
  let other := (snd arg F).fst'
  let hit := anyWithInput (test := fun (p : (Names × Board) × Nat) f => f.1.contains p.2)
    (fst context N).snd' (contains other owner.snd')
  exact filterWithInput
    (test := fun (p : Names × Board) v => p.2.any (fun f => f.1.contains v)) (fst Q B) hit

theorem overlap_agrees_poly :
    ComputableInPolyTime (fun p : Names × Names × Names => overlapAgrees p.1 p.2.1 p.2.2)
      (encPair Q (encPair Q Q)) encBool := by
  let p := encPair Q (encPair Q Q)
  let scope := fst p N
  let x := contains scope.snd'.fst' (snd p N)
  let y := contains scope.snd'.snd' (snd p N)
  exact allWithInput (fst Q (encPair Q Q)) (beq x y)

attribute [local irreducible] overlapAgrees in
theorem semijoin_poly :
    ComputableInPolyTime (fun p : Names × Factor × Factor => semijoin p.1 p.2.1 p.2.2)
      (encPair Q G) F := by
  let p := encPair Q G
  let code := encPair p Q
  let head := (fst p Q).snd'.fst'
  let test := overlap_agrees_poly.comp ((fst code Q).fst'.fst'.prod
    ((fst code Q).snd'.prod (snd code Q)))
  let qualifying := anyWithInput (test := fun (p : (Names × Factor × Factor) × Names) x =>
    overlapAgrees p.1.1 p.2 x) head.snd' test
  let keep := filterWithInput (test := fun (p : Names × Factor × Factor) y =>
    p.2.1.2.any (overlapAgrees p.1 y)) (snd Q G).snd'.snd' qualifying
  unfold semijoin
  exact (snd Q G).snd'.fst'.prod keep

theorem remainder_poly : ComputableInPolyTime (fun p : Board × Factor => remainder p.1 p.2)
    (encPair B F) B := by
  let q := encPair B F
  exact filterWithInput (test := fun (p : Board × Factor) t => !(t == p.2)) (fst B F)
    (bool_not.comp (beq (snd q F) (fst q F).snd'))

attribute [local irreducible] remainder in
theorem relocate_poly :
    ComputableInPolyTime (fun p : (Board × Factor) × Factor × Factor => relocate p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair B F) G) B := by
  let q := encPair (encPair B F) G
  let keep := remainder_poly.comp (fst (encPair B F) G)
  let t := snd q F
  let plan := (fst q F).snd'
  let update := (beq t plan.fst').ite plan.snd' t
  unfold relocate
  exact mapWithInput (f := fun (p : (Board × Factor) × Factor × Factor) t => if t == p.2.1 then p.2.2 else t)
    keep update

attribute [local irreducible] relocate common semijoin in
theorem trial_poly : ComputableInPolyTime (fun p : Board × (Factor × Factor) => trial p.1 p.2)
    (encPair B G) O := by
  let q := encPair B G
  let pair := snd B G
  let leaf := pair.fst'
  let parent := pair.snd'
  let basis := (fst B G).prod leaf
  let shared := common_poly.comp (leaf.fst'.prod (remainder_poly.comp basis))
  let owns := contains (fst q N).snd'.snd'.fst' (snd q N)
  let covered := allWithInput (test := fun (p : Board × (Factor × Factor)) v => p.2.2.1.contains v)
    shared owns
  let edited := semijoin_poly.comp (shared.prod pair)
  let found := (optionSome B).comp (relocate_poly.comp (basis.prod (parent.prod edited)))
  unfold trial
  exact (beq leaf parent).ite (const none) (covered.ite found (const none))

theorem pairs_poly : ComputableInPolyTime pairs B (encList G) := by
  let arg := encPair B F
  let ctx := fst arg F
  let make := mapWithInput (f := fun (p : Board × Factor) t => (p.2,t))
    (fst B F) (ctx.snd'.prod (snd arg F))
  unfold pairs
  exact flatMapWithInput id' make

theorem step_poly : ComputableInPolyTime step B O :=
  findSome_poly pairs_poly trial_poly

attribute [local irreducible] step in
theorem advance_poly : ComputableInPolyTime advance B B := by
  let machine := optionElimWithInput (body := fun (_ : Board) t => t)
    step_poly id' (snd B B)
  apply machine.of_enc_eq
  intro t
  change B ((step t).getD t) = B ((step t).elim t id)
  cases step t <;> rfl

private theorem length_map_bounded {α : Type} (e : α ↪ List Bool) (f : α → α) {xs : List α}
    (small : ∀ t ∈ xs,(e (f t)).length ≤ (e t).length) :
    (encList e (xs.map f)).length ≤ (encList e xs).length := by
  induction xs with
  | nil => rfl
  | cons t tail ih =>
    have first := small t List.mem_cons_self
    have rest := ih (fun x seen => small x (List.mem_cons_of_mem _ seen))
    simp only [List.map_cons,encList_cons,List.length_append,length_frame]
    omega

theorem semijoin_bits (shared : Names) (leaf parent : Factor) :
    (F (semijoin shared leaf parent)).length ≤ (F parent).length := by
  unfold semijoin
  rw [length_encPair,length_encPair]
  change 2 * (Q parent.1).length + 1 +
    (encList Q (parent.2.filter (fun y => leaf.2.any (overlapAgrees shared y)))).length ≤
    2 * (Q parent.1).length + 1 + (encList Q parent.2).length
  exact Nat.add_le_add_left (length_encList_sublist Q List.filter_sublist) _

theorem trial_bits {ts us : Board} {pair : Factor × Factor} (hit : trial ts pair = some us) :
    (B us).length ≤ (B ts).length := by
  unfold trial at hit
  dsimp only at hit
  split at hit
  · contradiction
  · split at hit
    · cases Option.some.inj hit
      unfold relocate
      apply Nat.le_trans (length_map_bounded F _ ?_) (length_encList_sublist F List.filter_sublist)
      intro p hp
      cases h : p == pair.2
      · simp
      · have eq : p = pair.2 := beq_iff_eq.mp h
        subst p
        simpa only [beq_self_eq_true,ite_true] using semijoin_bits (common pair.1.1 (remainder ts pair.1)) pair.1 pair.2
    · contradiction

theorem advance_bits (ts : Board) : (B (advance ts)).length ≤ (B ts).length := by
  cases h : step ts with
  | none => simp [advance,h]
  | some us =>
    obtain ⟨l,_,p,_,hit⟩ := step_found h
    simpa [advance,h] using trial_bits hit

attribute [local irreducible] advance in
theorem run_poly : ComputableInPolyTime run B B := by
  let move (_ : Board) (t : Board) := advance t
  have next : ComputableInPolyTime (fun p : Board × Board => move p.1 p.2) (encPair B B) B :=
    advance_poly.comp (snd B B)
  have bounded (ts : Board) (n : Nat) : (B ((advance^[n]) ts)).length ≤ (B ts).length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_bits _).trans ih
  unfold run
  exact iterateWith (step := move) id' (length_list F) id' next PolyBounded.self
    (fun ts n _ => bounded ts n)

theorem finish_poly : ComputableInPolyTime finish B (encOption encBool) := by
  let empty := (listIsEmpty' Q).comp (snd B F).snd'
  let anyEmpty := anyWithInput (test := fun (_ : Board) t => t.2.isEmpty) id' empty
  let size := (length_list F).comp (AutarkyProfile.dedup_poly F)
  let one := unary_le' size (const 1)
  have rest : ComputableInPolyTime (fun ts : Board =>
      if decide (ts.dedup.length ≤ 1) then some true else none) B (encOption encBool) :=
    one.ite (const (some true)) (const none)
  apply (anyEmpty.ite (const (some false)) rest).of_enc_eq
  intro ts
  by_cases e : ts.any (fun t => t.2.isEmpty) = true <;> simp [finish,e]

theorem solve_poly : ComputableInPolyTime solve B (encOption encBool) :=
  finish_poly.comp run_poly

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join
