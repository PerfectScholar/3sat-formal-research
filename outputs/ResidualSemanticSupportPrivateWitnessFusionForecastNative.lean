import ResidualSemanticSupportPrivateWitnessFusionForecast

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast

open Join (encFactor encNames)
open TwoTerminal (Names)
open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev Q := encNames
private abbrev QS := encList Q
private abbrev F := encFactor
private abbrev P := encPair F F
private abbrev Sig := encPair Q Q
private abbrev Sigs := encList Sig
private abbrev G := encPair Q QS
private abbrev GS := encList G
private abbrev S := encState
private abbrev J := encJob
private abbrev JL := encList J
private abbrev E := encPair S J
private abbrev C := encPair S JL

private theorem sum_poly : ComputableInPolyTime (List.sum : List Nat → Nat) (encList U) U := by
  let code := encList U
  let state := encPair encBool U
  have fold : ComputableInPolyTime (fun xs : List Nat => xs.foldl (· + ·) 0) code U := by
    apply foldlWith_of_bounded_growth (step := fun (_ : Bool) acc x => acc+x)
      (const false) (id' (encIn := code)) (const 0) (unary_add' (fst state U).snd' (snd state U))
      PolyBounded.self
    intro xs acc n hn
    have bound := length_le_encList_of_mem U hn
    simpa only [encUnary_apply,List.length_replicate,Nat.add_le_add_iff_left] using bound
  exact fold.of_enc_eq fun x => by rw [List.sum_eq_foldl]

private theorem right_part_poly : ComputableInPolyTime (fun p : Names × Names => rightPart p.1 p.2)
    Sig Q := by
  let ctx := fst Sig encNat
  let row := snd Sig encNat
  exact filterWithInput (test := fun (p : Names × Names) n => !p.2.contains n)
    (fst Q Q) (bool_not.comp (contains ctx.snd' row))

private theorem left_signatures_poly :
    ComputableInPolyTime (fun p : Names × Sparse.Pair => leftSignatures p.1 p.2)
      (encPair Q P) Sigs := by
  let p := snd Q P
  let share := Sparse.shared_poly.comp p
  exact Sparse.fragments_poly.comp ((share.prod (fst Q P)).prod p.fst')

private theorem right_signatures_poly :
    ComputableInPolyTime (fun p : Names × Sparse.Pair => rightSignatures p.1 p.2)
      (encPair Q P) Sigs := by
  let input := encPair Q P
  let job := snd Q P
  let visible := fst Q P
  let share := Sparse.shared_poly.comp job
  let original := Sparse.fragments_poly.comp ((share.prod visible).prod job.snd')
  let tail := right_part_poly.comp (visible.prod job.fst'.fst')
  let item := snd input Sig
  let restriction := Sparse.restrict_poly.comp ((tail.comp (fst input Sig)).prod item.snd')
  exact mapWithInput (f := fun (p : Names × Sparse.Pair) s =>
    (s.1,Sparse.restrict (rightPart p.1 p.2.1.1) s.2)) original (item.fst'.prod restriction)

private theorem bucket_poly :
    ComputableInPolyTime (fun p : List Sparse.Signature × Names => bucket p.1 p.2)
      (encPair Sigs Q) QS := by
  let item := snd (encPair Sigs Q) Sig
  let key := (fst (encPair Sigs Q) Sig).snd'
  let test := beq item.snd' key
  let same := filterWithInput (test := fun (p : List Sparse.Signature × Names) g => g.2 == p.2)
    (fst Sigs Q) test
  exact (map (fst Q Q)).comp same

theorem groups_poly : ComputableInPolyTime groups Sigs GS := by
  let distinct := (AutarkyProfile.dedup_poly Q).comp (map (snd Q Q))
  let item := snd Sigs Q
  exact mapWithInput (f := fun s x => (x,bucket s x)) distinct (item.prod bucket_poly)

private theorem linked_poly :
    ComputableInPolyTime (fun p : Group × Group => linked p.1 p.2) (encPair G G) encBool := by
  let right := (fst (encPair G G) Q).snd'.snd'
  let word := snd (encPair G G) Q
  exact anyWithInput (test := fun (p : Group × Group) k => p.2.2.contains k)
    (fst G G).snd' (contains right word)

private theorem pair_mass_poly :
    ComputableInPolyTime (fun p : Names × Names => pairMass p.1 p.2) Sig U := by
  let left := (encoding_length Q).comp (fst Q Q)
  let right := (encoding_length Q).comp (snd Q Q)
  exact unary_add' (unary_mul' (const 2) (unary_add' left right)) (const 1)

private theorem cross_mass_inner_poly :
    ComputableInPolyTime (fun p : Group × List Group =>
      (p.2.map fun r => if linked p.1 r then pairMass p.1.1 r.1 else 0).sum)
      (encPair G GS) U := by
  let a := (fst (encPair G GS) G).fst'
  let b := snd (encPair G GS) G
  let joined := linked_poly.comp (a.prod b)
  let size := pair_mass_poly.comp (a.fst'.prod b.fst')
  let included := mapWithInput (f := fun (p : Group × List Group) r =>
      if decide (linked p.1 r = true) then pairMass p.1.1 r.1 else 0)
    (snd G GS) (joined.ite size (const 0))
  exact sum_poly.comp included

theorem cross_mass_poly :
    ComputableInPolyTime (fun p : List Group × List Group => crossMass p.1 p.2)
      (encPair GS GS) U := by
  let a := snd (encPair GS GS) G
  let rs := (fst (encPair GS GS) G).snd'
  let costs := mapWithInput (f := fun (p : List Group × List Group) l =>
      (p.2.map fun r => if linked l r then pairMass l.1 r.1 else 0).sum)
    (fst GS GS) (cross_mass_inner_poly.comp (a.prod rs))
  exact sum_poly.comp costs

theorem table_mass_poly :
    ComputableInPolyTime (fun p : Names × Sparse.Pair => tableMass p.1 p.2)
      (encPair Q P) U :=
  cross_mass_poly.comp ((groups_poly.comp left_signatures_poly).prod (groups_poly.comp right_signatures_poly))

theorem merged_weight_poly :
    ComputableInPolyTime (fun p : State × Job => mergedWeight p.1 p.2) E U := by
  let job := snd S J
  let names := frontier_poly
  let data := job.fst'.fst'.prod job.snd'.fst'
  let table := table_mass_poly.comp (names.prod data)
  let frame := fun {α} {e : α ↪ List Bool} {n : α → Nat} (h : ComputableInPolyTime n e U) =>
    unary_add' (unary_mul' (const 2) h) (const 1)
  let scope := frame ((encoding_length Q).comp names)
  let payload := unary_add' scope table
  let cell := unary_add' (frame payload) ((encoding_length U).comp job.fst'.snd')
  exact frame cell

theorem scored_bits_poly : ComputableInPolyTime (fun p : State × Job => scoredBits p.1 p.2) E U :=
  unary_add' (bits_poly.comp rest_poly) merged_weight_poly

private theorem untouched_poly :
    ComputableInPolyTime (fun p : Cell × List Job => untouched p.2 p.1) (encPair encCell JL) encBool := by
  let key := (fst (encPair encCell JL) J).fst'.snd'
  let job := snd (encPair encCell JL) J
  have test : ComputableInPolyTime (fun p : (Cell × List Job) × Job =>
      (!(p.1.1.2 == p.2.1.2)) && (!(p.1.1.2 == p.2.2.2))) (encPair (encPair encCell JL) J) encBool :=
    bool_and' (bool_not.comp (beq key job.fst'.snd')) (bool_not.comp (beq key job.snd'.snd'))
  exact allWithInput (snd encCell JL) test

theorem batch_score_poly :
    ComputableInPolyTime (fun p : State × List Job => batchScore p.1 p.2) C U := by
  let ts := fst S JL
  let ps := snd S JL
  let job := snd C J
  let cost := merged_weight_poly.comp ((fst C J).fst'.prod job)
  let costs := mapWithInput (f := fun (p : State × List Job) j => mergedWeight p.1 j) ps cost
  let keep := untouched_poly.comp ((snd C encCell).prod (fst C encCell).snd')
  let remained := filterWithInput (test := fun (p : State × List Job) f => untouched p.2 f) ts keep
  exact unary_add' (bits_poly.comp remained) (sum_poly.comp costs)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast
