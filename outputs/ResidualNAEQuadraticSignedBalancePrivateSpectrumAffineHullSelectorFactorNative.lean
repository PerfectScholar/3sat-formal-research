import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorFactor

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Factor

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev W := encPair Is Is
private abbrev C := encPair I Is
private abbrev P := encPair Is I
private abbrev X := encPair P W
private abbrev H := encPair Is (encPair Is Is)

theorem minimum_poly : ComputableInPolyTime minimum Is (encOption I) := by
  let ctx := encPair Is I
  let a := fst ctx I
  let test := allWithInput (test:=fun (p : Domain×Int) y=>decide (p.2≤y))
    (fst Is I) (intBin_le' a.snd' (snd ctx I))
  exact findWithInput (test:=fun (ds : Domain) x=>ds.all fun y=>decide (x≤y)) id' test

theorem missing_poly : ComputableInPolyTime (fun p : Domain×Domain=>missing p.1 p.2) W Is :=
  filterWithInput (test:=fun (p : Domain×Domain) z=> !(p.2.contains z))
    (fst Is Is) (bool_not.comp (contains (fst W I).snd' (snd W I)))

theorem shift_poly : ComputableInPolyTime (fun p : Int×Domain=>shift p.1 p.2) C Is :=
  mapWithInput (f:=fun (p : Int×Domain) z=>z+p.1) (snd I Is)
    (intBin_add' (snd C I) (fst C I).fst')

theorem weights_poly : ComputableInPolyTime (fun p : Int×Domain=>weights p.1 p.2) C Is :=
  mapWithInput (f:=fun (p : Int×Domain) z=>z-p.1) (snd I Is)
    (intBin_sub' (snd C I) (fst C I).fst')

theorem allowed_poly : ComputableInPolyTime (fun p : Domain×Domain×Domain=>allowed p.1 p.2.1 p.2.2) H B := by
  let ctx := fst H I
  let z := snd H I
  exact allWithInput (test:=fun (p : Domain×Domain×Domain) z=>p.1.contains z && !(p.2.1.contains z))
    (snd Is (encPair Is Is)).snd' (bool_and' (contains ctx.fst' z) (bool_not.comp (contains ctx.snd'.fst' z)))

theorem full_poly : ComputableInPolyTime (fun p : Domain×Domain=>full p.1 p.2) W B :=
  allWithInput (test:=fun (p : Domain×Domain) z=>p.2.contains z) (fst Is Is)
    (contains (fst W I).snd' (snd W I))

attribute [local irreducible] minimum missing shift allowed in
theorem step_poly : ComputableInPolyTime (fun p : (Domain×Int)×Work=>step p.1.1 p.1.2 p.2) X W := by
  let found := minimum_poly.comp (missing_poly.comp ((fst P W).fst'.prod (snd P W).fst'))
  let ctx := fst X I
  let pivot := snd X I
  let ds := ctx.fst'.fst'
  let b := ctx.fst'.snd'
  let st := ctx.snd'
  let extra := shift_poly.comp ((intBin_sub' pivot b).prod st.fst')
  let gate := allowed_poly.comp (ds.prod (st.fst'.prod extra))
  let next := (listAppend' st.fst' extra).prod (cons' pivot st.snd')
  apply (optionElimWithInput (body:=fun (p : (Domain×Int)×Work) pivot=>
    let extra := shift (pivot-p.1.2) p.2.1
    if allowed p.1.1 p.2.1 extra then (p.2.1++extra,pivot::p.2.2) else p.2)
    found (snd P W) (gate.ite next st)).of_enc_eq
  intro p
  cases h : minimum (missing p.1.1 p.2.1) <;> simp [step,h]

def storage (n : Nat) : Nat := 3*((n+1)*(2*n+1))+1

theorem list_storage (ds : Domain) (b : Int) (xs : Domain)
    (inside : xs⊆b::ds) (unique : xs.Nodup) :
    (Is xs).length≤((P (ds,b)).length+1)*(2*(P (ds,b)).length+1) := by
  let n := (P (ds,b)).length
  have hb : (I b).length≤n := length_le_encPair_right Is I (ds,b)
  have hd : (Is ds).length≤n := length_le_encPair_left Is I (ds,b)
  have each (x : Int) (xm : x∈xs) : (I x).length≤n := by
    rcases List.mem_cons.mp (inside xm) with rfl|old
    · exact hb
    · exact (length_le_encList_of_mem I old).trans hd
  have count : xs.length≤n+1 := by
    have le := List.Nodup.length_le_of_subset unique (fun x xm=>List.mem_dedup.mpr (inside xm))
    have len := (List.Sublist.length_le (List.dedup_sublist (b::ds)))
    have total := (length_le_length_encList I ds).trans hd
    simp only [List.length_cons] at len
    omega
  exact (length_encList_le I xs each).trans (Nat.mul_le_mul_right _ count)

theorem run_storage (ds : Domain) (b : Int) (n : Nat) :
    (W ((step ds b)^[n] (initial b))).length ≤ storage (P (ds,b)).length := by
  let s := (step ds b)^[n] (initial b)
  have g := iterate_bounded ds b n
  have first := list_storage ds b s.1 g.inside g.distinct
  have second := list_storage ds b s.2 (fun x xm=>g.inside (g.pivots xm)) g.unique
  change (W s).length≤_
  rw [length_encPair]
  unfold storage
  omega

private theorem storage_poly : PolyBounded (fun p : Domain×Int=>(P p).length)
    (fun p=>storage (P p).length) := by
  unfold storage
  exact (((PolyBounded.const 3).mul ((PolyBounded.self.add (.const 1)).mul
    (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)))).add (.const 1))

attribute [local irreducible] step in
theorem run_poly : ComputableInPolyTime (fun p : Domain×Int=>run p.1 p.2) P W := by
  let start := (cons' (snd Is I) (const (encOut:=Is) [])).prod (const (encOut:=Is) [])
  exact iterateWith (par:=id) (step:=fun (p : Domain×Int) s=>step p.1 p.2 s)
    id' ((length_list I).comp (fst Is I)) start step_poly storage_poly
    (fun p n _=>run_storage p.1 p.2 n)

attribute [local irreducible] minimum run full weights in
theorem recognize_poly : ComputableInPolyTime recognize Is (encOption C) := by
  let stage := id'.prod run_poly
  let input := fst P W
  let work := snd P W
  let valid := full_poly.comp (input.fst'.prod work.fst')
  let result := (optionSome C).comp (input.snd'.prod (weights_poly.comp (input.snd'.prod work.snd')))
  let answer := (valid.ite result (const (encOut:=encOption C) none)).comp stage
  apply (optionElimWithInput (body:=fun ds b=>let s:=run ds b
    if full ds s.1 then some (b,weights b s.2) else none) minimum_poly
    (const (encOut:=encOption C) none) answer).of_enc_eq
  intro ds
  cases h : minimum ds <;> simp [recognize,h]

#print axioms minimum_poly
#print axioms step_poly
#print axioms list_storage
#print axioms run_storage
#print axioms run_poly
#print axioms recognize_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Factor

