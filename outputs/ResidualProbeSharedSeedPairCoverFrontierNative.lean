import ResidualProbeSharedSeedPairCoverFrontierProbe

/-! Charge dominance tests, binary labels, graph output, and the bounded region search. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverFrontier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (costRows listScore readCost allNeed)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Edge := encPair N N
private abbrev Es := encList Edge
private abbrev Ns := encList N
private abbrev C := encPair Ns N
private abbrev Cs := encList C
private abbrev W := encPair (encPair Es Es) N
private abbrev Region := encPair W Ns
private abbrev L := encPair N C
private abbrev Ls := encList L
private abbrev G := encPair Es Ns
private abbrev Prices := encPair Cs N
private abbrev Source := encPair G Prices
private abbrev Sides := encPair C C
private abbrev WithPrice := encPair N Cs
private abbrev Data := encPair Source N

set_option maxHeartbeats 1000000

theorem contained_poly :
    ComputableInPolyTime (fun p : List Nat × List Nat => contained p.1 p.2) (encPair Ns Ns) B := by
  let i := encPair Ns Ns
  exact allWithInput (test := fun (p : List Nat × List Nat) x => p.2.contains x)
    (fst Ns Ns) (contains (fst i N).snd' (snd i N))

theorem dominates_poly : ComputableInPolyTime (fun p : Choice × Choice => dominates p.1 p.2) Sides B := by
  let a := fst C C
  let b := snd C C
  exact bool_and' (contained_poly.comp (a.fst'.prod b.fst')) (binary_le' b.snd' a.snd')

theorem strictly_poly : ComputableInPolyTime (fun p : Choice × Choice => strictly p.1 p.2) Sides B := by
  let a := fst C C
  let b := snd C C
  exact bool_and' dominates_poly (bool_not.comp (dominates_poly.comp (b.prod a)))

theorem frontier_poly : ComputableInPolyTime frontier Cs Cs := by
  let input := encPair Cs C
  let p := fst input C
  let s := snd input C
  have better := strictly_poly.comp (s.prod p.snd')
  have any := anyWithInput (test := fun (p : Choices × Choice) s => strictly s p.2)
    (fst Cs C) better
  have pos := binary_lt' (const 0) (snd Cs C).snd'
  exact filterWithInput (test := fun (rs : Choices) r =>
    decide (0 < r.2) && !(rs.any fun s => strictly s r)) (AutarkyProfile.dedup_poly C)
    (bool_and' pos (bool_not.comp any))

theorem conflicts_poly : ComputableInPolyTime (fun p : (Edges × List Nat) × List Nat =>
    conflicts p.1.1 p.1.2 p.2) (encPair G Ns) Ns := by
  let i := encPair G Ns
  let q := fst i N
  let z := snd i N
  have need := CoverPlateau.need_poly.comp (q.fst'.prod z)
  exact filterWithInput (test := fun (p : (Edges × List Nat) × List Nat) z =>
      !(contained (CoverPlateau.need p.1.1 p.1.2 z) p.2))
    (CoverPlateau.ports_poly.comp (fst G Ns))
    (bool_not.comp (contained_poly.comp (need.prod q.snd')))

private theorem nameMax_poly :
    ComputableInPolyTime (fun xs : List Nat => xs.foldl max 0) Ns N := by
  let q := fst (encPair Ns N) N
  let a := q.snd'
  let b := snd (encPair Ns N) N
  have step : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => max p.1.2 p.2)
      (encPair (encPair Ns N) N) N := by
    apply ((binary_le' a b).ite b a).of_enc_eq
    intro p
    by_cases h : p.1.2 ≤ p.2
    · simp [h]
    · simp [h,max_eq_left (Nat.le_of_not_ge h)]
  refine foldlWithInput_of_bounded_growth (encA := N) (encL := Ns) (encB := N)
    (list := id) (step := fun (_ : List Nat) n x => max n x) (const 0)
    ⟨id',step,inferInstance,inferInstance⟩ (growth := fun xs => (Ns xs).length)
    ⟨PolyBounded.self,?_⟩
  intro xs n x hx
  by_cases le : n ≤ x
  · rw [Nat.max_eq_right le]
    exact (length_le_encList_of_mem N hx).trans (Nat.le_add_left ..)
  · rw [Nat.max_eq_left (Nat.le_of_not_ge le)]
    exact Nat.le_add_right ..

theorem nextName_poly : ComputableInPolyTime nextName Es N :=
  binary_add' (nameMax_poly.comp vertices_poly) (const 1)

theorem label_poly : ComputableInPolyTime (fun p : Choices × Nat => label p.1 p.2)
    (encPair Cs N) Ls := by
  let i := encPair Cs N
  let row := encPair C U
  let q := fst i row
  let p := snd i row
  have name := binary_add' q.snd' (unary_to_binary.comp p.snd')
  exact mapWithInput (f := fun (p : Choices × Nat) r => (p.2+r.2,r.1))
    ((zipIdx C).comp (fst Cs N)) (name.prod p.fst')

private abbrev Raw := CoverPlateau.Inputs

private theorem scoreInfo_poly (cap : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × List Nat => CoverPlateau.prepare cap p.1 p.2)
      Region Source := by
  let q := fst W Ns
  let xs := snd W Ns
  have fallback := CoverPlateau.listScore_poly.comp (q.fst'.snd'.prod xs)
  exact (q.fst'.fst'.prod xs).prod ((CoverPlateau.costRows_poly cap).prod fallback)

private theorem maxForced_poly : ComputableInPolyTime CoverPlateau.highCost Source N :=
  CoverPlateau.readCost_poly.comp ((snd G Prices).prod (CoverPlateau.allNeed_poly.comp (fst G Prices)))

private theorem scoredOptions_poly : ComputableInPolyTime priceChoices Data WithPrice := by
  let q := fst Data C
  let r := snd Data C
  let graph := q.fst'.fst'
  let need := conflicts_poly.comp (graph.prod r.fst')
  let saved := binary_sub' q.snd' r.snd'
  have rows := mapWithInput (f := fun (p : Raw × Nat) (r : Choice) =>
      (conflicts p.1.1.1 p.1.1.2 r.1,p.2-r.2))
    (fst Source N).snd'.fst' (need.prod saved)
  exact (snd Source N).prod (frontier_poly.comp rows)

attribute [local irreducible] CoverPlateau.prepare CoverPlateau.highCost priceChoices

private theorem attachHigh_poly :
    ComputableInPolyTime (fun p : Raw => (p,CoverPlateau.highCost p)) Source Data :=
  id'.prod maxForced_poly

theorem prepare_poly (cap : Nat) : ComputableInPolyTime (fun p : WeightedQuery × List Nat =>
    prepare cap p.1 p.2) Region WithPrice :=
  scoredOptions_poly.comp (attachHigh_poly.comp (scoreInfo_poly cap))

private theorem names_poly : ComputableInPolyTime names Ls Ns := map (fst N C)

private theorem cliqueList_poly :
    ComputableInPolyTime (fun ns : List Nat => ns.flatMap fun i =>
      (ns.filter (· != i)).map (i, ·)) Ns Es := by
  let i := encPair Ns N
  let p := fst i N
  let v := snd i N
  have keep := filterWithInput (test := fun (p : List Nat × Nat) j => j != p.2)
    (fst Ns N) (bne v p.snd')
  have one := mapWithInput (f := fun (p : List Nat × Nat) j => (p.2,j))
    keep (p.snd'.prod v)
  exact flatMapWithInput (f := fun (ns : List Nat) i => (ns.filter (· != i)).map (i, ·)) id' one

private theorem links_poly : ComputableInPolyTime links Ls Es := by
  let a := fst L N
  let z := snd L N
  have one := mapWithInput (f := fun (r : Nat × Choice) z => (r.1,z))
    (snd N C).fst' (a.fst'.prod z)
  exact flatMapWithInput (f := fun (_ : NamedChoices) r => r.2.1.map (r.1, ·))
    id' (one.comp (snd Ls L))

theorem gadget_poly : ComputableInPolyTime gadget Ls Es :=
  (listAppend Edge).comp ((cliqueList_poly.comp names_poly).prod links_poly)

private theorem retable_poly : ComputableInPolyTime (fun p : Edges × NamedChoices => retable p.1 p.2)
    (encPair Es Ls) Es := by
  have row := (fst N C).prod (snd N C).snd'
  exact (listAppend Edge).comp (((map row).comp (snd Es Ls)).prod (fst Es Ls))

theorem sumGains_poly : ComputableInPolyTime sumGains Ls N :=
  binary_sum.comp (map (snd N C).snd')

private abbrev Packet := encPair Ls N
private abbrev Output := encPair Region Packet
private abbrev Offer := encPair Region WithPrice

private theorem rewrite_poly : ComputableInPolyTime
    (fun p : (WeightedQuery × List Nat) × (NamedChoices × Nat) =>
      rewrite p.1.1 p.1.2 p.2.1 p.2.2) Output W := by
  let ctx := fst Region Packet
  let q := ctx.fst'
  let xs := ctx.snd'
  let packet := snd Region Packet
  let rs := packet.fst'
  have exterior := Components.drop_poly.comp (q.fst'.fst'.prod xs)
  have graph := (listAppend Edge).comp (exterior.prod (gadget_poly.comp rs))
  have table := retable_poly.comp (q.fst'.snd'.prod rs)
  have budget := binary_sub' (binary_add' q.snd' (sumGains_poly.comp rs)) packet.snd'
  exact (graph.prod table).prod budget

attribute [local irreducible] rewrite sumGains

private theorem payable_poly : ComputableInPolyTime
    (fun p : (WeightedQuery × List Nat) × (NamedChoices × Nat) =>
      if p.2.2 ≤ p.1.1.2 + sumGains p.2.1 then rewrite p.1.1 p.1.2 p.2.1 p.2.2
      else WeightedTwins.rejected) Output W := by
  let packet := snd Region Packet
  let budget := (fst Region Packet).fst'.snd'
  let active := binary_le' packet.snd' (binary_add' budget (sumGains_poly.comp packet.fst'))
  apply (active.ite rewrite_poly (const (encOut := W) WeightedTwins.rejected)).of_enc_eq
  intro p
  by_cases h : p.2.2 ≤ p.1.1.2 + sumGains p.2.1 <;> simp [h]

private theorem labelInput_poly : ComputableInPolyTime
    (fun p : (WeightedQuery × List Nat) × PricedChoices =>
      (p.1,(label p.2.2 (nextName p.1.1.1.1),p.2.1))) Offer Output := by
  let ctx := fst Region WithPrice
  let p := snd Region WithPrice
  have rs := label_poly.comp (p.snd'.prod (nextName_poly.comp ctx.fst'.fst'.fst'))
  exact ctx.prod (rs.prod p.fst')

theorem emit_poly :
    ComputableInPolyTime (fun p : (WeightedQuery × List Nat) × PricedChoices =>
      emit p.1.1 p.1.2 p.2) Offer (encOption W) := by
  let part := (snd Region WithPrice).snd'
  let xs := (fst Region WithPrice).snd'
  have shorter := unary_lt' ((length_list C).comp part) ((length_list N).comp xs)
  apply (shorter.ite ((optionSome W).comp (payable_poly.comp labelInput_poly)) (const none)).of_enc_eq
  intro p
  by_cases h : p.2.2.length < p.1.2.length <;> simp [emit,h]

theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × List Nat => offer cap p.1 p.2) Region (encOption W) := by
  let q := fst W Ns
  let xs := snd W Ns
  have count := (length_list N).comp xs
  have fit := bool_and' (unary_le' (const 2) count) (unary_le' count (const cap))
  have active := contained_poly.comp (xs.prod (vertices_poly.comp q.fst'.fst'))
  have run := (bool_and' fit active).ite (emit_poly.comp (id'.prod (prepare_poly cap))) (const none)
  exact run.comp (q.prod ((AutarkyProfile.dedup_poly N).comp xs))

def pick (cap : Nat) (q : WeightedQuery) : Option (List Nat) :=
  (CoverPlateau.regions cap (vertices q.1.1)).find? fun xs => (offer cap q xs).isSome

def discover (cap : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  (pick cap q).elim none (offer cap q)

theorem discover_exact {cap : Nat} {q next : WeightedQuery} (h : discover cap q = some next) :
    weightedWithin q ↔ weightedWithin next := by
  cases found : pick cap q with
  | none => simp [discover,found] at h
  | some region => exact offer_exact (by simpa [discover,found] using h : offer cap q region = some next)

theorem discover_available {cap : Nat} {q next : WeightedQuery} {xs : List Nat}
    (contained : xs ⊆ vertices q.1.1) (fit : xs.length ≤ cap) (h : offer cap q xs = some next) :
    (discover cap q).isSome = true := by
  cases found : pick cap q with
  | none =>
    have missed := List.find?_eq_none.mp found xs (CoverPlateau.regions_complete contained fit)
    simp [h] at missed
  | some chosen =>
    have ok := List.find?_some (p := fun r => (offer cap q r).isSome) found
    simpa [discover,found] using ok

private theorem pick_poly (cap : Nat) : ComputableInPolyTime (pick cap) W (encOption Ns) :=
  findWithInput (test := fun (q : WeightedQuery) r => (offer cap q r).isSome)
    ((CoverPlateau.regions_poly cap).comp (vertices_poly.comp (fst (encPair Es Es) N).fst'))
    (optionIsSome (offer_poly cap))

theorem discover_poly (cap : Nat) : ComputableInPolyTime (discover cap) W (encOption W) :=
  optionElimWithInput (body := offer cap) (pick_poly cap) (const none) (offer_poly cap)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverFrontier
