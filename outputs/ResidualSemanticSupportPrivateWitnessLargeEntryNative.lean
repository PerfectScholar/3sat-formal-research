import ResidualSemanticSupportPrivateWitnessLargeNative
import ResidualSemanticSupportPrivateWitnessLargeExact
import ResidualSemanticSupportPrivateWitnessPhaseEntryNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows outsideRows)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Reg := encPair Ns Ns
private abbrev Q := encPair C Reg
private abbrev Seed := encPair Ns N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev ProfileCode := encPair Q (encList (encPair C (encOption Ns)))

attribute [local irreducible] grow in
theorem full_flood_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Names × Nat) =>
      flood p.1.distinctVars.length p.1 p.2.1 p.2.2) (encPair C Seed) Ns := by
  let input := encPair C Seed
  let move (f : CNF Nat) (q : Region) : Region := (q.1,grow f q.1 q.2)
  let start (p : CNF Nat × (Names × Nat)) : Region := (p.2.1,[p.2.2])
  have names := (CNF.computableInPolyTime_distinctVars N).comp (fst C Seed)
  have count := (length_list N).comp names
  have initial : ComputableInPolyTime start input Reg :=
    (snd C Seed).fst'.prod (cons' (snd C Seed).snd' (const []))
  have next : ComputableInPolyTime (fun p : CNF Nat × Region => move p.1 p.2) Q Reg :=
    (snd C Reg).fst'.prod PrivateWitness.grow_poly
  let size (p : CNF Nat × (Names × Nat)) := (Reg (start p)).length + (Ns p.1.distinctVars).length
  have growSize (f : CNF Nat) (border inside : Names) :
      (Ns (grow f border inside)).length ≤ (Ns f.distinctVars).length := by
    apply length_encList_sublist N
    unfold grow
    exact List.filter_sublist
  have bound : PolyBounded (fun p : CNF Nat × (Names × Nat) => (input p).length) size :=
    initial.polyBounded_length.add names.polyBounded_length
  have preserve (p : CNF Nat × (Names × Nat)) (r : Region) (same : r.1 = p.2.1) :
      (Reg (move p.1 r)).length ≤ size p := by
    have growBound := growSize p.1 r.1 r.2
    unfold move size start
    simp only [length_encPair,same] at *
    omega
  have loop := (iterateWith_spec (step := move) (fst C Seed) count initial next
    (fun p _ r => r.1 = p.2.1 ∧ (Reg r).length ≤ size p)
    (fun p => ⟨rfl,Nat.le_add_right ..⟩)
    (fun p _ r _ h => ⟨h.1,preserve p r h.1⟩)
    (size := size) bound (fun _ _ _ _ h => h.2)).1
  have trace (f : CNF Nat) (border inside : Names) (n : Nat) :
      (move f)^[n] (border,inside) = (border,(grow f border)^[n] inside) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,move]
  apply ((snd Ns Ns).comp loop).of_enc_eq
  intro p
  change _ = Ns ((move p.1)^[p.1.distinctVars.length] (p.2.1,[p.2.2])).2
  rw [trace]
  rfl

attribute [local irreducible] flood in
private theorem full_at_border_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => atBorder p.1.distinctVars.length p.1 p.2)
    (encPair C Ns) (encList Reg) := by
  let q := fst (encPair C Ns) N
  let v := snd (encPair C Ns) N
  let data := q.fst'.prod (q.snd'.prod v)
  unfold atBorder
  exact mapWithInput (f := fun (p : CNF Nat × Names) v => (p.2,flood p.1.distinctVars.length p.1 p.2 v))
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C Ns))
    (q.snd'.prod (full_flood_poly.comp data))

attribute [local irreducible] atBorder borders in
theorem full_candidates_poly : ComputableInPolyTime
    (fun f : CNF Nat => candidates f.distinctVars.length f) C (encList Reg) := by
  unfold candidates
  exact (AutarkyProfile.dedup_poly Reg).comp
    (flatMapWithInput (f := fun (f : CNF Nat) b => atBorder f.distinctVars.length f b)
      borders_poly full_at_border_poly)

private theorem closed_row_poly : ComputableInPolyTime (fun q : Region × Clause Nat =>
    q.2.all (fun l => q.1.2.contains l.1 || q.1.1.contains l.1)) (encPair Reg R) encBool := by
  let arg := encPair Reg R
  let region := (fst arg L).fst'
  let name := (snd arg L).fst'
  exact allWithInput (snd Reg R)
    (bool_or' (contains region.snd' name) (contains region.fst' name))

theorem full_layout_poly : ComputableInPolyTime
    (fun q : TableInput => layout q.1.distinctVars.length q.1 q.2.1 q.2.2) Q encBool := by
  let info := snd C Reg
  let inside := info.snd'
  let rejects := bool_not.comp ((listIsEmpty' N).comp inside)
  let count := (length_list N).comp ((CNF.computableInPolyTime_distinctVars N).comp (fst C Reg))
  let counted := unary_le' ((length_list N).comp inside) count
  let clean := allWithInput (test := fun (q : TableInput) v => !q.2.1.contains v) inside
    (bool_not.comp (contains (fst Q N).snd'.fst' (snd Q N)))
  let near := TwoTerminal.localRows_poly.comp ((fst C Reg).prod inside)
  let checked := allWithInput (test := fun (q : TableInput) r => r.all (fun l => q.2.2.contains l.1 || q.2.1.contains l.1))
    near (closed_row_poly.comp ((fst Q R).snd'.prod (snd Q R)))
  exact bool_and' (bool_and' (bool_and' rejects counted) clean) checked

attribute [local irreducible] make layout in
theorem region_query_poly (k : Nat) : ComputableInPolyTime
    (fun q : TableInput => regionQuery k q.1 q.2) Q (encOption ProfileCode) := by
  let data := (fst C Reg).prod (snd C Reg).snd'
  let prepared := (TwoTerminal.localRows_poly.comp data).prod (snd C Reg)
  unfold regionQuery
  exact full_layout_poly.ite ((make_poly k).comp prepared) (const none)

theorem explore_poly (k : Nat) : ComputableInPolyTime (explore k) C (encOption ProfileCode) :=
  findSome_poly full_candidates_poly (region_query_poly k)

attribute [local irreducible] summary outsideRows in
theorem write_back_poly : ComputableInPolyTime
    (fun p : CNF Nat × Profile => writeBack p.1 p.2) (encPair C ProfileCode) C := by
  let table := snd C ProfileCode
  let inside := table.fst'.snd'.snd'
  unfold writeBack
  exact listAppend' (TwoTerminal.outsideRows_poly.comp ((fst C ProfileCode).prod inside))
    (summary_poly.comp table)

attribute [local irreducible] explore writeBack in
theorem reduce_poly (k : Nat) : ComputableInPolyTime (reduce k) C (encOption (encPair C ProfileCode)) := by
  unfold reduce
  exact optionMapWithInput (f := fun f p => (writeBack f p,p)) (explore_poly k)
    (write_back_poly.prod (snd C ProfileCode))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large
