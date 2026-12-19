import ResidualLinearPacketCycleLearning
import ResidualLinearPacketCycleHardnessNative
import ResidualColourSignedPairProjectionNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.PhaseJoin.AffineRows (Eqn encEqn)

set_option maxHeartbeats 2850000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev NS := encList N
private abbrev B := encBool
private abbrev BS := encList B
private abbrev EA := encPair N N
private abbrev ES := encList EA
private abbrev S := encPair EA B
private abbrev M := encPair S S
private abbrev MS := encList M
private abbrev I := encPair M U
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encPair L S
private abbrev KS := encList K
private abbrev G := XORSAT.encoding
private abbrev O := encOption R

private theorem readTest_poly : ComputableInPolyTime readTest encParityLiteral S := by
  let q := fst NS B
  have atIndex (i : Nat) : ComputableInPolyTime (fun l : ParityLiteral => l.1.getD i 0)
      encParityLiteral N := listGetDWithInput q (const (encOut := U) i) 0
  apply (((atIndex 0).prod (atIndex 1)).prod (snd NS B)).of_enc_eq
  rintro ⟨ns,bit⟩
  cases ns with
  | nil => rfl
  | cons u rest => cases rest <;> rfl

theorem read_poly : ComputableInPolyTime read encParityCNF MS := by
  have atIndex (i : Nat) : ComputableInPolyTime (fun l : List ParityLiteral => l.getD i ([],false))
      encParityRow encParityLiteral := listGetDWithInput id' (const (encOut := U) i) ([],false)
  apply (map ((readTest_poly.comp (atIndex 0)).prod (readTest_poly.comp (atIndex 1)))).of_enc_eq
  intro f
  unfold read
  congr 1
  apply List.map_congr_left
  intro r _
  cases r with
  | nil => rfl
  | cons l rest => cases rest <;> rfl

private theorem rowPick_poly :
    ComputableInPolyTime (fun p : List Bool × (Menu × Nat) => rowPick (bitAt p.1) p.2)
      (encPair BS I) K := by
  let m := (snd BS I).fst'
  let i := (snd BS I).snd'
  have bit := listGetDWithInput (fst BS I) i false
  exact ((unary_to_binary.comp i).prod bit).prod (bit.ite m.snd' m.fst')

theorem select_poly : ComputableInPolyTime
    (fun p : Menus × List Bool => select p.1 p.2) (encPair MS BS) KS := by
  let ctx := encPair MS BS
  have rows := (zipIdx M).comp (fst MS BS)
  have choose := rowPick_poly.comp ((fst ctx I).snd'.prod (snd ctx I))
  exact mapWithInput (f := fun (p : Menus × List Bool) m => rowPick (bitAt p.2) m) rows choose

private theorem keyOf_poly : ComputableInPolyTime keyOf K N := by
  let q := (snd L S).fst'
  have paired := binary_pair' q.fst' q.snd'
  exact binary_add' (binary_mul' (const 2) paired) (const 1)

theorem trueKeys_poly : ComputableInPolyTime trueKeys KS NS :=
  (map keyOf_poly).comp (filterWithInput
    (test := fun (_ : Picks) p => p.2.2) id' (snd KS K).snd'.snd')

theorem fails_poly : ComputableInPolyTime (fun p : List Nat × Eqn => fails p.1 p.2)
    (encPair NS encEqn) B := by
  let Q := encPair NS encEqn
  let q := snd NS encEqn
  have scope := encAffineEquation_vars_polyTime N q
  let inputs := (fst Q N).fst'
  have bits := mapWithInput (f := fun (p : List Nat × Eqn) v => p.1.contains v) scope (contains inputs (snd Q N))
  have sum := CanonicalResidual.ColourApexFold.SignedPairs.sum_bool_poly.comp bits
  exact bool_not.comp (beq sum (encAffineEquation_rhs_polyTime N q))

private theorem failure_poly : ComputableInPolyTime failure KS (encOption encEqn) := by
  let Q := encPair NS G
  have graph := map (snd L S).fst'
  have board := Fundamental.build_poly.comp graph
  have test := fails_poly.comp ((fst Q encEqn).fst'.prod (snd Q encEqn))
  exact (findWithInput (test := fun (q : List Nat × XORSAT.System) r => fails q.1 r)
    (snd NS G) test).comp (trueKeys_poly.prod board)

theorem ban_poly : ComputableInPolyTime (fun q : Picks × Eqn => ban q.1 q.2)
    (encPair KS encEqn) R := by
  let Q := encPair KS encEqn
  let arg := fst Q K
  let p := snd Q K
  have scope := encAffineEquation_vars_polyTime N arg.snd'
  have keep := filterWithInput (test := fun (out : Picks × Eqn) p => out.2.vars.contains (keyOf p))
    (fst KS encEqn) (contains scope (keyOf_poly.comp p))
  let l := fst L S
  have flip := l.fst'.prod (bool_not.comp l.snd')
  exact (map flip).comp keep

theorem learn_poly : ComputableInPolyTime (fun q : Menus × List Bool => learn q.1 q.2)
    (encPair MS BS) O := by
  let payload := (fst KS encEqn).prod (snd KS encEqn)
  have body := (optionSome R).comp (ban_poly.comp payload)
  have build := (optionElimWithInput (body := fun ps r => some (ban ps r))
    failure_poly (const none) body).comp select_poly
  exact build.of_enc_eq (fun q => by
    let ps := select q.1 q.2
    change O ((failure ps).map (ban ps)) = O ((failure ps).elim none (fun r => some (ban ps r)))
    cases h : failure ps <;> simp [h])

def menusFor (f : CNF Nat) : Menus :=
  read (compiled (LinearPacket.Hardness.source NAE.PairedPivot.fanoWire (toPositiveOneInExactThreeSATThree f)))

attribute [local irreducible] LinearPacket.Hardness.source Direct.compileRaw PacketBarrier.raw

private theorem sourceMenus_poly (g : NAE.EqualityGadget 2) :
    ComputableInPolyTime (fun p => read (compiled (LinearPacket.Hardness.source g p))) encCNF MS :=
  (read_poly.comp (Direct.compileRaw_poly.comp PacketBarrier.raw_poly)).comp (LinearPacket.Hardness.source_poly g)

theorem menusFor_poly : ComputableInPolyTime menusFor encCNF MS := by
  unfold menusFor
  exact (sourceMenus_poly NAE.PairedPivot.fanoWire).comp computableInPolyTime_toPositiveOneInExactThreeSATThree

attribute [local irreducible] menusFor

private theorem source_menus_spec (g : NAE.EqualityGadget 2) (p : CNF Nat) :
    let ms := read (compiled (LinearPacket.Hardness.source g p))
    (allEdges ms).Nodup ∧ ((∃ bs a,Fits (select ms bs) a) ↔ p ∈ PositiveOneInExactThreeSAT) := by
  have ready := compiled_choices (f := LinearPacket.Hardness.source g p)
    (LinearPacket.Hardness.source_shape g p) (LinearPacket.Hardness.source_linear g p)
  exact ⟨ready.1,ready.2.trans (LinearPacket.Hardness.source_exact g p)⟩

private theorem menusFor_spec (f : CNF Nat) :
    (allEdges (menusFor f)).Nodup ∧ ((∃ bs a,Fits (select (menusFor f) bs) a) ↔ f ∈ ThreeSAT) := by
  unfold menusFor
  have got := source_menus_spec NAE.PairedPivot.fanoWire (toPositiveOneInExactThreeSATThree f)
  exact ⟨got.1,got.2.trans (mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff f)⟩

def learnThreeSAT (f : CNF Nat) (bs : List Bool) : Option (Clause Nat) := learn (menusFor f) bs

theorem learnThreeSAT_poly :
    ComputableInPolyTime (fun q : CNF Nat × List Bool => learnThreeSAT q.1 q.2) (encPair encCNF BS) O :=
  learn_poly.comp ((menusFor_poly.comp (fst encCNF BS)).prod (snd encCNF BS))

theorem learnThreeSAT_exact (f : CNF Nat) : (∃ bs,learnThreeSAT f bs = none) ↔ f ∈ ThreeSAT := by
  have ⟨nd,exactChoices⟩ := menusFor_spec f
  have step : (∃ bs,learnThreeSAT f bs = none) ↔ ∃ bs a,Fits (select (menusFor f) bs) a :=
    exists_congr (learn_none nd)
  exact step.trans exactChoices

theorem learnThreeSAT_preserves {f : CNF Nat} {bs : List Bool} {c : Clause Nat}
    (hit : learnThreeSAT f bs = some c) {next : List Bool} {a : Potential}
    (good : Fits (select (menusFor f) next) a) : c.eval (bitAt next) = true :=
  learned_preserves (menusFor_spec f).1 hit good

theorem cached_conflicts_exact (f : CNF Nat) (cache : CNF Nat)
    (known : ∀ c ∈ cache, ∃ tried, learnThreeSAT f tried = some c) :
    f ∈ ThreeSAT ↔ ∃ bs, learnThreeSAT f bs = none ∧ cache.eval (bitAt bs) = true := by
  constructor
  · intro sat
    obtain ⟨bs,passes⟩ := (learnThreeSAT_exact f).mpr sat
    obtain ⟨a,fit⟩ := (learn_none (menusFor_spec f).1 bs).mp passes
    refine ⟨bs,passes,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c used
    obtain ⟨tried,hit⟩ := known c used
    exact learnThreeSAT_preserves hit fit
  · rintro ⟨bs,passes,_⟩
    exact (learnThreeSAT_exact f).mp ⟨bs,passes⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives
