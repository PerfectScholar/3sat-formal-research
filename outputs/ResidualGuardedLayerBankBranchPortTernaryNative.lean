import ResidualGuardedLayerBankBranchPortTernaryBridge
import ResidualGuardedLayerBankBranchPortNative

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime DistinctSupports
open SameScopeTrim (value value_poly)

set_option maxHeartbeats 1850000

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encList N
private abbrev W := encList B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encodeQuery
private abbrev E := encPair Q V
private abbrev J := encPair R O
private abbrev T := encList J
abbrev encTables := encList T
def encTableImage : TableImage ↪ List Bool := (Function.Embedding.subtype _).trans encTables

private theorem forbid_poly : ComputableInPolyTime (fun p : Names × Word => forbid p.1 p.2)
    (encPair V W) R := by
  let arg := encPair V W
  let record := (snd arg N).prod (bool_not.comp value_poly)
  have time := mapWithInput (f := fun (p : Names × Word) v => (v,!value p.1 p.2 v)) (fst V W) record
  exact time.of_enc_eq (fun p => by simp [forbid,pins,opposite,List.map_map,Function.comp_def])

theorem table3_poly : ComputableInPolyTime table3 E T := by
  let ns := (fst E W).snd'
  let denied := forbid_poly.comp (ns.prod (snd E W))
  exact mapWithInput (f := fun (p : Request) w => (forbid p.2 w,probe 0 p w))
    ((ClosedComponentSqueeze.assignments_poly 3).comp (snd Q V)) (denied.prod (probe_poly 0))

theorem panel_poly : ComputableInPolyTime panel C E :=
  Bank.encode_poly.prod (CNF.computableInPolyTime_distinctVars N)

theorem summaries_poly : ComputableInPolyTime summaries C encTables :=
  (map table3_poly).comp (interfaces_poly.comp panel_poly)

theorem vetoRows_poly : ComputableInPolyTime vetoRows encTables C := by
  let missing := filter (beq (snd R O) (const (some false)))
  let rows := (map (fst R O)).comp missing
  let uniq := (AutarkyProfile.dedup_poly R).comp rows
  exact flatMapWithInput (f := fun (_ : List Table) t => (upper t).dedup) id'
    (uniq.comp (snd encTables T))

def liftTables (f : CNF Nat) : TableImage :=
  ⟨summaries (SupportBlindReduction.reduceThreeSAT f),_,SupportBlindReduction.reduceThreeSAT_shape f,rfl⟩

attribute [local irreducible] summaries SupportBlindReduction.reduceThreeSAT in
theorem liftTables_poly : ComputableInPolyTime liftTables C encTableImage := by
  let code := summaries_poly.comp SupportBlindReduction.reduceThreeSAT_poly
  exact code.of_enc_eq (fun f => by
    change encTables (liftTables f).1 = encTables (summaries (SupportBlindReduction.reduceThreeSAT f))
    rfl)

theorem liftTables_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ liftTables f ∈ VetoSAT := by
  change f ∈ ThreeSAT ↔ (vetoRows (summaries (SupportBlindReduction.reduceThreeSAT f))).Satisfiable
  rw [recovers_source (SupportBlindReduction.reduceThreeSAT_shape f)]
  exact (SupportBlindReduction.reduceThreeSAT_correct f).trans
    ((and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f)))

theorem table_complete : NPComplete encTableImage VetoSAT := by
  have forward : PolyTimeReducible C encTableImage ThreeSAT VetoSAT := ⟨liftTables,liftTables_poly,liftTables_exact⟩
  have project : ComputableInPolyTime (fun g : TableImage => vetoRows g.1) encTableImage C := by
    obtain ⟨d,e,code⟩ := vetoRows_poly.exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encTableImage C VetoSAT ThreeSAT := by
    refine ⟨fun g => vetoRows g.1,project,?_⟩
    intro g
    obtain ⟨f,shape,eq⟩ := g.2
    change (vetoRows g.1).Satisfiable ↔ (∀ r ∈ vetoRows g.1,r.length ≤ 3) ∧ (vetoRows g.1).Satisfiable
    rw [eq,recovers_source shape]
    exact (and_iff_right (fun r h => Nat.le_of_eq (shape.1 r h).1)).symm
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans forward⟩

theorem P_eq_NP_of_table_decider (judge : TableImage → Bool)
    (time : ComputableInPolyTime judge encTableImage B) (exactAnswer : ∀ t,judge t = true ↔ t ∈ VetoSAT)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (judge ∘ liftTables) (time.comp liftTables_poly)
    (fun f => (exactAnswer (liftTables f)).trans (liftTables_exact f).symm) enc

theorem P_eq_NP_of_binary_combiner (combine : TableImage → CNF Nat)
    (time : ComputableInPolyTime combine encTableImage C) (width : ∀ ts,Binary (combine ts))
    (correct : ∀ ts,(combine ts).Satisfiable ↔ ts ∈ VetoSAT) {Input : Type} (enc : Input ↪ List Bool) :
    P enc = NP enc := by
  apply P_eq_NP_of_table_decider (TwoSAT.solve ∘ combine) (TwoSAT.computableInPolyTime_solve.comp time) _ enc
  intro ts
  exact (TwoSAT.solve_eq_true_iff _).trans ((and_iff_right (width ts)).trans (correct ts))

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary
