import ResidualImplicationSyndromeScaffoldTriangleCellSparse
import ResidualImplicationSyndromeScaffoldTriangleCellNative
import ResidualImplicationSyndromeScaffoldZeroSums

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Barrier (Triple triple render)
open ModThreeDense (F)
open Differences (Entry entries)
open Differences.ZeroSums (bankFor links)
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

set_option maxHeartbeats 1900000
set_option maxRecDepth 14500

private def readyBank (ts : List Triple) : List Entry :=
  let p := recover (render (expand ts))
  let q := compile p
  entries (columns p) (ModThreeDense.Signatures.trace q.width q.rows)

private theorem recovered_exact (ts : List Triple) (a : Nat → F) :
    Models (recover (render (expand ts))) a ↔ Models (expand ts) a := by
  unfold Models
  exact forall_congr' fun t => imp_congr ((recover_render (expand ts) t)) Iff.rfl

private theorem ready_exact (ts : List Triple) :
    bankFor (render (expand ts)) = some (readyBank ts) := by
  let p := recover (render (expand ts))
  have width : ModThreeDense.Width (compile p).width (compile p).rows := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    exact List.length_map _
  obtain ⟨a,model,_⟩ := modular_model ts (fun _ => 0) (fun _ => 0) (fun _ => 0)
  have yes : compatible p = true := (compatible_exact p).mpr ⟨a,(recovered_exact ts a).mpr model⟩
  change ModThreeDense.decide (compile p) = true at yes
  change (ModThreeDense.Signatures.prepare (compile p)).map (entries (columns p)) = _
  rw [ModThreeDense.Signatures.prepare_exact _ width,ite_eq_left yes]
  rfl

private theorem read_value {ts : List Triple} {e : Entry} (he : e ∈ readyBank ts)
    {a : Nat → F} (model : Models (expand ts) a) :
    ModThreeDense.value e.2 ((columns (recover (render (expand ts)))).map a) = a e.1 :=
  Differences.ZeroSums.entry_value ((recovered_exact ts a).mpr model) he

private theorem read_width {ts : List Triple} {e : Entry} (he : e ∈ readyBank ts) :
    e.2.coeffs.length = (columns (recover (render (expand ts)))).length := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
  rw [ModThreeDense.Signatures.signature_exact,ModThreeDense.Signatures.normal_length,
    ModThreeDense.Signatures.trace_length]
  rfl

private theorem equal_words_offset {ts : List Triple} {x y : Entry} (hx : x ∈ readyBank ts)
    (hy : y ∈ readyBank ts) (same : x.2.coeffs = y.2.coeffs) {a : Nat → F}
    (model : Models (expand ts) a) : a x.1 - a y.1 = Differences.offset x y := by
  rw [← read_value hx model,← read_value hy model]
  simp only [ModThreeDense.value,same,Differences.offset]
  ring

private theorem distinct_words {ts : List Triple} (shape : Barrier.Distinct ts)
    {x y : Entry} (hx : x ∈ readyBank ts) (hy : y ∈ readyBank ts) (different : x.1 ≠ y.1) :
    x.2.coeffs ≠ y.2.coeffs := by
  intro same
  exact Sparse.no_fixed_difference shape different (Differences.offset x y)
    (fun _ model => equal_words_offset hx hy same model)

private theorem report_empty {ts : List Triple} (shape : Barrier.Distinct ts)
    {x y : Entry} (hx : x ∈ readyBank ts) (hy : y ∈ readyBank ts) : Differences.report x y = [] := by
  by_cases same : x.2.coeffs = y.2.coeffs
  · have labels : x.1 = y.1 := by
      by_contra different
      exact distinct_words shape hx hy different same
    obtain ⟨a,model,_⟩ := modular_model ts (fun _ => 0) (fun _ => 0) (fun _ => 0)
    have h := equal_words_offset hx hy same model
    have zero : Differences.offset x y = 0 := by simpa [labels] using h.symm
    simp [Differences.report,zero]
  · simp [Differences.report,same]

private theorem link_empty {ts : List Triple} (shape : Barrier.Distinct ts)
    {x y z : Entry} (hx : x ∈ readyBank ts) (hy : y ∈ readyBank ts) (hz : z ∈ readyBank ts) :
    Differences.ZeroSums.link x y z = [] := by
  unfold Differences.ZeroSums.link
  split
  · rename_i picked
    have ⟨⟨⟨xy,xz⟩,_⟩,zero⟩ :
        ((x.1 ≠ y.1 ∧ x.1 ≠ z.1) ∧ y.1 ≠ z.1) ∧ Differences.ZeroSums.zeroSum x.2 y.2 z.2 = true := by
      simpa using picked
    exfalso
    apply Sparse.no_ternary_zero shape xy xz
    intro a model
    let values := (columns (recover (render (expand ts)))).map a
    have len : values.length = x.2.coeffs.length := (List.length_map _).trans (read_width hx).symm
    have result := (Differences.ZeroSums.zeroSum_exact ((read_width hx).trans (read_width hy).symm)
      ((read_width hx).trans (read_width hz).symm)).mp zero values len
    rwa [read_value hx model,read_value hy model,read_value hz model] at result
  · rfl

/-- Both executable modular learners return no deductions on the expanded raw CNF. -/
def NoModularDeduction (f : CNF Nat) : Prop :=
  ∃ bank, bankFor f = some bank ∧ Differences.units bank = [] ∧ links bank = []

theorem expand_noDeduction {ts : List Triple} (shape : Barrier.Distinct ts) :
    NoModularDeduction (render (expand ts)) := by
  refine ⟨readyBank ts,ready_exact ts,?_,?_⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    obtain ⟨x,hx,left⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hl)
    obtain ⟨y,hy,right⟩ := List.mem_flatMap.mp left
    simp [report_empty shape hx hy] at right
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    obtain ⟨x,hx,left⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hl)
    obtain ⟨y,hy,middle⟩ := List.mem_flatMap.mp left
    obtain ⟨z,hz,right⟩ := List.mem_flatMap.mp middle
    simp [link_empty shape hx hy hz] at right

theorem expand_pair_coefficients {ts : List Triple} (shape : Barrier.Distinct ts) :
    ∃ bank, bankFor (render (expand ts)) = some bank ∧
      ∀ x ∈ bank, ∀ y ∈ bank, x.1 ≠ y.1 → x.2.coeffs ≠ y.2.coeffs :=
  ⟨readyBank ts,ready_exact ts,fun _ hx _ hy ne => distinct_words shape hx hy ne⟩

theorem learn_empty_of_noDeduction {f : CNF Nat} (fixed : NoModularDeduction f) :
    Differences.learn f = some [] := by
  obtain ⟨bank,ready,noUnits,_⟩ := fixed
  rw [← Differences.ZeroSums.bank_units,ready,Option.map_some,noUnits]

theorem differences_entry_fixed {f : CNF Nat} (fixed : NoModularDeduction f) (k cap : Nat) :
    Differences.decideCNF k cap f = Periods.decideCNF k cap f := by
  rw [Differences.decideCNF,learn_empty_of_noDeduction fixed]
  rfl

private theorem render_cleanVars {ts : List Triple} (shape : Barrier.Distinct ts)
    {r : Clause Nat} (used : r ∈ render ts) : (r.map Prod.fst).Nodup := by
  rcases List.mem_append.mp used with parity | binary
  · obtain ⟨⟨x,y,z⟩,usedTriple,inRow⟩ := List.mem_flatMap.mp parity
    have nd := shape (x,y,z) usedTriple
    simp [AffineCertificate.rows,Barrier.gate] at inRow
    rcases inRow with rfl | rfl | rfl | rfl <;> exact nd
  · obtain ⟨x,y,ne,rfl⟩ := Barrier.edges_shape shape r binary
    simp [Barrier.edge,ne]

private theorem no_complementary {r : Clause Nat} (shape : (r.map Prod.fst).Nodup) :
    SignedPropagationSubstitution.tautology r = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨l,hl,op⟩ := List.any_eq_true.mp h
  have opposite : PropagationRepair.opposite l ∈ r := List.contains_iff_mem.mp op
  have eq : l = PropagationRepair.opposite l := List.inj_on_of_nodup_map shape hl opposite rfl
  obtain ⟨v,b⟩ := l
  cases b <;> simp [PropagationRepair.opposite] at eq

theorem render_contract_identity {ts : List Triple} (shape : Barrier.Distinct ts)
    {bank : List Entry} (empty : links bank = []) :
    Differences.ZeroSums.contract bank (render ts) = render ts := by
  have plan : SignedQuotient.buildPlan (Differences.ZeroSums.board bank) = [] := by
    unfold Differences.ZeroSums.board
    rw [empty]
    rfl
  have rename : SignedPropagationSubstitution.rename (CommonQuotient.lookup []) =
      (id : Literal Nat → Literal Nat) := by
    funext l
    cases l
    rfl
  have keep : (render ts).filter (fun r => !SignedPropagationSubstitution.tautology r) = render ts :=
    List.filter_eq_self.mpr fun _ used => by simp [no_complementary (render_cleanVars shape used)]
  rw [Differences.ZeroSums.contract,plan,SignedQuotient.contract,SignedPropagationSubstitution.rewrite,rename]
  simp only [List.map_id,List.map_id',keep,HornPair.clean]
  calc
    (render ts).map List.dedup = (render ts).map id :=
      List.map_congr_left fun _ used =>
        List.dedup_eq_self.mpr (List.Nodup.of_map _ (render_cleanVars shape used))
    _ = render ts := List.map_id _

theorem expand_entry_fixed {ts : List Triple} (shape : Barrier.Distinct ts) (k cap : Nat) :
    Differences.ZeroSums.decideCNF k cap (render (expand ts)) =
      Periods.decideCNF k cap (render (expand ts)) := by
  obtain ⟨bank,ready,noUnits,noLinks⟩ := expand_noDeduction shape
  have id := render_contract_identity (expand_distinct ts) noLinks
  rw [Differences.ZeroSums.decideCNF,ready,Option.elim_some,Differences.ZeroSums.finish,id,noUnits]
  cases answer : Periods.decideCNF k cap (render (expand ts)) <;>
    simp [Differences.finish,Differences.clash,answer]

private theorem source_distinct (f : CNF Nat) : Barrier.Distinct (Hardness.source f) := by
  intro t used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨w,nd⟩ := exactClauses_toPositiveOneInExactThreeSATThree f r hr
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp w
  exact nd

theorem image_noDeduction (f : CNF Nat) : NoModularDeduction (image f) :=
  expand_noDeduction (source_distinct f)

theorem image_entry_fixed (f : CNF Nat) (k cap : Nat) :
    Differences.ZeroSums.decideCNF k cap (image f) = Periods.decideCNF k cap (image f) :=
  expand_entry_fixed (source_distinct f) k cap

def NoDeductionSAT : Set (CNF Nat) :=
  {f | Barrier.Fixed (Grounded.prepareCNF f) ∧ NoModularDeduction f ∧ f ∈ ThreeSAT}

theorem noDeduction_reduction : PolyTimeReducible encCNF encCNF ThreeSAT NoDeductionSAT :=
  ⟨image,image_poly,fun f => ⟨fun sat =>
    ⟨image_fixed f,image_noDeduction f,⟨Barrier.render_width _,(image_exact f).mpr sat⟩⟩,
    fun sat => (image_exact f).mp sat.2.2.2⟩⟩

theorem noDeduction_npHard : NPHard encCNF NoDeductionSAT := ThreeSAT_npHard.trans noDeduction_reduction

theorem P_eq_NP_of_noDeduction_solver (ask : CNF Nat → Bool)
    (cost : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f, Barrier.Fixed (Grounded.prepareCNF f) → NoModularDeduction f →
      (ask f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ image) (cost.comp image_poly)
    (fun f => (correct _ (image_fixed f) (image_noDeduction f)).trans (image_exact f)) enc

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell
