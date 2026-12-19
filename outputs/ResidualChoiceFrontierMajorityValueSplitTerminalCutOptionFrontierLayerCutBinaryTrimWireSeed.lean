import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutWiresNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.WireSeed

open SignedSharing (Form Triple Source rowHolds)
open Merge (Edges)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1450000

def equalityRow (e : Link) : Triple := (e.1,e.2,e.2)

def enrich (q : Query) : Query := (q.1 ++ (Wires.wires q.1).map equalityRow,q.2)

theorem enrich_models (q : Query) (a : Nat → Bool) : Source (enrich q).1 a ↔ Source q.1 a := by
  constructor
  · exact fun model t used => model t (List.mem_append_left _ used)
  · intro model t used
    rcases List.mem_append.mp used with source | add
    · exact model t source
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp add
      exact .inl (Wires.wires_respected model e he)

theorem enrich_pinned (q : Query) : Pinned (enrich q) ↔ Pinned q := by
  constructor <;> rintro ⟨a,model,hi,lo⟩
  · exact ⟨a,(enrich_models q a).mp model,hi,lo⟩
  · exact ⟨a,(enrich_models q a).mpr model,hi,lo⟩

theorem equality_row_narrow (pins : Ports.Ends) (e : Link) :
    ∃ f, Separator.GroundRows.rowReport pins (equalityRow e) = some f := by
  let f := Separator.GroundRows.rowFormula pins (equalityRow e)
  refine ⟨f,?_⟩
  have narrow : Anchors.narrow f = true := by
    apply Anchors.narrow_exact.mpr
    intro c hc
    obtain ⟨r,whereFrom,rfl⟩ := List.mem_map.mp hc
    rw [Anchors.rowResidual] at whereFrom
    split at whereFrom
    · exact (List.not_mem_nil whereFrom).elim
    · obtain ⟨raw,inRow,used⟩ := List.mem_flatMap.mp whereFrom
      have shape : ∃ p q, raw = [p,q,q] := by
        simp only [Anchors.rowCNF,equalityRow,List.mem_cons,List.not_mem_nil,or_false] at inRow
        rcases inRow with rfl | rfl <;> exact ⟨_,_,rfl⟩
      obtain ⟨p,q,rfl⟩ := shape
      unfold Anchors.clauseResidual at used
      split at used
      · exact (List.not_mem_nil used).elim
      · obtain rfl := List.mem_singleton.mp used
        have bound : ([p,q,q].filter fun l : Literal Nat =>
            (Anchors.colour (Separator.GroundRows.anchorState pins) l.1).isNone).dedup ⊆ [p,q] := by
          intro lit fromFilter
          simpa using (List.mem_filter.mp (List.mem_dedup.mp fromFilter)).1
        exact List.Nodup.length_le_of_subset (List.nodup_dedup _) bound
  simp [Separator.GroundRows.rowReport,← show f = Separator.GroundRows.rowFormula pins (equalityRow e) from rfl,narrow]

theorem seed_respects_wires {q : Query} {a : Nat → Bool}
    (sat : (seed (enrich q)).eval a = true) : Anchors.Respect (Wires.wires q.1) a := by
  intro e used
  obtain ⟨f,certificate⟩ := equality_row_narrow q.2 e
  have occurs : equalityRow e ∈ (enrich q).1 := List.mem_append_right _ (List.mem_map_of_mem used)
  have model := (seed_reads sat).2.2 (equalityRow e) occurs f certificate
  exact model.elim id id

theorem seed_enrich_extends {q : Query} {a : Nat → Bool}
    (sat : (seed (enrich q)).eval a = true) : (seed q).eval a = true := by
  obtain ⟨hi,lo,body⟩ := seed_reads sat
  exact seed_admits hi lo (fun t used f good => body t (List.mem_append_left _ used) f good)

theorem seed_enrich_exact (q : Query) (a : Nat → Bool) :
    (seed (enrich q)).eval a = true ↔ (seed q).eval a = true ∧ Anchors.Respect (Wires.wires q.1) a := by
  constructor
  · exact fun checked => ⟨seed_enrich_extends checked,seed_respects_wires checked⟩
  · rintro ⟨prior,facts⟩
    obtain ⟨hi,lo,body⟩ := seed_reads prior
    apply seed_admits (q := enrich q) hi lo
    intro t appears f narrow
    rcases List.mem_append.mp appears with earlier | added
    · exact body t earlier f narrow
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp added
      exact .inl (facts e he)

theorem previous_deletion_persists {q : Query} {t : Triple}
    (erased : keep q.2 (seed q) t = false) :
    keep (enrich q).2 (seed (enrich q)) t = false := by
  cases verdict : Separator.GroundRows.rowReport q.2 t with
  | some code => simp [keep,verdict] at erased
  | none =>
    change keep q.2 (seed (enrich q)) t = false
    rw [keep,verdict]
    rw [keep,verdict] at erased
    change canFail (seed q) t = false at erased
    apply Bool.eq_false_iff.mpr
    intro withNew
    obtain ⟨a,newModel,fails⟩ := (canFail_exact (seed_width (enrich q)) t).mp withNew
    have withOld := (canFail_exact (seed_width q) t).mpr ⟨a,seed_enrich_extends newModel,fails⟩
    rw [erased] at withOld
    contradiction

def solve (cap : Nat) (q : Query) : Option Bool :=
  match Components.solve cap (trim (enrich q)) with
  | some b => some b
  | none => BinaryTrim.solve cap q

theorem solve_sound {cap : Nat} {q : Query} {b : Bool} (hit : solve cap q = some b) :
    b = true ↔ Pinned q := by
  cases out : Components.solve cap (trim (enrich q)) with
  | none => exact BinaryTrim.solve_sound (by simpa [solve,out] using hit)
  | some value =>
    have eq : value = b := by simpa [solve,out] using hit
    rw [← eq]
    exact ((Components.solve_sound out).trans (trim_pinned (enrich q))).trans (enrich_pinned q)

theorem retains {cap : Nat} {q : Query} {b : Bool} (old : BinaryTrim.solve cap q = some b) : solve cap q = some b := by
  cases out : Components.solve cap (trim (enrich q)) with
  | none => simpa [solve,out] using old
  | some value =>
    have sound := ((Components.solve_sound out).trans (trim_pinned (enrich q))).trans (enrich_pinned q)
    have same := Bool.eq_iff_iff.mpr (sound.trans (BinaryTrim.solve_sound old).symm)
    simp [solve,out,same]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.WireSeed
