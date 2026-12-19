import ResidualAffineDenialHullFeedbackRun
import ResidualAffinePreparedDenialTerminalNative
import ResidualAffineFrameCompactHullNative
import ResidualAffineSharedEliminationUpdateNative
import ResidualAffinePhaseMaskJointFactorsNative

namespace CanonicalResidual.AffineDenialHullFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PinSummary.ExteriorScope
open AffineSharedElimination.Update (encBook)
open scoped Cslib.Complexity.XORSAT.Dense List

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev Gs := encList G
private abbrev Leaf := encOption C
private abbrev Choice := encPair G Leaf
private abbrev Ps := encList Choice
private abbrev DRow := XORSAT.Dense.encRow
private abbrev Cat := encPair Ns (encList (encPair N DRow))
private abbrev Out := encOption B
private abbrev S := encPair C Gs
private abbrev W := encPair B S

set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

private theorem lower_poly : ComputableInPolyTime (fun p : AffineSharedElimination.Update.Book × XORSAT.System =>
    lower p.1 p.2) (encPair encBook G) G := by
  let src := encPair encBook G
  let p := fst src DRow
  let row := snd src DRow
  have coeffs : ComputableInPolyTime (fun r : XORSAT.Dense.Row => r.coeffs) DRow encBits := by fun_prop
  have rhs : ComputableInPolyTime (fun r : XORSAT.Dense.Row => r.rhs) DRow B := by fun_prop
  let names := Readout.support_poly.comp (p.fst'.fst'.prod (coeffs.comp row))
  have item := encAffineEquation_mk_polyTime N names (rhs.comp row)
  exact mapWithInput (f := fun (p : AffineSharedElimination.Update.Book × XORSAT.System) (r : XORSAT.Dense.Row) =>
    (⟨Readout.support p.1.1 r.coeffs,r.rhs⟩ : AffineEquation Nat))
    AffineSharedElimination.Update.project_poly item

private theorem frame_poly : ComputableInPolyTime frame S G := by
  let prior := AffineFrameConsequences.Compact.build_poly.comp (fst C Gs)
  let var := AffineRows.labels_poly.comp ((flatten E).comp (snd C Gs))
  let visible : ComputableInPolyTime SeedBinary.visible N E :=
    encAffineEquation_mk_polyTime N (cons' id' (cons' id' (const []))) (const false)
  exact listAppend' prior ((map visible).comp var)

private theorem pending_poly : ComputableInPolyTime pending Ps Gs := by
  let present := optionIsSome (snd G Leaf)
  have keep : ComputableInPolyTime (fun p : XORSAT.System × Option (CNF Nat) => p.2.isNone) Choice B :=
    (bool_not.comp present).of_enc_eq (fun ⟨_,o⟩ => by cases o <;> rfl)
  exact (map (fst G Leaf)).comp (filter keep)

private theorem additions_poly : ComputableInPolyTime additions Ps C :=
  AffinePreparedDenialTerminal.packed_poly.comp (map (snd G Leaf))

private theorem consume_poly : ComputableInPolyTime (fun p : CNF Nat × Plan => consume p.1 p.2)
    (encPair C Ps) S := by
  let q := snd C Ps
  exact (listAppend' (fst C Ps) (additions_poly.comp q)).prod (pending_poly.comp q)

theorem initial_poly : ComputableInPolyTime initial Gs S := by
  let item := (id' (encIn := G)).prod SeedBinary.encode_poly
  exact consume_poly.comp ((const (encOut := C) []).prod (map item))

theorem advance_poly : ComputableInPolyTime advance S S := by
  let book := AffineSharedElimination.Update.prepare_poly.comp frame_poly
  let gather := book.prod (snd C Gs)
  let root := encPair encBook Gs
  let args := (fst root G).fst'.prod (snd root G)
  let compile := SeedBinary.encode_poly.comp (lower_poly.comp args)
  let plan := mapWithInput (f := fun (p : AffineSharedElimination.Update.Book × Denials) d =>
    (d,SeedBinary.encode (lower p.1 d))) (snd encBook Gs) ((snd root G).prod compile)
  exact consume_poly.comp ((fst C Gs).prod (plan.comp gather))

theorem tick_poly : ComputableInPolyTime tick W W := by
  let state := snd B S
  let measure := (length_list G).comp (snd C Gs)
  let prepared := state.prod (advance_poly.comp state)
  let prior := measure.comp (fst S S)
  let current := measure.comp (snd S S)
  let result := (beq current prior).prod (snd S S)
  exact (fst B S).ite id' (result.comp prepared)

private def Bounded (ds : Denials) (w : Work) : Prop :=
  Thin w.2.1 ∧ budget w.2 ≤ 4 * ds.length ∧ w.2.2 <+ ds ∧
    w.2.1.vars ⊆ XORSAT.labels ds.flatten

private theorem bounded_begin (ds : Denials) : Bounded ds (begin ds) :=
  ⟨initial_width ds,initial_budget ds,initial_pending ds,initial_scope ds⟩

private theorem bounded_tick {ds : Denials} {w : Work} (ok : Bounded ds w) :
    Bounded ds (tick w) := by
  obtain ⟨width,measure,left,names⟩ := ok
  refine ⟨tick_width width,(tick_budget w).trans measure,(tick_pending w).trans left,?_⟩
  intro v hv
  rcases tick_scope width hv with seen | remaining
  · exact names seen
  · obtain ⟨e,he,part⟩ := XORSAT.mem_labels.mp remaining
    obtain ⟨d,hd,inD⟩ := List.mem_flatten.mp he
    exact XORSAT.mem_labels.mpr ⟨e,List.mem_flatten.mpr ⟨d,left.subset hd,inD⟩,part⟩

private theorem framed_list_bound {α : Type} (enc : α ↪ List Bool) (xs : List α) (cap : Nat)
    (each : ∀ x ∈ xs,(enc x).length ≤ cap) :
    (encList enc xs).length ≤ xs.length * (2 * cap + 1) := by
  induction xs with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    have h := each x List.mem_cons_self
    have tail := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
    rw [encList_cons,List.length_append,length_frame,List.length_cons]
    calc
      _ ≤ (2 * cap + 1) + xs.length * (2 * cap + 1) := by omega
      _ = (xs.length + 1) * (2 * cap + 1) := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]

private theorem name_bits {ds : Denials} {v : Nat} (inDs : v ∈ XORSAT.labels ds.flatten) :
    (N v).length ≤ (Gs ds).length := by
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp inDs
  obtain ⟨d,hd,eq⟩ := List.mem_flatten.mp he
  have fields : (Ns e.vars).length ≤ (E e).length := by
    simpa only [encAffineEquation_apply] using length_le_encPair_left Ns B (e.vars,e.rhs)
  exact (length_le_encList_of_mem N hv).trans
    (fields.trans ((length_le_encList_of_mem E eq).trans (length_le_encList_of_mem G hd)))

private theorem literal_bits {ds : Denials} {f : CNF Nat} (names : f.vars ⊆ XORSAT.labels ds.flatten)
    {r : Clause Nat} (used : r ∈ f) {l : Literal Nat} (hl : l ∈ r) :
    (L l).length ≤ 2 * (Gs ds).length + 2 := by
  have name := name_bits (names (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩))
  change (encPair N B l).length ≤ 2 * (Gs ds).length + 2
  simp only [length_encPair,encBool_apply,List.length_singleton]
  omega

private theorem row_bits {ds : Denials} {f : CNF Nat} (names : f.vars ⊆ XORSAT.labels ds.flatten)
    (width : Thin f) {r : Clause Nat} (used : r ∈ f) :
    (R r).length ≤ 8 * (Gs ds).length + 10 := by
  have cap := framed_list_bound L r (2 * (Gs ds).length + 2) (fun l hl => literal_bits names used hl)
  have length := width r used
  exact cap.trans ((Nat.mul_le_mul_right _ length).trans (by omega))

private def stateSize (ds : Denials) : Nat :=
  let n := (Gs ds).length
  4 + 2 * (4 * n * (16 * n + 21)) + n

private theorem bounded_size {ds : Denials} {w : Work} (ok : Bounded ds w) :
    (W w).length ≤ stateSize ds := by
  obtain ⟨width,measure,left,names⟩ := ok
  have rows : w.2.1.length ≤ 4 * (Gs ds).length := by
    have pre : ds.length ≤ (Gs ds).length := length_le_length_encList G ds
    unfold budget at measure
    omega
  have cap := framed_list_bound R w.2.1 (8 * (Gs ds).length + 10) (fun r hr => row_bits names width hr)
  have formula : (C w.2.1).length ≤ 4 * (Gs ds).length * (16 * (Gs ds).length + 21) := by
    calc
      (C w.2.1).length ≤ w.2.1.length * (2 * (8 * (Gs ds).length + 10) + 1) := cap
      _ = w.2.1.length * (16 * (Gs ds).length + 21) := by
        congr 1
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ rows
  have rest : (Gs w.2.2).length ≤ (Gs ds).length := length_encList_sublist G left
  change (encPair B S w).length ≤ _
  simp only [length_encPair,encBool_apply,List.length_singleton,stateSize]
  omega

private theorem size_poly : PolyBounded (fun ds => (Gs ds).length) stateSize :=
  ((PolyBounded.const 4).add ((PolyBounded.const 2).mul
    (((PolyBounded.const 4).mul .self).mul (((PolyBounded.const 16).mul .self).add (.const 21))))).add .self

theorem trace_poly : ComputableInPolyTime trace Gs W := by
  let fuel := unary_add' (length_list G) (const 1)
  let start := (const (encOut := B) false).prod initial_poly
  exact (iterate_spec fuel start tick_poly (fun ds _ w => Bounded ds w)
    bounded_begin (fun _ _ _ _ active => bounded_tick active) size_poly
    (fun _ _ _ _ active => bounded_size active)).1

theorem decide_poly : ComputableInPolyTime AffineDenialHullFeedback.decide Gs Out := by
  let conflict := (GuardImplicationTable.build_poly.comp (fst C Gs)).fst'
  let empty := (listIsEmpty' G).comp (snd C Gs)
  have inspect_ : ComputableInPolyTime inspect S Out :=
    conflict.ite (const (some false)) (empty.ite (const (some true)) (const none))
  exact inspect_.comp trace_poly.snd'

theorem solve_poly : ComputableInPolyTime (fun p : AffineSharedElimination.Update.Book × CNF Nat => solve p.1 p.2)
    (encPair encBook C) Out := by
  let data := (AffinePreparedDenialTerminal.catalog_poly.comp (fst encBook C)).prod (snd encBook C)
  let branch := AffinePreparedDenialTerminal.covered_poly.ite
    (decide_poly.comp AffinePreparedDenialTerminal.demands_poly) (const none)
  exact branch.comp data

#print axioms initial_poly
#print axioms advance_poly
#print axioms tick_poly
#print axioms trace_poly
#print axioms decide_poly
#print axioms solve_poly

end CanonicalResidual.AffineDenialHullFeedback
