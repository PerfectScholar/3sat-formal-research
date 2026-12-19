import ResidualCyclicWindowRecovery
import ResidualCyclicWindowTransferNative
import ResidualCommonNeighborOddRepairBound

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CyclicWindow (inspect inspect_poly)

set_option maxRecDepth 22500
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev D := encPair E U
private abbrev Es := encList E
private abbrev ScoresCode := encList D
private abbrev NavCode := encPair Ns Es
private abbrev Trail := encPair E Ns
private abbrev Walk := encPair NavCode E
private abbrev OrdersCode := encList Ns
private abbrev O := encOption B

theorem links_poly : ComputableInPolyTime links C Es := by
  let q := fst C D
  let d := snd C D
  let score4 := beq d.snd' (const 4)
  let active := adjacent_poly.comp (q.prod d.fst')
  let good := bool_and' active score4
  let keep := filterWithInput (test := fun (f : Formula) (p : Edge × Nat) => adjacent f p.1.1 p.1.2 && (p.2 == 4))
    scores_poly good
  exact ((map (fst E U)).comp keep).of_enc_eq (fun f => by simp [links])

private theorem next_vertex_poly :
    ComputableInPolyTime (fun p : Nav × Edge => nextVertex p.1 p.2) Walk N := by
  let p := fst Walk N
  let w := snd Walk N
  let named := contains p.fst'.snd' (p.snd'.snd'.prod w)
  let chosen := findWithInput (test := fun (q : Nav × Edge) w => (w != q.2.1) && q.1.2.contains (q.2.2,w))
    (fst NavCode E).fst' (bool_and' (bne w p.snd'.fst') named)
  exact optionGetDWithInput chosen (snd NavCode E).snd'

private theorem advance_poly :
    ComputableInPolyTime (fun p : Nav × TraceState => advance p.1 p.2) (encPair NavCode Trail) Trail := by
  let s := snd NavCode Trail
  let pair := s.fst'
  let next := next_vertex_poly.comp ((fst NavCode Trail).prod pair)
  exact (pair.snd'.prod next).prod (cons' pair.fst' s.snd')

private theorem next_vertex_range (nav : Nav) (e : Edge) :
    nextVertex nav e ∈ nav.1 ∨ nextVertex nav e = e.2 := by
  unfold nextVertex
  cases found : nav.1.find? (fun w => (w != e.1) && nav.2.contains (e.2,w)) with
  | none => exact Or.inr rfl
  | some w => exact Or.inl (List.mem_of_find?_eq_some found)

private def pool (p : Nav × Edge) : List Nat := p.2.1 :: p.2.2 :: p.1.1

private def walk_bound (p : Nav × Edge) : Nat :=
  let bits := (Walk p).length
  8*(bits+1)+bits*(2*bits+1)

private theorem pool_bits {p : Nav × Edge} {v : Nat} (used : v ∈ pool p) : (N v).length ≤ (Walk p).length := by
  simp only [pool,List.mem_cons] at used
  rcases used with rfl | rfl | found
  · exact (length_le_encPair_left N N p.2).trans (length_le_encPair_right NavCode E p)
  · exact (length_le_encPair_right N N p.2).trans (length_le_encPair_right NavCode E p)
  · exact (SizedListEncoding.length_elem_le (encL := Ns) _ _ found).trans
      ((length_le_encPair_left Ns Es p.1).trans (length_le_encPair_left NavCode E p))

private theorem walk_poly :
    ComputableInPolyTime (fun p : Nav × Edge => (advance p.1)^[p.1.1.length] (p.2,[])) Walk Trail := by
  let first := (snd NavCode E).prod (const (encOut := Ns) [])
  let count := (length_list N).comp (fst NavCode E).fst'
  have small : PolyBounded (fun p : Nav × Edge => (Walk p).length) walk_bound := by
    have input := (PolyBounded.self : PolyBounded (fun p : Nav × Edge => (Walk p).length) _)
    exact ((PolyBounded.const 8).mul (input.add (.const 1))).add
      (input.mul (((PolyBounded.const 2).mul input).add (.const 1)))
  exact (iterateWith_spec (fst NavCode E) count first advance_poly
    (fun p i s => s.1.1 ∈ pool p ∧ s.1.2 ∈ pool p ∧ s.2 ⊆ pool p ∧ s.2.length = i)
    (fun _ => ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,List.nil_subset _,rfl⟩)
    (fun p i s _ h => by
      obtain ⟨prev,now,kept,len⟩ := h
      refine ⟨now,?_,List.cons_subset.mpr ⟨prev,kept⟩,by simp [advance,len]⟩
      exact (next_vertex_range p.1 s.1).elim
        (fun named => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ named))
        (fun eq => by change nextVertex p.1 s.1 ∈ pool p; rw [eq]; exact now)) small
    (fun p i s allowed h => by
      have old := pool_bits h.1
      have current := pool_bits h.2.1
      have out := length_encList_le N s.2 (fun v hv => pool_bits (h.2.2.1 hv))
      rw [h.2.2.2] at out
      have raw : p.1.1.length ≤ (Walk p).length :=
        (SizedListEncoding.length_le (encA := N) (encL := Ns) p.1.1).trans
          ((length_le_encPair_left Ns Es p.1).trans (length_le_encPair_left NavCode E p))
      have fit := out.trans (Nat.mul_le_mul_right _ (allowed.trans raw))
      change (Ns s.2).length ≤ _ at fit
      change (encPair E Ns s).length ≤ 8*((Walk p).length+1)+(Walk p).length*(2*(Walk p).length+1)
      rw [length_encPair,length_encPair]
      omega)).1

theorem order_from_poly : ComputableInPolyTime (fun p : Nav × Edge => orderFrom p.1 p.2) Walk Ns :=
  (listReverseWithInput (snd E Ns)).comp walk_poly

private theorem seeds_poly : ComputableInPolyTime seeds NavCode Es := by
  let known := fst Ns Es
  let start := listHeadDWithInput known (const 0)
  let edge := (start.comp (fst NavCode N)).prod (snd NavCode N)
  let allowed := contains (fst NavCode N).snd' edge
  let selected := filterWithInput (test := fun nav v => nav.2.contains (nav.1.headD 0,v)) known allowed
  exact mapWithInput (f := fun (nav : Nav) v => (nav.1.headD 0,v)) selected edge

private theorem orders_poly : ComputableInPolyTime orders NavCode OrdersCode :=
  mapWithInput (f := orderFrom) seeds_poly order_from_poly

theorem proposed_poly : ComputableInPolyTime proposed C OrdersCode :=
  orders_poly.comp ((CNF.computableInPolyTime_distinctVars N).prod links_poly)

private theorem find_verdict {α : Type} (xs : List α) (check : α → Option Bool) :
    ((xs.map check).find? Option.isSome).getD none = xs.findSome? check := by
  induction xs with
  | nil => rfl
  | cons v tail ih =>
    cases h : check v with
    | none => simpa only [List.map_cons,List.find?_cons,List.findSome?_cons,h,Option.isSome] using ih
    | some b => simp only [List.map_cons,List.find?_cons,List.findSome?_cons,h,Option.isSome,Option.getD_some]

theorem cycleProbe_poly : ComputableInPolyTime cycleProbe C O := by
  let checks := mapWithInput (f := inspect) proposed_poly inspect_poly
  let found := findWithInput (test := fun (_ : Formula) b => b.isSome) checks (optionIsSome (snd C O))
  exact (optionGetDWithInput found (const none)).of_enc_eq (fun f => congrArg O (find_verdict (proposed f) (inspect f)).symm)

def cycleSolve (tailCap : Nat) (f : Formula) : Option Bool :=
  (cycleProbe f).orElse (fun _ => contextSolve tailCap f)

theorem cycleSolve_exact {tailCap : Nat} {f : Formula} {b : Bool}
    (found : cycleSolve tailCap f = some b) : b = true ↔ f.Satisfiable := by
  cases first : cycleProbe f with
  | none => exact contextSolve_exact (by simpa [cycleSolve,first] using found)
  | some a => exact cycleProbe_exact (first.trans (by simpa [cycleSolve,first] using found))

theorem cycleSolve_poly (tailCap : Nat) : ComputableInPolyTime (cycleSolve tailCap) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly cycleProbe_poly (contextSolve_poly tailCap)

theorem cycleSolve_preserves {tailCap : Nat} {f : Formula} {b : Bool}
    (old : contextSolve tailCap f = some b) : cycleSolve tailCap f = some b := by
  cases first : cycleProbe f with
  | none => simpa [cycleSolve,first] using old
  | some a =>
    have same := Bool.eq_iff_iff.mpr ((cycleProbe_exact first).trans (contextSolve_exact old).symm)
    simp [cycleSolve,first,same]

def cycleDecision (tailCap : Nat) (f : Formula) : Bool :=
  FiveBoundary.widthCheck f && (cycleSolve tailCap f).getD false

theorem cycle_P_eq_NP_of_total_ternary {tailCap : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f,row.length ≤ 3) → ∃ answer,cycleSolve tailCap f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (cycleDecision tailCap) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (cycleSolve_poly tailCap) (const false))
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨cycleDecision tailCap,time,fun f => ?_⟩
  change ((∀ row ∈ f,row.length ≤ 3) ∧ f.Satisfiable) ↔ cycleDecision tailCap f = true
  by_cases valid : ∀ row ∈ f,row.length ≤ 3
  · obtain ⟨b,found⟩ := total f valid
    rw [and_iff_right valid]
    simpa [cycleDecision,(FiveBoundary.widthCheck_exact f).mpr valid,found] using (cycleSolve_exact found).symm
  · have bad : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [cycleDecision,valid,bad]

theorem cycleSolve_presentation_total {n : Nat} {ren : Nat ↪ Nat} {f : Formula} (tailCap : Nat)
    (wide : 14 ≤ n) (source : Presentation ren (circulant n) f) :
    ∃ b, cycleSolve tailCap f = some b := by
  obtain ⟨b,picked⟩ := cycleProbe_layout_total (layout_of_presentation wide source)
  exact ⟨b,by simp [cycleSolve,picked]⟩

private theorem presentation_refl (f : Formula) : Presentation (Function.Embedding.refl Nat) f f := by
  have perm (r : Clause Nat) : (r.relabel (Function.Embedding.refl Nat)).Perm r := by
    have unchanged : r.relabel (Function.Embedding.refl Nat) = r := by
      unfold Clause.relabel
      calc
        _ = r.map id := List.map_congr_left (fun l _ => by cases l; rfl)
        _ = r := by simp
    rw [unchanged]
  exact ⟨fun r used => ⟨r,used,perm r⟩,fun r used => ⟨r,used,perm r⟩⟩

theorem cycleSolve_recovers_odd {n : Nat} (tailCap : Nat) (wide : 14 ≤ n) (odd : n%4 = 1) :
    cycleSolve tailCap (circulant n) = some true := by
  obtain ⟨b,found⟩ := cycleSolve_presentation_total tailCap wide (presentation_refl _)
  rw [← (cycleSolve_exact found).mpr (odd_circulant_sat wide odd)]
  exact found

theorem rejects_signed_window :
    inspect (CyclicWindow.states.map (fun s => [(0,s.1),(1,s.2.1),(3,s.2.2)])) [0,1,2,3] = some false := by
  decide

#print axioms links_poly
#print axioms order_from_poly
#print axioms proposed_poly
#print axioms cycleProbe_poly
#print axioms cycleSolve_exact
#print axioms cycleSolve_poly
#print axioms cycleSolve_preserves
#print axioms cycle_P_eq_NP_of_total_ternary
#print axioms cycleSolve_presentation_total
#print axioms cycleSolve_recovers_odd
#print axioms rejects_signed_window

end CanonicalResidual.SettledCutBarriers.CommonNeighbors
