import ResidualHornPairSaturation
import ResidualHornPairNative
import ResidualUniqueAutarky

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (Edge Mark encMark encMarks encEdges)

abbrev encSatState := encPair encCNF encBool
private abbrev encRound := encPair encCNF encEdges

private theorem mark_length_le {f g : CNF Nat} (names : g.vars ⊆ f.vars)
    {r : Clause Nat} (hr : r ∈ g) (l : Mark) (hl : l ∈ r) :
    (encMark l).length ≤ (encCNF f).length := by
  obtain ⟨v,b⟩ := l
  obtain ⟨old,ho,sign,hit⟩ := CNF.mem_vars.mp (names (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩))
  have same : (encMark (v,b)).length = (encMark (v,sign)).length := by
    change (encPair encNat encBool (v,b)).length = (encPair encNat encBool (v,sign)).length
    simp only [length_encPair,encBool_apply,List.length_singleton]
  calc
    (encMark (v,b)).length = (encMark (v,sign)).length := same
    _ ≤ (encMarks old).length := SizedListEncoding.length_elem_le (encL := encMarks) old _ hit
    _ ≤ (encCNF f).length := SizedListEncoding.length_elem_le (encL := encList encMarks) f old ho

private theorem formula_length_bound (g : CNF Nat) (b : Nat)
    (marks : ∀ r ∈ g, ∀ l ∈ r, (encMark l).length ≤ b) :
    (encCNF g).length ≤ (4*b+2)*g.vars.length+g.length := by
  induction g with
  | nil => simp [encCNF,CNF.vars]
  | cons row rest ih =>
    have head := length_encList_le encMark row (marks row (by simp))
    have tail := ih (fun r hr => marks r (List.mem_cons_of_mem _ hr))
    change (encList encMarks (row::rest)).length ≤ _
    rw [encList_cons,List.length_append,length_frame]
    have occurrences : (CNF.vars (row::rest)).length = row.length+(CNF.vars rest).length := by
      simp [CNF.vars]
    rw [occurrences,List.length_cons]
    change 2*(encMarks row).length+1+(encCNF rest).length ≤
      (4*b+2)*(row.length+(CNF.vars rest).length)+(rest.length+1)
    calc
      _ ≤ 2*(row.length*(2*b+1))+1+((4*b+2)*(CNF.vars rest).length+rest.length) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 head) 1) tail
      _ = _ := by ring

private def stateCap (f : CNF Nat) : Nat :=
  let n := (encCNF f).length
  2*((4*n+2)*n+n)+2

theorem formula_encoding_from_names {f g : CNF Nat} (names : g.vars ⊆ f.vars) :
    (encCNF g).length ≤ (4*(encCNF f).length+2)*g.vars.length+g.length :=
  formula_length_bound g _ (fun _ hr l hl => mark_length_le names hr l hl)

theorem formula_encoding_bound {f g : CNF Nat} (h : RoundBound f g) :
    (encCNF g).length ≤ (4*(encCNF f).length+2)*(encCNF f).length+(encCNF f).length := by
  have occ := h.occurrences.trans (SAT.length_vars_le f)
  have rows : f.length ≤ (encCNF f).length :=
    SizedListEncoding.length_le (encA := encMarks) (encL := encList encMarks) f
  exact (formula_encoding_from_names h.names).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ occ) (h.rows.trans rows))

private theorem stateCap_poly : PolyBounded (fun f => (encCNF f).length) stateCap :=
  (PolyBounded.const 2 |>.mul
    (((PolyBounded.const 4 |>.mul .self).add (.const 2) |>.mul .self).add .self)).add (.const 2)

private theorem state_size {f : CNF Nat} {s : SatState} (h : RoundBound f s.1) :
    (encSatState s).length ≤ stateCap f := by
  rw [encSatState,length_encPair]
  simp only [encBool_apply,List.length_singleton,stateCap]
  have := formula_encoding_bound h
  omega

theorem clean_poly : ComputableInPolyTime clean encCNF encCNF := by
  change ComputableInPolyTime (List.map List.dedup) (encList encMarks) (encList encMarks)
  exact map (AutarkyProfile.dedup_poly encMark)

set_option maxHeartbeats 800000 in
private theorem round_poly : ComputableInPolyTime round encRound encSatState := by
  let forms := fst encCNF encEdges
  let edges := snd encCNF encEdges
  have empty : ComputableInPolyTime (fun p : CNF Nat × List Edge => p.2.isEmpty) encRound encBool := by
    apply (decide_eq' ((length_list ParityReach.encEdge).comp edges) (const 0)).of_enc_eq
    rintro ⟨f,es⟩
    cases es <;> rfl
  have finish : ComputableInPolyTime (fun p : CNF Nat × List Edge => (p.1,true)) encRound encSatState :=
    forms.prod (const true)
  have merge : ComputableInPolyTime
      (fun p : CNF Nat × List Edge =>
        (clean (SignedPropagationSubstitution.rewrite (assignmentAt p.1 p.2) p.1),false))
      encRound encSatState :=
    (clean_poly.comp quotientWith_poly).prod (const false)
  exact (empty.ite finish merge).of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 800000 in
theorem nextWith_poly {extract : EdgeExtractor} (extract_poly : ComputableInPolyTime extract encCNF encEdges) :
    ComputableInPolyTime (nextWith extract) encSatState encSatState := by
  let forms := fst encCNF encBool
  have query : ComputableInPolyTime (fun s : SatState => (s.1,extract s.1)) encSatState encRound :=
    forms.prod (extract_poly.comp forms)
  exact ((snd encCNF encBool).ite id' (round_poly.comp query)).of_enc_eq (fun _ => rfl)

theorem next_poly : ComputableInPolyTime next encSatState encSatState :=
  nextWith_poly evidence_poly

set_option maxHeartbeats 800000 in
theorem runWith_poly {extract : EdgeExtractor} (extract_poly : ComputableInPolyTime extract encCNF encEdges) :
    ComputableInPolyTime (runWith extract) encCNF encCNF := by
  have count : ComputableInPolyTime (fun f : CNF Nat => f.numVars) encCNF encUnary :=
    ((length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)).of_enc_eq
      (fun f => congrArg encUnary (CNF.length_distinctVars f).symm)
  have init : ComputableInPolyTime (fun f : CNF Nat => (f,false)) encCNF encSatState :=
    id'.prod (const false)
  have iter := (iterate_spec count init (nextWith_poly extract_poly) (fun f _ s => RoundBound f s.1)
    (fun f => .refl f) (fun _ _ s _ h => h.trans (nextWith_bound extract s)) stateCap_poly
    (fun _ _ _ _ h => state_size h)).1
  exact ((fst encCNF encBool).comp iter).of_enc_eq (fun _ => rfl)

theorem run_poly : ComputableInPolyTime run encCNF encCNF :=
  runWith_poly evidence_poly

theorem run_threeSAT_iff {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    run f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change ((∀ r ∈ run f, r.length ≤ 3) ∧ (run f).Satisfiable) ↔
    ((∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable)
  exact ⟨fun h => ⟨width,(run_sat f).mp h.2⟩,
    fun h => ⟨run_width f 3 width,(run_sat f).mpr h.2⟩⟩

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.formula_encoding_bound
#print axioms CanonicalResidual.HornPair.run_poly
#print axioms CanonicalResidual.HornPair.run_threeSAT_iff
