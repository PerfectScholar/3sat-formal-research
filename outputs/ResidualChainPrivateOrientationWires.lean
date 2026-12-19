
import ResidualChainPrivateOrientationRename
import ResidualCNFParityEliminationMatchingOccurrenceSplit

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation.Image

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (checkedSource checkedSource_poly checkedSource_limits checkedSource_exact)
open ConflictTransversal.ClassRelaxation.SeparateRows (spread split part oldPart original wire spread_projects spread_rows)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 730000

private def sourceLiteral (l : Literal Nat) : Literal Nat := (original l.1,l.2)

private def wireLits (i : Nat) : List (Literal Nat) :=
  [(wire i 0,true),(wire i 0,false),(wire i 1,true),(wire i 1,false)]

private theorem split_count (p : Clause Nat × Nat) (width : p.1.length ≤ 3) (l : Literal Nat) :
    ((split p).flatten).count l = (p.1.map sourceLiteral).count l + (wireLits p.2).count l := by
  have all : (oldPart p.1 0 ++ oldPart p.1 1 ++ oldPart p.1 2) = p.1 := by
    rcases p with ⟨r,i⟩
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp only [List.length_cons] at width
      have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
      subst tail
      rfl
  have same := congrArg (fun r : Clause Nat => (r.map (fun q => (original q.1,q.2))).count l) all
  simp only [List.map_append,List.count_append] at same
  change ((split p).flatten).count l = (p.1.map (fun q => (original q.1,q.2))).count l + _
  simp only [split,List.flatten_cons,List.flatten_nil,List.append_nil,List.count_append,wireLits,
    List.count_cons,List.count_nil,part] at *
  omega

private theorem joined_count (ps : List (Clause Nat × Nat))
    (bound : ∀ p ∈ ps, p.1.length ≤ 3) (l : Literal Nat) :
    ((ps.flatMap split).flatten).count l =
      (ps.flatMap (fun p => p.1.map sourceLiteral)).count l +
        (ps.flatMap (fun p => wireLits p.2)).count l := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have now := split_count p (bound p List.mem_cons_self) l
    have later := ih (fun q hq => bound q (List.mem_cons_of_mem _ hq))
    simp only [List.flatMap_cons,List.flatten_append,List.count_append]
    omega

theorem spread_inventory (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    (spread f).flatten.Perm
      ((f.flatten.map sourceLiteral) ++ (f.zipIdx.flatMap (fun p => wireLits p.2))) := by
  have orig : f.zipIdx.flatMap (fun p => p.1.map sourceLiteral) = f.flatten.map sourceLiteral := by
    simp only [List.flatMap_def]
    change ((f.zipIdx.map (List.map sourceLiteral ∘ Prod.fst)).flatten) = _
    rw [← List.map_map,List.zipIdx_map_fst,List.map_flatten]
  apply List.perm_iff_count.mpr
  intro l
  rw [List.count_append,← orig]
  exact joined_count _ (fun _ inRow => width _ (List.fst_mem_of_mem_zipIdx inRow)) l

private theorem original_visible {f : CNF Nat} {v : Nat} (on : v ∈ f.vars)
    (width : ∀ r ∈ f, r.length ≤ 3) : original v ∈ (spread f).vars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp on
  have coord : sourceLiteral (v,b) ∈ (spread f).flatten :=
    (spread_inventory f width).mem_iff.mpr
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨r,hr,hl⟩)))
  obtain ⟨q,hq,atQ⟩ := List.mem_flatten.mp coord
  exact CNF.mem_vars.mpr ⟨q,hq,b,atQ⟩

theorem spread_both_polarities {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (mix : BothPolarities f) : BothPolarities (spread f) := by
  intro x hx b
  obtain ⟨r,hr,old,there⟩ := CNF.mem_vars.mp hx
  have signed : (x,old) ∈ (spread f).flatten := List.mem_flatten.mpr ⟨r,hr,there⟩
  let inventory := spread_inventory f width
  have found : (x,old) ∈ f.flatten.map sourceLiteral ++ f.zipIdx.flatMap (fun p => wireLits p.2) :=
    inventory.mem_iff.mp signed
  have new : (x,b) ∈ f.flatten.map sourceLiteral ++ f.zipIdx.flatMap (fun p => wireLits p.2) := by
    rcases List.mem_append.mp found with fromSource | fromWire
    · obtain ⟨l,hl,eq⟩ := List.mem_map.mp fromSource
      obtain ⟨r,hr,known⟩ := List.mem_flatten.mp hl
      have atName : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using known⟩
      obtain ⟨q,hq,alt⟩ := mix _ atName b
      have hit : (l.1,b) ∈ f.flatten := List.mem_flatten.mpr ⟨q,hq,alt⟩
      have name : original l.1 = x := congrArg Prod.fst eq
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(l.1,b),hit,Prod.ext name rfl⟩)
    · obtain ⟨p,hp,roster⟩ := List.mem_flatMap.mp fromWire
      have either : x = wire p.2 0 ∨ x = wire p.2 1 := by
        simp only [wireLits,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at roster
        rcases roster with h | h | h | h
        · exact .inl h.1
        · exact .inl h.1
        · exact .inr h.1
        · exact .inr h.1
      apply List.mem_append_right _
      apply List.mem_flatMap.mpr
      refine ⟨p,hp,?_⟩
      rcases either with rfl | rfl <;> cases b <;> simp [wireLits]
  exact List.mem_flatten.mp (inventory.mem_iff.mpr new)

private theorem split_both (f : CNF Nat) : BothPolarities (toThreeSATThree f) := by
  by_cases width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3
  · have older := CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.split_both_signs width
    intro v hv b
    obtain ⟨i,yes⟩ := older v hv b
    exact ⟨_,List.getElem_mem i.isLt,yes⟩
  · have no : f.all (fun r => decide (r.length ≤ 3)) = false :=
      Bool.eq_false_iff.mpr (fun yes => width (by simpa [List.all_eq_true] using yes))
    simp [toThreeSATThree,no,BothPolarities,CNF.vars]

private theorem checked_both {f : CNF Nat} (both : BothPolarities f) : BothPolarities (checkedSource f) := by
  unfold checkedSource
  split
  · exact both
  · change BothPolarities ([[(0,true)],[(0,false)]] : CNF Nat)
    intro v hv b
    have eq : v = 0 := by simpa [CNF.vars] using hv
    subst v
    cases b
    · exact ⟨[(0,false)],by simp,by simp⟩
    · exact ⟨[(0,true)],by simp,by simp⟩

def preSpread (f : CNF Nat) : CNF Nat := checkedSource (toThreeSATThree f)

theorem preSpread_width (f : CNF Nat) : ∀ r ∈ preSpread f, r.length ≤ 3 :=
  fun r used => ((checkedSource_limits _).1 r used).2

theorem preSpread_poly : ComputableInPolyTime preSpread encCNF encCNF :=
  checkedSource_poly.comp computableInPolyTime_toThreeSATThree

theorem hard_source_mixed (f : CNF Nat) : BothPolarities (source f) :=
  spread_both_polarities (preSpread_width f) (checked_both (split_both f))

theorem hard_source_distinct (f : CNF Nat) : DistinctRows (source f) :=
  spread_row_distinct _

attribute [local irreducible] normalized reduce compressed coordinate

theorem hard_image_signed (f : CNF Nat) :
    normalized (reduce f) =
      (source f).map (fun r => r.reverse.map (SignedPropagationSubstitution.rename (coordinate (source f)))) := by
  have ready := shape_reads (reduce_shape f)
  rw [normalized,ready,Option.getD_some,reduce]
  exact compressed_signed_relabel (hard_source_mixed f) (hard_source_distinct f)

theorem hard_image_width_trace (f : CNF Nat) :
    (normalized (reduce f)).map List.length = (source f).map List.length := by
  rw [hard_image_signed]
  simp [List.map_map,Function.comp_def]

theorem hard_image_eval (f : CNF Nat) (a : Nat → Bool) :
    (normalized (reduce f)).eval a =
      (source f).eval (SignedPropagationSubstitution.restore (coordinate (source f)) a) := by
  have ready := shape_reads (reduce_shape f)
  rw [normalized,ready,Option.getD_some,reduce]
  exact compressed_eval (hard_source_mixed f) (hard_source_distinct f) a

private theorem lift_coordinate {f : CNF Nat} (mix : BothPolarities f) (a : Nat → Bool) :
    ∃ b, ∀ v ∈ f.vars, SignedPropagationSubstitution.restore (coordinate f) b v = a v := by
  classical
  let b (n : Nat) : Bool :=
    if h : ∃ v ∈ f.vars, (coordinate f v).1 = n then
      let v := Classical.choose h
      signedValue (a v) (coordinate f v).2
    else false
  refine ⟨b,?_⟩
  intro v live
  have known : ∃ x ∈ f.vars, (coordinate f x).1 = (coordinate f v).1 := ⟨v,live,rfl⟩
  obtain ⟨chosenLive,same⟩ := Classical.choose_spec known
  have originalName := coordinate_inj mix chosenLive live same
  simp only [SignedPropagationSubstitution.restore,b,dite_eq_left known,originalName]
  cases (coordinate f v).2 <;> simp [signedValue]

theorem wire_projection (f : CNF Nat) (a : Nat → Bool) :
    (∃ b, (normalized (reduce f)).eval b = true ∧
       ∀ v ∈ (preSpread f).vars,
         SignedPropagationSubstitution.restore (coordinate (source f)) b (original v) = a v) ↔
      (preSpread f).eval a = true := by
  constructor
  · rintro ⟨b,model,agrees⟩
    let lifted := SignedPropagationSubstitution.restore (coordinate (source f)) b
    have read := hard_image_eval f b
    rw [read] at model
    have fitted : (preSpread f).eval (lifted ∘ original) = true := by
      exact (spread_projects _ (preSpread_width f) _).mp ⟨lifted,rfl,model⟩
    have eq : (preSpread f).eval (lifted ∘ original) = (preSpread f).eval a :=
      CNF.eval_congr (fun v used => agrees v used)
    exact eq.symm.trans fitted
  · intro origin
    obtain ⟨full,agrees,sat⟩ := (spread_projects _ (preSpread_width f) a).mpr origin
    obtain ⟨b,reads⟩ := lift_coordinate (hard_source_mixed f) full
    refine ⟨b,?_,?_⟩
    · rw [hard_image_eval]
      exact (CNF.eval_congr (fun v used => reads v used)).trans sat
    · intro v live
      have inSource : original v ∈ (source f).vars := original_visible live (preSpread_width f)
      exact (reads _ inSource).trans (congrFun agrees v)

theorem hard_row_count (f : CNF Nat) : (normalized (reduce f)).length = 3 * (preSpread f).length := by
  rw [hard_image_signed,List.length_map]
  exact spread_rows _


theorem preSpread_exact (f : CNF Nat) : (preSpread f).Satisfiable ↔ f ∈ ThreeSAT :=
  (checkedSource_exact _).symm.trans (mem_ThreeSATThree_toThreeSATThree_iff _)

def PreSpreadImage (g : CNF Nat) : Prop := ∃ f : CNF Nat, g = preSpread f

attribute [local irreducible] ComputableInPolyTime preSpread in
theorem P_eq_NP_after_wire_projection (decideCore : CNF Nat → Bool)
    (time : ComputableInPolyTime decideCore encCNF encBool)
    (correct : ∀ g, PreSpreadImage g → (decideCore g = true ↔ g.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decideCore ∘ preSpread,time.comp preSpread_poly,fun f => ?_⟩
  exact ((correct _ ⟨f,rfl⟩).trans (preSpread_exact f)).symm

#print axioms spread_inventory
#print axioms P_eq_NP_after_wire_projection
#print axioms preSpread_poly
#print axioms hard_image_signed
#print axioms hard_image_width_trace
#print axioms wire_projection
#print axioms hard_row_count

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation.Image
