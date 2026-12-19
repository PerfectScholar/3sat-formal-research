import ResidualIncidenceSignedCenter

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence

open Cslib.Logic.PL Cslib.Complexity
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1800000

private theorem median_among : ∀ (p : Mode) (a b c : Choice), median p a b c ∈ [a,b,c] := by
  decide +kernel

private theorem diagonal_compatible (r : Relation) (p : Mode)
    (diag : ∀ a b, (a,b) ∈ r → a = b) : Compatible (fun a b => (a,b) ∈ r) p p := by
  intro a b c x y z hx hy hz
  obtain rfl := diag _ _ hx
  obtain rfl := diag _ _ hy
  obtain rfl := diag _ _ hz
  rcases List.mem_cons.mp (median_among p a b c) with one | rest
  · rw [one]; exact hx
  · rcases List.mem_cons.mp rest with two | three
    · rw [two]; exact hy
    · rw [List.mem_singleton.mp three]; exact hz

private theorem short_spoke_compatible (r : Clause Nat) (width : r.length ≤ 2) (x : Nat) (p q : Mode) :
    Compatible (fun a b => allowed r x a b = true) p q := by
  have tiny := tiny_relation (choicePairs.filter fun pair => allowed r x pair.1 pair.2) p q
    (fun a b h => by
      have ok := (List.mem_filter.mp h).2
      have band := Bool.and_eq_true_iff.mp ok
      cases read : slot r a with
      | none => simp [allowed,read] at ok
      | some l => exact ⟨short_read width (by simp [read]),by simpa using band.1⟩)
  simpa only [Compatible,List.mem_filter,mem_choicePairs,true_and] using tiny

theorem fixed_modes_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) (w : Nat → Mode) :
    IsRecoding (build f) w ↔ ∀ q ∈ f.zipIdx, q.1.length = 3 → RepeatsAt q.1 (w (clauseId q.2)) := by
  constructor
  · intro recodes q hq span
    let p := w (clauseId q.2)
    have cap : center p < q.1.length := by simpa only [span] using center_range p
    let l := q.1[center p]
    have read : q.1[center p]? = some l := List.getElem?_eq_getElem cap
    have chosen : l ∈ q.1 := List.getElem_mem cap
    have rMem : q.1 ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hq)
    have xMem : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨q.1,rMem,l.2,by simpa only [Prod.mk.eta] using chosen⟩
    have near : clauseId q.2 ∈ (build f).1 := List.mem_append_right _ (List.mem_map_of_mem hq)
    have far : variableId l.1 ∈ (build f).1 := List.mem_append_left _ (List.mem_map_of_mem (List.mem_dedup.mpr xMem))
    have active : l.1 ∈ localVars q.1 := List.mem_dedup.mpr (List.mem_map_of_mem chosen)
    have compat : Compatible (fun a b => allowed q.1 l.1 a b = true) p (w (variableId l.1)) := by
      simpa only [Compatible,spoke_exact hq active] using recodes _ near _ far
    exact (signed_spoke_exact span l.1 p (w (variableId l.1))).mp compat l read rfl
  · intro good i _ j _ a b c x y z fa fb fc
    apply relation_condition.mpr
    intro e used eq
    have clos : Compatible (fun a b => (a,b) ∈ e.2) (w i) (w j) := by
      rcases List.mem_append.mp used with bitMember | rowMember
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp bitMember
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        apply diagonal_compatible
        intro u t h
        simp only [bitDomain,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
      · obtain ⟨q,atQ,within⟩ := List.mem_flatMap.mp rowMember
        rcases List.mem_cons.mp within with rfl | linked
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          apply diagonal_compatible
          intro u v h
          obtain ⟨r,_,hs⟩ := List.mem_map.mp h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
          rfl
        · obtain ⟨n,_,rfl⟩ := List.mem_map.mp linked
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          have row : q.1 ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp atQ)
          have compat : Compatible (fun a b => allowed q.1 n a b = true)
              (w (clauseId q.2)) (w (variableId n)) := by
            by_cases three : q.1.length = 3
            · exact (signed_spoke_exact three n _ _).mpr (fun _ _ _ => good q atQ three)
            · have cap := width q.1 row
              exact short_spoke_compatible q.1 (by omega) n _ _
          simpa only [Compatible,spoke,List.mem_filter,mem_choicePairs,true_and] using compat
    exact clos _ _ _ _ _ _ (relation_condition.mp fa e used eq) (relation_condition.mp fb e used eq)
      (relation_condition.mp fc e used eq)

private theorem decompose_three {α : Type} (xs : List α) (cap : xs.length = 3) :
    ∃ a b c, xs = [a,b,c] := by
  match xs with
  | [] => simp at cap
  | [_] => simp at cap
  | [_,_] => simp at cap
  | [a,b,c] => exact ⟨a,b,c,rfl⟩
  | _::_::_::_::_ => simp at cap

private theorem repeats_iff_duplicate {r : Clause Nat} (span : r.length = 3) :
    (∃ p, RepeatsAt r p) ↔ ¬ r.Nodup := by
  constructor
  · rintro ⟨p,k,apart,sameSlot⟩ uniq
    have hi : k.val < r.length := by simpa only [span] using k.isLt
    have hj : center p < r.length := by simpa only [span] using center_range p
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at sameSlot
    exact apart (uniq.getElem_inj_iff.mp (Option.some.inj sameSlot))
  · intro dup
    obtain ⟨a,b,c,rfl⟩ := decompose_three r span
    by_cases ab : a = b
    · obtain ⟨p,center0⟩ := center_surjective 0
      exact ⟨p,1,by rw [center0]; decide,by rw [center0]; change some b = some a; exact congrArg some ab.symm⟩
    · by_cases ac : a = c
      · obtain ⟨p,center0⟩ := center_surjective 0
        exact ⟨p,2,by rw [center0]; decide,by rw [center0]; change some c = some a; exact congrArg some ac.symm⟩
      · by_cases bc : b = c
        · obtain ⟨p,center1⟩ := center_surjective 1
          exact ⟨p,2,by rw [center1]; decide,by rw [center1]; change some c = some b; exact congrArg some bc.symm⟩
        · exact (dup (by simp [ab,ac,bc])).elim

theorem signed_recoding_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    (∃ w, IsRecoding (build f) w) ↔ ∀ r ∈ f, r.length = 3 → ¬ r.Nodup := by
  classical
  constructor
  · rintro ⟨w,h⟩ r hr len
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hr
    have hq : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr read
    exact (repeats_iff_duplicate len).mp ⟨_,(fixed_modes_exact width w).mp h _ hq len⟩
  · intro good
    have one (r : Clause Nat) (h : r ∈ f ∧ r.length = 3) : ∃ p, RepeatsAt r p :=
      (repeats_iff_duplicate h.2).mpr (good r h.1 h.2)
    let select (r : Clause Nat) : Mode := if h : r ∈ f ∧ r.length = 3 then Classical.choose (one r h) else 0
    let w (k : Nat) : Mode := (f[k/2]?).elim 0 select
    refine ⟨w,(fixed_modes_exact width w).mpr ?_⟩
    intro q hq len
    have read := List.mem_zipIdx_iff_getElem?.mp hq
    have hr : q.1 ∈ f := List.mem_of_getElem? read
    have idx : clauseId q.2 / 2 = q.2 := by unfold clauseId; omega
    have hf : q.1 ∈ f ∧ q.1.length = 3 := ⟨hr,len⟩
    simpa only [w,idx,read,Option.elim_some,select,dite_eq_left hf] using Classical.choose_spec (one q.1 hf)

theorem signed_decision_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    (solveSquareInput (build f)).isSome = true ↔ ∀ r ∈ f, r.length = 3 → ¬ r.Nodup :=
  (solve_squared_defined _).trans (signed_recoding_exact width)

#print axioms fixed_modes_exact
#print axioms signed_recoding_exact
#print axioms signed_decision_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence
