import ResidualBinaryBankScopedDenial

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial

open Cslib.Logic.PL
open BoundedInputResolution (opposite without)
open PairProjection (Input outsideRows)
open TernaryTriples (remaining remaining_seed seed_pattern_sound afterUnit retained_model)

set_option maxHeartbeats 1160000
set_option maxRecDepth 12500

theorem covers {p : Input} {q : Clause Nat} {group : CNF Nat}
    (tested : q ∈ tests p.1) (source : group ⊆ outsideRows p)
    (short : ∀ r ∈ group,(remaining q r).length ≤ 2)
    (entails : ∀ a,group.eval a = true → q.eval a = true)
    (falsifiable : ∃ a : Nat → Bool,q.eval a = false) :
    q ∈ frame (cache p.1) p.2 := by
  obtain ⟨a,bad⟩ := falsifiable
  apply frame_exact.mpr
  refine ⟨tested,?_⟩
  rintro ⟨b,model⟩
  have good : group.eval (TernaryTriples.graft q a b) = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => restore_short (source hr) (short r hr) bad model
  have yes := entails _ good
  rw [TernaryTriples.graft_falsifies bad b] at yes
  contradiction

private theorem tests_from_seed {p : Input} {r : Clause Nat} {x : Literal Nat}
    (inside : r ∈ outsideRows p) (shape : r.IsExactThreeDistinct) (used : x ∈ r) :
    without x r ∈ tests p.1 := by
  apply tests_exact.mpr
  refine ⟨(TernaryPairs.without_size shape used).le,?_⟩
  intro l hl
  exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp inside).1,l.2,(List.mem_filter.mp hl).1⟩

private theorem short_afterUnit {x y : Literal Nat} {r : Clause Nat} (nd : r.Nodup)
    (hit : afterUnit x r = some [y]) : r.length ≤ 2 := by
  unfold afterUnit at hit
  split at hit
  · contradiction
  · have small := congrArg List.length (Option.some.inj hit)
    rw [without,← nd.erase_eq_filter (opposite x)] at small
    have cap := List.le_length_erase (a := opposite x) (l := r)
    simp only [List.length_cons,List.length_nil] at small
    omega

private theorem short_remaining {q r : Clause Nat} {x y : Literal Nat} (shape : r.IsExactThreeDistinct)
    (hit : afterUnit x (remaining q r) = some [y]) : (remaining q r).length ≤ 2 :=
  short_afterUnit ((shape.2.of_map Prod.fst).filter _) hit

private theorem mirror_remaining {r s : Clause Nat} (shape : r.IsExactThreeDistinct) {x : Literal Nat}
    (used : x ∈ r) (mirror : s.Perm (TernaryPairs.mate r x)) :
    remaining (without x r) s = [opposite x] := by
  have absent : opposite x ∉ without x r := fun atOpp => (TernaryPairs.without_avoids shape used atOpp) rfl
  have skip : (without x r).contains (opposite x) = false :=
    Bool.eq_false_iff.mpr fun yes => absent (List.contains_iff_mem.mp yes)
  have drop : remaining (without x r) (without x r) = [] :=
    List.filter_eq_nil_iff.mpr fun l hl => by simp [hl]
  have list := mirror.filter fun l => !(without x r).contains l
  change (remaining (without x r) s).Perm
    ((opposite x :: without x r).filter fun l => !(without x r).contains l) at list
  have tail : ((opposite x :: without x r).filter fun l => !(without x r).contains l) = [opposite x] := by
    simp only [List.filter_cons,skip,Bool.not_false,ite_true]
    change opposite x :: remaining (without x r) (without x r) = [opposite x]
    rw [drop]
  rw [tail] at list
  exact List.perm_singleton.mp list

theorem frame_covers_pairs {p : Input} (shape : p.1.IsExactThreeDistinct) {a : Nat → Bool}
    (model : (frame (cache p.1) p.2).eval a = true) :
    (TernaryPairs.exterior (TernaryPairs.catalogue p.1) p.2).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q used
  cases decision : q.eval a
  · obtain ⟨r,hr,x,hx,s,hs,mirror,rfl⟩ := (TernaryPairs.exterior_exact shape).mp used
    have narrowR := remaining_seed (shape r (List.mem_filter.mp hr).1) hx
    have narrowS := mirror_remaining (shape r (List.mem_filter.mp hr).1) hx mirror
    have inFrame := covers (p := p) (group := [r,s])
      (tests_from_seed hr (shape r (List.mem_filter.mp hr).1) hx)
      (by intro c hc
          rcases List.mem_pair.mp hc with rfl | rfl
          · exact hr
          · exact hs)
      (by intro c hc; rcases List.mem_pair.mp hc with rfl | rfl
          · rw [narrowR]; simp
          · rw [narrowS]; simp)
      (by intro b valid
          cases seen : (without x r).eval b with
          | true => rfl
          | false =>
            have left := retained_model seen ((CNF.eval_eq_true_iff ..).mp valid r (by simp))
            have right := retained_model seen ((CNF.eval_eq_true_iff ..).mp valid s (by simp))
            rw [narrowR] at left
            rw [narrowS] at right
            have first : b x.1 = x.2 := by simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using left
            have second : b x.1 = !x.2 := by simpa [opposite,Clause.eval_cons,Clause.eval_nil,Literal.eval] using right
            have clash := first.symm.trans second
            cases bit : x.2 <;> simp [bit] at clash)
      ⟨a,decision⟩
    exact (Bool.false_ne_true (decision.symm.trans ((CNF.eval_eq_true_iff ..).mp model _ inFrame))).elim
  · rfl

theorem frame_covers_triples {p : Input} (shape : p.1.IsExactThreeDistinct) {a : Nat → Bool}
    (model : (frame (cache p.1) p.2).eval a = true) : (TernaryTriples.collect (TernaryTriples.cache p.1) p.2).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q used
  cases answer : q.eval a
  · obtain ⟨r,hr,x,hx,s,hs,t,ht,y,rfl,left,right⟩ := (TernaryTriples.collect_exact shape).mp used
    have shapeR := shape r (List.mem_filter.mp hr).1
    have seed := remaining_seed shapeR hx
    have accepted := seed_pattern_sound ⟨x,y,seed,left,right⟩
    have rShort : (remaining (without x r) r).length ≤ 2 := by rw [seed]; simp
    have sShort := short_remaining (shape s (List.mem_filter.mp hs).1) left
    have tShort := short_remaining (shape t (List.mem_filter.mp ht).1) right
    have inFrame := covers (p := p) (group := [r,s,t]) (tests_from_seed hr shapeR hx)
      (by intro c hc
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
          rcases hc with rfl | rfl | rfl
          · exact hr
          · exact hs
          · exact ht)
      (by intro c hc
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
          rcases hc with rfl | rfl | rfl
          · exact rShort
          · exact sShort
          · exact tShort)
      (by intro b yes
          exact accepted b ((CNF.eval_eq_true_iff ..).mp yes r (by simp))
            ((CNF.eval_eq_true_iff ..).mp yes s (by simp)) ((CNF.eval_eq_true_iff ..).mp yes t (by simp)))
      ⟨a,answer⟩
    exact (Bool.false_ne_true (answer.symm.trans ((CNF.eval_eq_true_iff ..).mp model _ inFrame))).elim
  · rfl

theorem frame_subsumes {p : Input} (shape : p.1.IsExactThreeDistinct) {a : Nat → Bool}
    (model : (frame (cache p.1) p.2).eval a = true) :
    (TernaryTriples.frame (TernaryPairs.catalogue p.1) (TernaryTriples.cache p.1) p.2).eval a = true := by
  rw [TernaryTriples.frame,CNF.eval_append,Bool.and_eq_true]
  exact ⟨frame_covers_pairs shape model,frame_covers_triples shape model⟩

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial
