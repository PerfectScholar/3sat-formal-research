import ResidualSemanticSupportChoiceMatchingObstruction
import ResidualChainResourceMatchingOrder
import ResidualChainResourceHardnessNative

namespace CanonicalResidual.ChainMatching.Resources

open Cslib.Logic.PL ProjectionWidth
open SemanticSupport.ChoiceMatching.Relations (Edge LocalClosure Obstruction scheme_iff_local not_closed_iff_obstruction)

set_option maxHeartbeats 1100000
set_option maxRecDepth 19000

def collisionCompatibility (f : CNF Nat) (a b : ChoicePair.Choice) : Bool :=
  ChoicePath.compatible (collisionTable f) a.2 b.2

theorem collisionCompatibility_symm (f : CNF Nat) (a b : ChoicePair.Choice) :
    collisionCompatibility f a b = collisionCompatibility f b a := by
  simp [collisionCompatibility,ChoicePath.compatible,BinaryAffine.blocked,Bool.or_comm]

theorem attempt_isSome_iff_local (f : CNF Nat) (ds : Demands) :
    (attempt f ds).isSome = true ↔ LocalClosure (collisionCompatibility f) (offerPool ds) :=
  (attempt_has_scheme f ds).trans (scheme_iff_local (collisionCompatibility_symm f))

theorem attempt_none_iff_obstruction (f : CNF Nat) (ds : Demands) :
    attempt f ds = none ↔ Obstruction (collisionCompatibility f) (offerPool ds) := by
  have h : attempt f ds = none ↔ ¬ (attempt f ds).isSome = true := by
    cases attempt f ds <;> simp
  exact h.trans ((not_congr (attempt_isSome_iff_local f ds)).trans not_closed_iff_obstruction)

end CanonicalResidual.ChainMatching.Resources

namespace CanonicalResidual.ChainMatching.Resources.Lifting.Hardness

open Cslib.Logic.PL ProjectionWidth
open BoundedInputResolution (opposite)
open SemanticSupport.ChoiceMatching.Relations (LocalClosure conflict)

set_option maxHeartbeats 1250000
set_option maxRecDepth 19000

private abbrev Lit := Literal Nat

def OccursAt (f : CNF Nat) (i : Nat) (l : Lit) : Prop := ∃ h : i < f.length, l ∈ f[i]

/-- An offer has at most one opposite occurrence in a different row. Identical
copies within a row are a single offer for the class test. -/
def AtMostOneOppositeRow (f : CNF Nat) : Prop :=
  ∀ {i j k : Nat} {l : Lit}, OccursAt f i l → OccursAt f j (opposite l) →
    OccursAt f k (opposite l) → i ≠ j → i ≠ k → j = k

private theorem opposite_twice (l : Lit) : opposite (opposite l) = l := by
  rcases l with ⟨x,b⟩
  cases b <;> rfl

private theorem opposite_different (l : Lit) : opposite l ≠ l := by
  rcases l with ⟨x,b⟩
  cases b <;> simp [opposite]

private def choice (i : Nat) (l : Lit) : ChoicePair.Choice := (i,ticket l,true)

private def ticketRow (r : Clause Nat) : Clause Nat := (r.map fun l => (ticket l,true)).reverse

private theorem ticket_rows (f : CNF Nat) :
    positiveRows (demands (encode f)) = f.map ticketRow := by
  simp only [demands_encode,positiveRows,List.map_map,Function.comp_def,List.map_reverse]
  rfl

private theorem offer_source {f : CNF Nat} {a : ChoicePair.Choice} :
    a ∈ offerPool (demands (encode f)) ↔ ∃ l : Lit, OccursAt f a.1 l ∧ a = choice a.1 l := by
  rw [offerPool,option_index,ticket_rows]
  constructor
  · rintro ⟨hi,used⟩
    have h : a.1 < f.length := by simpa only [List.length_map] using hi
    have inside : a.2 ∈ f[a.1].map (fun l => (ticket l,true)) := by
      simpa only [List.getElem_map,ticketRow,List.mem_reverse] using used
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp inside
    exact ⟨l,⟨h,hl⟩,Prod.ext rfl eq.symm⟩
  · rintro ⟨l,⟨hi,used⟩,eq⟩
    have size : a.1 < (f.map ticketRow).length := by simpa only [List.length_map] using hi
    refine ⟨size,?_⟩
    have ticketEq : a.2 = (ticket l,true) := congrArg Prod.snd eq
    rw [List.getElem_map,ticketRow,List.mem_reverse,ticketEq]
    exact List.mem_map_of_mem used

private theorem offer_of_occurs {f : CNF Nat} {i : Nat} {l : Lit} (h : OccursAt f i l) :
    choice i l ∈ offerPool (demands (encode f)) :=
  offer_source.mpr ⟨l,h,rfl⟩

private theorem ticket_clash {f : CNF Nat} {i : Nat} {l k : Lit} (hl : OccursAt f i l) :
    clash (collisionTable (encode f)) (ticket l) (ticket k) = true ↔ k = opposite l := by
  rw [clash_shape]
  constructor
  · rintro ⟨v,_,first | second⟩
    · rw [ticket_eq first.1,ticket_eq first.2]
      rfl
    · rw [ticket_eq second.1,ticket_eq second.2]
      rfl
  · rintro rfl
    obtain ⟨hi,inside⟩ := hl
    have v := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,List.getElem_mem hi,l.2,inside⟩)
    rcases l with ⟨x,b⟩
    cases b
    · exact ⟨x,v,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨x,v,.inr ⟨rfl,rfl⟩⟩

private theorem choice_edge {f : CNF Nat} {i j : Nat} {l k : Lit} (hl : OccursAt f i l) :
    SemanticSupport.ChoiceMatching.Relations.Edge (collisionCompatibility (encode f))
      (choice i l) (choice j k) ↔ i ≠ j ∧ k = opposite l := by
  change ((i != j) && !ChoicePath.compatible (collisionTable (encode f)) (ticket l,true) (ticket k,true)) = true ↔ _
  rw [table_compatible,Bool.not_not,Bool.and_eq_true_iff,bne_iff_ne,ticket_clash hl]

/-- In the opposite-ticket image, a three-edge alternating path always ends
at opposite tickets of the same variable. -/
theorem alternating_closes (f : CNF Nat) :
    ∀ {a b c d : ChoicePair.Choice},
      a ∈ offerPool (demands (encode f)) → b ∈ offerPool (demands (encode f)) →
      c ∈ offerPool (demands (encode f)) → d ∈ offerPool (demands (encode f)) →
      SemanticSupport.ChoiceMatching.Relations.Edge (collisionCompatibility (encode f)) a b →
      SemanticSupport.ChoiceMatching.Relations.Edge (collisionCompatibility (encode f)) b c →
      SemanticSupport.ChoiceMatching.Relations.Edge (collisionCompatibility (encode f)) c d →
      a.1 = c.1 → b.1 = d.1 →
      SemanticSupport.ChoiceMatching.Relations.Edge (collisionCompatibility (encode f)) a d := by
  intro a b c d ha hb hc hd ab bc cd _ rowsBD
  obtain ⟨l,al,eqA⟩ := offer_source.mp ha
  obtain ⟨k,bk,eqB⟩ := offer_source.mp hb
  obtain ⟨m,cm,eqC⟩ := offer_source.mp hc
  obtain ⟨n,_,eqD⟩ := offer_source.mp hd
  rw [eqA,eqB] at ab
  rw [eqB,eqC] at bc
  rw [eqC,eqD] at cd
  have first := (choice_edge al).mp ab
  have second := (choice_edge bk).mp bc
  have third := (choice_edge cm).mp cd
  rw [eqA,eqD]
  exact (choice_edge al).mpr
    ⟨fun eq => first.1 (eq.trans rowsBD.symm),by rw [third.2,second.2,first.2,opposite_twice]⟩

theorem opposite_rows_iff_local (f : CNF Nat) :
    LocalClosure (collisionCompatibility (encode f)) (offerPool (demands (encode f))) ↔
      AtMostOneOppositeRow f := by
  constructor
  · intro closed i j k l center one two first second
    by_contra apart
    have ab := (choice_edge (j := i) (k := l) one).mpr ⟨first.symm,(opposite_twice l).symm⟩
    have bc := (choice_edge (j := k) (k := opposite l) center).mpr ⟨second,rfl⟩
    have ac := closed.two (offer_of_occurs one) (offer_of_occurs center) (offer_of_occurs two) ab bc apart
    have cannot := ((choice_edge one).mp ac).2
    exact opposite_different (opposite l) cannot.symm
  · intro unique
    constructor
    · intro a b c ha hb hc ab bc apart
      obtain ⟨l,al,eqA⟩ := offer_source.mp ha
      obtain ⟨k,bk,eqB⟩ := offer_source.mp hb
      obtain ⟨m,cm,eqC⟩ := offer_source.mp hc
      rw [eqA,eqB] at ab
      rw [eqB,eqC] at bc
      have first := (choice_edge al).mp ab
      have second := (choice_edge bk).mp bc
      have h : l = opposite k := by rw [first.2,opposite_twice]
      exact (apart (unique bk (h ▸ al) (second.2 ▸ cm) first.1.symm second.1)).elim
    · exact alternating_closes f

theorem inspect_returns_iff_opposite_rows (f : CNF Nat) :
    (inspect (encode f)).isSome = true ↔ AtMostOneOppositeRow f := by
  have same : inspect (encode f) = attempt (encode f) (demands (encode f)) := by
    unfold inspect
    cases attempt (encode f) (demands (encode f)) with
    | none => rfl
    | some b => cases b <;> simp [checked_encode]
  rw [same]
  exact (attempt_isSome_iff_local _ _).trans (opposite_rows_iff_local f)

theorem inspect_returns_iff_mixed_signs_once {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (inspect (encode f)).isSome = true ↔
      ∀ {j k : Nat} {l : Lit}, OccursAt f j l → OccursAt f k l →
        (∃ i, OccursAt f i (opposite l)) → j = k := by
  have separate {i j : Nat} {l : Lit} (yes : OccursAt f i l) (no : OccursAt f j (opposite l)) : i ≠ j := by
    intro eq
    subst j
    obtain ⟨hi,hl⟩ := yes
    obtain ⟨_,ho⟩ := no
    have nd := (shape _ (List.getElem_mem hi)).2
    exact opposite_different l (List.inj_on_of_nodup_map nd ho hl rfl)
  rw [inspect_returns_iff_opposite_rows]
  constructor
  · intro test j k l hj hk oppositePresent
    obtain ⟨i,hi⟩ := oppositePresent
    apply @test i j k (opposite l) hi _ _ (separate hj hi).symm (separate hk hi).symm
    · simpa only [opposite_twice] using hj
    · simpa only [opposite_twice] using hk
  · intro test i j k l hi hj hk _ _
    exact test hj hk ⟨i,by simpa only [opposite_twice] using hi⟩

end CanonicalResidual.ChainMatching.Resources.Lifting.Hardness
