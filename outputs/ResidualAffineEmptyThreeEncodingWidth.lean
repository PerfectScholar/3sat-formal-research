import ResidualAffineEmptyThreeEncoding
import ResidualSharedAffineBinaryProbeWidth

/-! The private links may be identified with original signed literals when
translating a resolution proof. This never increases resolution width. -/
namespace CanonicalResidual.AffineEmptyThreeEncoding

open Cslib.Logic.PL
open UnitCutWidth (Covered covered_empty)
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Width (Taut resolve)

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def rename (σ : Nat → Literal Nat) (l : Literal Nat) : Literal Nat :=
  ((σ l.1).1,if l.2 then (σ l.1).2 else !(σ l.1).2)

theorem rename_width_le (σ : Nat → Literal Nat) (r : Clause Nat) : Clause.width (r.map (rename σ)) ≤ r.width := by
  change (r.map (rename σ)).toFinset.card ≤ r.toFinset.card
  rw [show (r.map (rename σ)).toFinset = r.toFinset.image (rename σ) by
    ext l
    simp only [List.mem_toFinset,Finset.mem_image,List.mem_map]]
  exact Finset.card_image_le

private theorem from_left {σ : Nat → Literal Nat} {p q : Clause Nat} {v : Nat} {l : Literal Nat}
    (h : l ∈ p.map (rename σ)) (off : l ≠ rename σ (v,true)) : l ∈ (p.resolvent q v).map (rename σ) := by
  obtain ⟨k,used,rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem (Clause.mem_resolvent.mpr (.inl ⟨used,fun same => off (congrArg _ same)⟩))

private theorem from_right {σ : Nat → Literal Nat} {p q : Clause Nat} {v : Nat} {l : Literal Nat}
    (h : l ∈ q.map (rename σ)) (off : l ≠ rename σ (v,false)) : l ∈ (p.resolvent q v).map (rename σ) := by
  obtain ⟨k,used,rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem (Clause.mem_resolvent.mpr (.inr ⟨used,fun same => off (congrArg _ same)⟩))

private theorem resolve_renamed {f : CNF Nat} {w v : Nat} {p q : Clause Nat} (σ : Nat → Literal Nat)
    (left : Taut (p.map (rename σ)) ∨ Covered w f (p.map (rename σ)))
    (right : Taut (q.map (rename σ)) ∨ Covered w f (q.map (rename σ)))
    (small : (p.resolvent q v).width ≤ w) :
    Taut ((p.resolvent q v).map (rename σ)) ∨ Covered w f ((p.resolvent q v).map (rename σ)) := by
  have bound := (rename_width_le σ (p.resolvent q v)).trans small
  rcases mark : σ v with ⟨u,b⟩
  cases b
  · apply resolve (v := u) right left bound
    intro l used
    rcases Clause.mem_resolvent.mp used with ⟨h,off⟩ | ⟨h,off⟩
    · exact from_right h (by simpa [rename,mark] using off)
    · exact from_left h (by simpa [rename,mark] using off)
  · apply resolve (v := u) left right bound
    intro l used
    rcases Clause.mem_resolvent.mp used with ⟨h,off⟩ | ⟨h,off⟩
    · exact from_left h (by simpa [rename,mark] using off)
    · exact from_right h (by simpa [rename,mark] using off)

theorem transfer_resolution {f g lines : CNF Nat} {w : Nat} (σ : Nat → Literal Nat)
    (source : ∀ r ∈ g, r.width ≤ w → Taut (r.map (rename σ)) ∨ Covered w f (r.map (rename σ)))
    (proof : g.IsProof lines) (small : ∀ r ∈ lines, r.width ≤ w) :
    ∀ r ∈ lines, Taut (r.map (rename σ)) ∨ Covered w f (r.map (rename σ)) := by
  induction proof with
  | nil => intro r used; exact (List.not_mem_nil used).elim
  | mem _ used ih =>
    intro r listed
    rcases List.mem_cons.mp listed with rfl | earlier
    · exact source r used (small r List.mem_cons_self)
    · exact ih (fun c hc => small c (List.mem_cons_of_mem _ hc)) r earlier
  | @resolvent ls p q v _ left right _ _ ih =>
    have earlier := ih (fun r hr => small r (List.mem_cons_of_mem _ hr))
    intro r used
    rcases List.mem_cons.mp used with rfl | old
    · exact resolve_renamed σ (earlier p left) (earlier q right) (small _ List.mem_cons_self)
    · exact earlier r old

theorem transfer_refutation {f g : CNF Nat} {w : Nat} (σ : Nat → Literal Nat)
    (source : ∀ r ∈ g, r.width ≤ w → Taut (r.map (rename σ)) ∨ Covered w f (r.map (rename σ)))
    (proof : g.RefutableInWidth w) : f.RefutableInWidth w := by
  obtain ⟨lines,valid,finish,width⟩ := proof
  have empty := transfer_resolution σ source valid width [] finish
  change Taut [] ∨ Covered w f [] at empty
  rcases empty with ⟨_,absurd_,_⟩ | derives
  · exact (List.not_mem_nil absurd_).elim
  · exact covered_empty derives

def liftName (f : CNF Nat) (v : Nat) : Literal Nat :=
  if v % 2 = 0 then (v/2,true)
  else if v % 4 = 1 then (f[v/4]?.getD []).getD 2 (0,false)
  else (0,true)

private theorem lift_visible (f : CNF Nat) (l : Literal Nat) : rename (liftName f) (visible l) = l := by
  obtain ⟨v,b⟩ := l
  have even : (2*v) % 2 = 0 := by omega
  have half : (2*v) / 2 = v := by omega
  cases b <;> simp [rename,liftName,visible,even,half]

private theorem lift_link {f : CNF Nat} {r : Clause Nat} {i : Nat} (used : (r,i) ∈ f.zipIdx) :
    liftName f (link i) = r.getD 2 (0,false) := by
  have got := List.mk_mem_zipIdx_iff_getElem?.mp used
  have odd : link i % 2 ≠ 0 := by dsimp [link]; omega
  have one : link i % 4 = 1 := by dsimp [link]; omega
  have index : link i / 4 = i := by dsimp [link]; omega
  simp [liftName,odd,one,index,got]

private theorem lift_left {f : CNF Nat} {r : Clause Nat} {i : Nat} (used : (r,i) ∈ f.zipIdx)
    (shape : r.IsExactThreeDistinct) : (left (r,i)).map (rename (liftName f)) = r := by
  have eq := lift_link used
  obtain ⟨x,y,z,rfl,_⟩ := Clause.isExactThreeDistinct_iff.mp shape
  simp only [left,read,List.map_cons,List.map_nil,lift_visible]
  change [x,y,rename (liftName f) (link i,true)] = [x,y,z]
  simp [rename,eq]

private theorem lift_right {f : CNF Nat} {r : Clause Nat} {i : Nat} (used : (r,i) ∈ f.zipIdx) (b : Bool) :
    Taut ((right (r,i) b).map (rename (liftName f))) := by
  let l := r.getD 2 (0,false)
  have eq : liftName f (link i) = l := lift_link used
  have neg : rename (liftName f) (link i,false) = (l.1,!l.2) := by simp [rename,eq]
  refine ⟨l.1,?_⟩
  simp only [right,read,List.map_cons,List.map_nil,lift_visible,neg]
  change (l.1,true) ∈ [(l.1,!l.2),l,rename (liftName f) (pad i,b)] ∧
    (l.1,false) ∈ [(l.1,!l.2),l,rename (liftName f) (pad i,b)]
  rcases l with ⟨v,s⟩
  cases s <;> simp

private theorem encoded_inputs {f : CNF Nat} {w : Nat} (shape : f.IsExactThreeDistinct) :
    ∀ c ∈ encode f, c.width ≤ w → Taut (c.map (rename (liftName f))) ∨ Covered w f (c.map (rename (liftName f))) := by
  intro c used size
  obtain ⟨⟨r,i⟩,indexed,body⟩ := List.mem_flatMap.mp used
  have old := List.fst_mem_of_mem_zipIdx indexed
  change c ∈ [left (r,i),right (r,i) true,right (r,i) false] at body
  simp only [List.mem_cons,List.not_mem_nil,or_false] at body
  rcases body with rfl | rfl | rfl
  · have same := lift_left indexed (shape r old)
    have small := (rename_width_le (liftName f) (left (r,i))).trans size
    rw [same] at small ⊢
    exact .inr ⟨r,.input old small,List.Subset.refl _⟩
  · exact .inl (lift_right indexed true)
  · exact .inl (lift_right indexed false)

theorem refutation_width_transfers {f : CNF Nat} {w : Nat} (shape : f.IsExactThreeDistinct)
    (proof : (encode f).RefutableInWidth w) : f.RefutableInWidth w :=
  transfer_refutation (liftName f) (encoded_inputs shape) proof

theorem mixed_undecided_on_encoding {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (unsat : ¬ f.Satisfiable) (low : ¬ f.RefutableInWidth 5) : AffineFeedback.run (encode f) = none := by
  apply CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Width.run_undecided_of_no_width_five
  · exact fun r used => ((exact_three shape) r used).1.le
  · exact extract_empty shape
  · exact fun yes => unsat ((satisfiable_iff shape).mp yes)
  · exact fun proof => low (refutation_width_transfers shape proof)

end CanonicalResidual.AffineEmptyThreeEncoding
