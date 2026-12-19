import ResidualWidePairCapacityColourHall
import ResidualWidePairOneRowAbsorption

/-! A cover by three distinct offers per row defeats the capacity
relaxation whenever the literal incompatibility graph has no triangle. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus

open Cslib.Logic.PL Finset
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.ChoiceMatching (at_zip)
open TwoWideBinaryClosure.Cached (Lit Family letters letters_mem)

set_option maxHeartbeats 1700000

def TriangleFree (g : Family) (rows : CNF Nat) : Prop :=
  ∀ a ∈ letters rows, ∀ b ∈ letters rows, ∀ c ∈ letters rows,
    compat g (0,a) (0,b) = false →
    compat g (0,a) (0,c) = false → compat g (0,b) (0,c) = true

private def choiceAt (rows : CNF Nat) (lengths : ∀ r ∈ rows,r.length = 3)
    (p : Fin rows.length × Fin 3) : ChoicePair.Choice :=
  (p.1.val,rows[p.1.val][p.2.val]'(by rw [lengths _ (List.getElem_mem p.1.isLt)]; exact p.2.isLt))

private theorem choiceAt_mem (rows : CNF Nat) (width : ∀ r ∈ rows,r.length = 3)
    (p : Fin rows.length × Fin 3) : choiceAt rows width p ∈ ChoicePair.options rows.zipIdx :=
  ChoicePair.offer_mem (at_zip rows p.1) (List.getElem_mem ..)

private theorem choiceAt_inj {rows : CNF Nat} (width : ∀ r ∈ rows,r.length = 3)
    (unique : ∀ r ∈ rows,r.Nodup) : Function.Injective (choiceAt rows width) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ same
  obtain rfl : i = j := Fin.ext (congrArg Prod.fst same)
  have key := congrArg Prod.snd same
  have bits : u.val = v.val := (List.Nodup.getElem_inj_iff (unique _ (List.getElem_mem i.isLt))).mp key
  exact Prod.ext rfl (Fin.ext bits)

private theorem allowed_iff_compat {g : Family} {rows : CNF Nat}
    {a b : ChoicePair.Choice} (inA : a ∈ ChoicePair.options rows.zipIdx)
    (inB : b ∈ ChoicePair.options rows.zipIdx) :
    ChoicePair.allowed (lift g rows).2 a b = true ↔ compat g a b = true := by
  simp only [ChoicePair.allowed,Bool.and_eq_true,lift,List.contains_iff_mem,mem_withEdges,inA,inB,true_and]
  rw [compat_symm g b a]
  exact and_self_iff

theorem relaxation_passes {g : Family} {rows : CNF Nat}
    (width : ∀ r ∈ rows,r.length = 3) (unique : ∀ r ∈ rows,r.Nodup) (sparse : TriangleFree g rows) :
    relaxation (lift g rows) = false := by
  classical
  let s := lift g rows
  let ts := ChoicePair.MatchingRelaxation.tags s
  let ds := ChoiceMatching.lists ts s.1
  let offer := choiceAt rows width
  have available (p : Fin rows.length × Fin 3) : ∃ t ∈ ts,t.1 = offer p :=
    List.mem_map.mp (ChoicePair.MatchingRelaxation.tags_cover s (choiceAt_mem rows width p))
  choose t seen identifies using available
  let tag (p : Fin rows.length × Fin 3) : ChoicePair.Choice := (t p).2
  have clash {p q : Fin rows.length × Fin 3} (apart : p ≠ q) (same : tag p = tag q) :
      compat g (offer p) (offer q) = false := by
    have different : (t p).1.1 ≠ (t q).1.1 := by
      intro sameRow
      exact apart (choiceAt_inj width unique (by
        change offer p = offer q
        rw [← identifies p,← identifies q]
        exact ColourImages.tags_rowDistinct s _ (seen p) _ (seen q) same sameRow))
    have no := (ChoicePair.MatchingRelaxation.tags_valid s).incompatible
      _ (seen p) _ (seen q) same different
    rw [identifies p,identifies q] at no
    exact Bool.eq_false_iff.mpr fun yes =>
      Bool.false_ne_true (no.symm.trans ((allowed_iff_compat
        (choiceAt_mem rows width p) (choiceAt_mem rows width q)).mpr yes))
  have small (label : ChoicePair.Choice) :
      (univ.filter fun p => tag p = label).card ≤ 3 := by
    apply Nat.le_trans (m := 2) _ (by decide)
    apply Nat.le_of_not_gt
    intro more
    obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := two_lt_card.mp more
    have ep := (mem_filter.mp hp).2
    have eq := (mem_filter.mp hq).2
    have er := (mem_filter.mp hr).2
    have npq := clash pq (ep.trans eq.symm)
    have npr := clash pr (ep.trans er.symm)
    have nqr := clash qr (eq.trans er.symm)
    have fromRow (u : Fin rows.length × Fin 3) : (offer u).2 ∈ letters rows :=
      letters_mem.mpr ⟨_,List.getElem_mem u.1.isLt,List.getElem_mem ..⟩
    exact Bool.false_ne_true (nqr.symm.trans (sparse _ (fromRow p) _ (fromRow q) _ (fromRow r) npq npr))
  obtain ⟨pick,injective,fits⟩ := ColourImages.hall_of_fibres (by decide : 0 < 3) tag small
  have lengthEq : ds.length = rows.length := by simp [ds,s,lift,ChoiceMatching.lists]
  let index (i : Fin ds.length) : Fin rows.length := ⟨i.val,lengthEq ▸ i.isLt⟩
  have matchable : ChoiceMatching.Matchable ds := by
    refine ⟨pick ∘ index,fun i j h => Fin.ext (congrArg (fun v : Fin rows.length => v.val) (injective h)),?_⟩
    intro i
    obtain ⟨c,selected⟩ := fits (index i)
    let p := (index i,c)
    have rowId : (t p).1.1 = i.val := by rw [identifies p]; rfl
    have read : ds[i.val] = ChoiceMatching.rowColors ts (rows[i.val]'(index i).isLt,i.val) := by
      simp [ds,s,lift,ChoiceMatching.lists,List.getElem_zipIdx]
    rw [read]
    exact List.mem_map.mpr ⟨t p,List.mem_filter.mpr ⟨seen p,by simp [rowId]⟩,selected⟩
  change (!ChoiceMatching.decideMatch ds) = false
  rw [(ChoiceMatching.decideMatch_exact _).mpr matchable]
  rfl

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus

