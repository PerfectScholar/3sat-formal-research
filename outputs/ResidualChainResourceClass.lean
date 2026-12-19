
import ResidualChainResourceSolver

namespace CanonicalResidual.ChainMatching.Resource

open Cslib.Logic.PL
open ChainMatching.Layout (Arranged layout)
open ProjectionWidth.ChoicePair (Choice options offer)
open SemanticSupport.ChoiceMatching.Relations (Scheme)

set_option maxHeartbeats 1800000

/-- Between distinct chains, binary conflicts exhaust exactly the reuse of a
    resource. The position of that resource may differ in every chain. -/
def Colours (sizes : Lengths) (carrier ticket : Names) (pairs : CNF Nat) (colour : Nat → Nat) : Prop :=
  ∀ i < sizes.length, ∀ j < Width sizes i, ∀ a < sizes.length, ∀ b < Width sizes a, i ≠ a →
    (clash (formula sizes carrier ticket pairs) (ticket i j) (ticket a b) = true ↔
      colour (ticket i j) = colour (ticket a b))

theorem scheme_from_colours {sizes : Lengths} {carrier ticket : Names} {pairs f : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    (live : ∀ i < sizes.length, 0 < Width sizes i)
    (view : SameView f (formula sizes carrier ticket pairs)) {colour : Nat → Nat}
    (law : Colours sizes carrier ticket pairs colour) :
    Scheme (compatible f) (options (work f).1.zipIdx) (fun a => (colour a.2.1,0,false)) := by
  let ds := demands f
  let rows := (work f).1
  have dsEq : ds.Perm ((List.range sizes.length).map (menu sizes ticket)) := by
    have related := demands_permutation view (form_functional ok hp)
    rwa [form_demands ok hp] at related
  have unique : ds.Nodup := by
    apply dsEq.nodup_iff.mpr ((List.nodup_range (n := sizes.length)).map_on ?_)
    intro i hi j hj eq
    have active : ticket i 0 ∈ menu sizes ticket i :=
      List.mem_reverse.mpr (List.mem_map_of_mem (List.mem_range.mpr (live i (List.mem_range.mp hi))))
    rw [eq] at active
    obtain ⟨p,hp,exactly⟩ := List.mem_map.mp (List.mem_reverse.mp active)
    exact (ok.distinctTicket j (List.mem_range.mp hj) p (List.mem_range.mp hp)
      i (List.mem_range.mp hi) 0 (live i (List.mem_range.mp hi)) exactly).1.symm
  have get (a : Choice) (ha : a ∈ options rows.zipIdx) :
      ∃ hi : a.1 < ds.length, ∃ i < sizes.length, ∃ j < Width sizes i,
        ds[a.1] = menu sizes ticket i ∧ a.2.1 = ticket i j := by
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    obtain ⟨inside,matchRow⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hd)
    have hi : d.2 < ds.length := by simpa [rows,work,positiveRows] using inside
    have eq : rows[d.2] = ds[d.2].map (fun v => (v,true)) := rows_at _ hi
    have shown : l ∈ ds[d.2].map (fun v => (v,true)) := eq ▸ (matchRow.symm ▸ hl)
    obtain ⟨v,hv,vl⟩ := List.mem_map.mp shown
    obtain ⟨i,hi',read⟩ := List.mem_map.mp (dsEq.mem_iff.mp (List.getElem_mem hi))
    have inMenu : v ∈ menu sizes ticket i := read.symm ▸ hv
    obtain ⟨j,hj,id⟩ := List.mem_map.mp (List.mem_reverse.mp inMenu)
    exact ⟨hi,i,List.mem_range.mp hi',j,List.mem_range.mp hj,read.symm,
      (congrArg Prod.fst vl).symm.trans id.symm⟩
  intro a ha b hb apart
  obtain ⟨iIn,i,hi,j,hj,ra,aEq⟩ := get a ha
  obtain ⟨uIn,u,hu,v,hv,rb,bEq⟩ := get b hb
  have other : i ≠ u := by
    intro same
    exact apart (unique.getElem_inj_iff.mp (ra.trans (same.symm ▸ rb.symm)))
  have exactClash : clash f a.2.1 b.2.1 = true ↔ colour a.2.1 = colour b.2.1 := by
    rw [aEq,bEq,view.conflicts]
    exact law i hi j hj u hu v hv other
  by_cases equal : colour a.2.1 = colour b.2.1
  · simp [compatible,exactClash.mpr equal,equal]
  · have off : clash f a.2.1 b.2.1 = false := Bool.eq_false_of_not_eq_true
      (fun yes => equal (exactClash.mp yes))
    simp [compatible,off,equal]

theorem solve_coloured {sizes : Lengths} {carrier ticket : Names} {pairs f : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    (live : ∀ i < sizes.length, 0 < Width sizes i)
    (rel : Arranged f (formula sizes carrier ticket pairs)) {colour : Nat → Nat}
    (law : Colours sizes carrier ticket pairs colour) :
    ∃ b, solve f = some b ∧ (b = true ↔ f.Satisfiable) :=
  solve_ragged ok hp rel (scheme_from_colours ok hp live (form_view ok hp rel) law)

#print axioms scheme_from_colours
#print axioms solve_coloured

end CanonicalResidual.ChainMatching.Resource
