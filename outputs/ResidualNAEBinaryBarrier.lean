import ResidualBinaryBackground
import ResidualTwoTerminalNAEBarrier
import ResidualTwoTerminalEntry

/-! High-girth not-all-equal formulas survive the binary lookahead and batch shortcuts. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

theorem support_row (e : Finset Nat) (b : Bool) : DistinctSupports.support (row e b) = e := by
  ext v
  simp [DistinctSupports.support,row,List.map_map,Function.comp_def]

theorem shape_encode {edges : Hypergraph} (size : ThreeUniform edges) :
    ∀ r ∈ encode edges, r.length = 3 ∧ (DistinctSupports.support r).card = 3 := by
  intro r hr
  obtain ⟨e,he,b,rfl⟩ := mem_encode.mp hr
  exact ⟨by simp [row,size e he],by rw [support_row,size e he]⟩

theorem overlap_small {edges : Hypergraph} (size : ThreeUniform edges) (expand : LargeUnions edges 2)
    {e q : Finset Nat} (he : e ∈ edges) (hq : q ∈ edges) (different : e ≠ q) :
    (e ∩ q).card ≤ 1 := by
  let pair : Hypergraph := {e,q}
  have contained : pair ⊆ edges := by
    intro g hg
    simp only [pair,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact he
    · exact hq
  have count : pair.card = 2 := by simp [pair,different]
  have union : pair.biUnion id = e ∪ q := by
    ext v
    simp [pair]
  have total := expand pair contained (Finset.card_pos.mp (by omega)) count.le
  rw [count,union] at total
  have overlap := Finset.card_union_add_card_inter e q
  rw [size e he,size q hq] at overlap
  omega

def pinnedBackground (edges : Hypergraph) (p : Nat) (b : Bool) (a : Nat → Bool) : Prop :=
  a p = b ∧ ∀ e ∈ edges, p ∈ e → Mixed e a

theorem pinned_free {edges : Hypergraph} (size : ThreeUniform edges) (expand : LargeUnions edges 2)
    {e : Finset Nat} (he : e ∈ edges) {p : Nat} (off : p ∉ e) (b c : Bool) :
    LocalBinary.FreeOn (pinnedBackground edges p b) (row e c) := by
  intro x
  let a (v : Nat) := if v = p then b else if v ∈ e then x v else !b
  have atPin : a p = b := by simp [a]
  refine ⟨a,⟨atPin,?_⟩,?_⟩
  · intro q hq on
    have different : q ≠ e := fun eq => off (eq ▸ on)
    have count := overlap_small size expand hq he different
    have few := (Finset.card_insert_le (a := p) (s := q ∩ e))
    have more : (insert p (q ∩ e)).card < q.card := by
      rw [size q hq]
      omega
    obtain ⟨w,hw,outside⟩ := Finset.exists_mem_notMem_of_card_lt_card more
    have apart : w ≠ p := fun eq => outside (Finset.mem_insert.mpr (Or.inl eq))
    have notIn : w ∉ e := fun old => outside (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hw,old⟩))
    have opposite : a w = !b := by simp [a,apart,notIn]
    cases b
    · exact ⟨w,hw,p,on,opposite,atPin⟩
    · exact ⟨p,on,w,hw,atPin,opposite⟩
  · rintro ⟨v,s⟩ used
    have inside := (mem_row.mp used).1
    have different : v ≠ p := fun eq => off (eq ▸ inside)
    simp [a,different,inside]

theorem exists_nonincident {edges : Hypergraph} (size : ThreeUniform edges)
    (bad : ¬ ∃ a, Coloring edges a) (p : Nat) : ∃ e ∈ edges, p ∉ e := by
  by_contra missing
  apply bad
  refine ⟨fun v => decide (v ≠ p),fun e he => ?_⟩
  have on : p ∈ e := by by_contra off; exact missing ⟨e,he,off⟩
  have more : ({p} : Finset Nat).card < e.card := by simp [size e he]
  obtain ⟨v,hv,away⟩ := Finset.exists_mem_notMem_of_card_lt_card more
  exact ⟨v,hv,p,on,by simpa using away,by simp⟩

private theorem pin_start {edges : Hypergraph} (size : ThreeUniform edges) (p : Nat) (b : Bool) :
    LocalBinary.start (BinaryLookahead.pin (encode edges) p b) = ([[(p,b)]],encode edges) := by
  have original := BinaryPairScan.start_ternary (encode edges) (fun r hr => (shape_encode size r hr).1)
  have first : (encode edges).filter LocalBinary.isBinary = [] := congrArg Prod.fst original
  have second : (encode edges).filter (fun r => !LocalBinary.isBinary r) = encode edges :=
    congrArg Prod.snd original
  have unit : LocalBinary.isBinary [(p,b)] = true := rfl
  simp [BinaryLookahead.pin,LocalBinary.start,unit,first,second]

theorem phase_declines {edges : Hypergraph} (size : ThreeUniform edges) (expand : LargeUnions edges 2)
    (bad : ¬ ∃ a, Coloring edges a) (p : Nat) (b : Bool) :
    BinaryLookahead.phase (encode edges) p b = none := by
  obtain ⟨e,he,off⟩ := exists_nonincident size bad p
  have kept := LocalBinary.saturation_keeps_free (background := pinnedBackground edges p b)
    (pin_start size p b) (by simp [LocalBinary.Binary])
    (fun a h => by simpa [CNF.eval_cons,Clause.eval_cons,Literal.eval] using h.1)
    (shape_encode size) (fun r hr => by
      obtain ⟨q,hq,c,rfl⟩ := mem_encode.mp hr
      by_cases on : p ∈ q
      · left
        intro a h
        obtain ⟨x,hx,y,hy,first,second⟩ := h.2 q hq on
        cases c
        · exact eval_row.mpr ⟨y,hy,second⟩
        · exact eval_row.mpr ⟨x,hx,first⟩
      · exact Or.inr (pinned_free size expand hq on b c))
    (mem_encode.mpr ⟨e,he,true,rfl⟩) (pinned_free size expand he off b true)
  have nonempty : (LocalBinary.saturate (BinaryLookahead.pin (encode edges) p b)).2.isEmpty = false := by
    cases eq : (LocalBinary.saturate (BinaryLookahead.pin (encode edges) p b)).2.isEmpty
    · rfl
    · rw [List.isEmpty_iff.mp eq] at kept
      exact (List.not_mem_nil kept).elim
  simp [BinaryLookahead.phase,LocalBinary.tryBinary,LocalBinary.finishBinary,nonempty]

theorem lookahead_declines {edges : Hypergraph} (size : ThreeUniform edges) (expand : LargeUnions edges 2)
    (bad : ¬ ∃ a, Coloring edges a) : BinaryLookahead.tryLook (encode edges) = none := by
  have width : BinaryLookahead.widthTest (encode edges) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (shape_encode size r hr).1.le)
  have none : BinaryLookahead.scan (encode edges) = none := by
    apply BinaryLookahead.scan_declines
    intro p _
    simp [BinaryLookahead.tryAt,BinaryLookahead.combine,phase_declines size expand bad]
  simp [BinaryLookahead.tryLook,width,none]

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.pinned_free
#print axioms CanonicalResidual.NAE.lookahead_declines
