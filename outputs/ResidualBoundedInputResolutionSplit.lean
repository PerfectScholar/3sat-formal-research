import ResidualBoundedInputResolution
import ResidualSemanticSupportSplitDecodeTseitin
import ResidualSemanticSupportSplitRetagAssembly

/-! Recover each disjunction from a contained split chain without identifying a global layout. -/
namespace CanonicalResidual.BoundedInputResolution

open Cslib Cslib.Logic.PL Cslib.Complexity Finset BitString SemanticSupport
open ParityCatalog (RowsInto)

private theorem drop_absent (l : Literal Nat) (r : Clause Nat) (absent : l ∉ r) : without l r = r := by
  apply List.filter_eq_self.mpr
  intro v used
  exact bne_iff_ne.mpr (fun eq => absent (eq ▸ used))

private theorem drop_cons (l : Literal Nat) (r : Clause Nat) : without l (l::r) = without l r := by
  simp [without]

private theorem join_perm {r s p q : Clause Nat} (left : r.Perm p) (right : s.Perm q) (l : Literal Nat) :
    (join r s l).Perm (join p q l) := (left.filter _).append (right.filter _)

private theorem emits {f : CNF Nat} {k : Nat} {r s : Clause Nat} {l : Literal Nat}
    (original : r ∈ f) (learned : s ∈ learn f k) (left : l ∈ r) (right : opposite l ∈ s) :
    join r s l ∈ learn f (k+1) :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,original,List.mem_flatMap.mpr ⟨s,learned,
    List.mem_map_of_mem (List.mem_filter.mpr ⟨left,List.contains_iff_mem.mpr right⟩)⟩⟩)

theorem learn_resolve {f : CNF Nat} {k : Nat} {r s : Clause Nat} {l : Literal Nat}
    (original : r ∈ f) (learned : s ∈ learn f k) (left : l ∈ r) (right : opposite l ∈ s) :
    join r s l ∈ learn f (k+1) := emits original learned left right

theorem learn_mono {f g : CNF Nat} (placed : RowsInto f g) (k : Nat) : RowsInto (learn f k) (learn g k) := by
  induction k with
  | zero => exact placed
  | succ k ih =>
    intro r hr
    rcases List.mem_append.mp hr with old | added
    · obtain ⟨s,hs,perm⟩ := ih r old
      exact ⟨s,learn_step g k hs,perm⟩
    · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp added
      obtain ⟨q,hq,step⟩ := List.mem_flatMap.mp h
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp step
      obtain ⟨left,liveL,permL⟩ := placed p hp
      obtain ⟨right,liveR,permR⟩ := ih q hq
      have lits := List.mem_filter.mp hl
      have hit := emits liveL liveR (permL.mem_iff.mp lits.1) (permR.mem_iff.mp (List.contains_iff_mem.mp lits.2))
      exact ⟨join left right l,hit,join_perm permL permR l⟩

theorem attempt_reject_mono {f g : CNF Nat} (placed : RowsInto f g) (k : Nat)
    (rejected : attempt k f = some false) : attempt k g = some false :=
  ParityCatalog.reject_mono (learn_mono placed k) rejected

private theorem chain (f : CNF Nat) (fresh : Nat ↪ Nat) (j : Nat) (first : Literal Nat) (tail : Clause Nat)
    (start : ∀ i, j ≤ i → first.1 ≠ fresh i)
    (payload : ∀ l ∈ tail, ∀ i, l.1 ≠ fresh i)
    (present : RowsInto (Clause.splitAux fresh j first tail) f) :
    ∃ r ∈ learn f (tail.length-2), (first::tail).Perm r := by
  fun_induction Clause.splitAux fresh j first tail with
  | case1 j first a b c tail ih =>
    let left : Clause Nat := [first,a,(fresh j,true)]
    let right : Clause Nat := (fresh j,false)::b::c::tail
    let pivot : Literal Nat := (fresh j,true)
    have notFirst : pivot ≠ first := fun eq => start j le_rfl (congrArg Prod.fst eq).symm
    have notA : pivot ≠ a := fun eq => payload a List.mem_cons_self j (congrArg Prod.fst eq).symm
    have noRight : opposite pivot ∉ b::c::tail := by
      intro live
      exact payload (opposite pivot) (List.mem_cons_of_mem _ live) j rfl
    have same : join left right pivot = first::a::b::c::tail := by
      have h : without pivot left = [first,a] := by
        change without pivot [first,a,pivot] = _
        simp only [without,List.filter_cons,bne_iff_ne,Ne.symm notFirst,Ne.symm notA,ne_eq,
          not_false_eq_true,ite_true,not_true_eq_false,ite_false,List.filter_nil]
      rw [join,h,show right = opposite pivot :: b :: c :: tail from rfl,drop_cons,drop_absent _ _ noRight]
      rfl
    obtain ⟨p,hp,permP⟩ := present left List.mem_cons_self
    obtain ⟨q,hq,permQ⟩ := ih
      (fun i hi eq => (show j ≠ i by omega) (fresh.injective eq))
      (fun l hl => payload l (List.mem_cons_of_mem _ hl))
      (fun r hr => present r (List.mem_cons_of_mem _ hr))
    have pos : pivot ∈ left := by simp [left,pivot]
    have neg : opposite pivot ∈ right := List.mem_cons_self
    have steps : (a::b::c::tail).length - 2 = ((b::c::tail).length - 2)+1 := by
      simp only [List.length_cons]
      omega
    rw [steps]
    refine ⟨join p q pivot,emits hp hq (permP.mem_iff.mp pos) (permQ.mem_iff.mp neg),?_⟩
    rw [← same]
    exact join_perm permP permQ pivot
  | case2 j first tail short =>
    have h : tail.length ≤ 2 := by
      rcases tail with _ | ⟨a,_ | ⟨b,_ | ⟨c,rs⟩⟩⟩
      · simp
      · simp
      · simp
      · exact (short a b c rs rfl).elim
    simpa only [Nat.sub_eq_zero_of_le h,learn] using present (first::tail) List.mem_cons_self

private theorem decoded_block (name : SplitRetag.SplitName ↪ Nat) (i : Nat) (r : Clause Nat) :
    SplitRetag.coded name i r = Clause.split3 (fun j => name (.inr (i,j))) 0 (r.relabel (name ∘ Sum.inl)) := by
  rw [SplitRetag.coded,SplitRetag.split3_relabel,SplitRetag.relabel_comp]
  rfl

theorem learn_split {f wide : CNF Nat} (name : SplitRetag.SplitName ↪ Nat) (k : Nat)
    (width : ∀ r ∈ wide, r.length ≤ 3+k)
    (present : RowsInto (wide.to3CNF.relabel name) f) :
    RowsInto (wide.relabel (name ∘ Sum.inl)) (learn f k) := by
  intro r h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,atI⟩ := List.mem_iff_getElem.mp hs
  have indexed : (s,i) ∈ wide.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi,atI⟩)
  rw [← SplitRetag.encoded_formula] at present
  let fresh : Nat ↪ Nat := ⟨fun j => name (.inr (i,j)),fun _ _ eq => (Prod.mk.inj (Sum.inr.inj (name.injective eq))).2⟩
  have block : RowsInto (Clause.split3 fresh 0 (s.relabel (name ∘ Sum.inl))) f := by
    change RowsInto (Clause.split3 (fun j => name (.inr (i,j))) 0 (s.relabel (name ∘ Sum.inl))) f
    rw [← decoded_block name i s]
    intro q hq
    exact present q (List.mem_flatMap.mpr ⟨(s,i),indexed,hq⟩)
  cases s with
  | nil =>
    obtain ⟨p,hp,perm⟩ := block [] (by simp [Clause.split3,Clause.relabel])
    exact ⟨p,learn_le f (Nat.zero_le k) hp,perm⟩
  | cons first tail =>
    have gone : ∀ l ∈ Clause.relabel (name ∘ Sum.inl) (first::tail), ∀ j, l.1 ≠ fresh j := by
      intro l hl j same
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hl
      exact Sum.inl_ne_inr (name.injective same)
    let t := Clause.relabel (name ∘ Sum.inl) tail
    let p := Prod.map (name ∘ Sum.inl) id first
    obtain ⟨q,hq,perm⟩ := chain f fresh 0 p t (fun j _ => gone p List.mem_cons_self j)
      (fun l hl j => gone l (List.mem_cons_of_mem _ hl) j) block
    have fit := width _ hs
    have budget : t.length-2 ≤ k := by
      simp only [t,Clause.length_relabel,List.length_cons] at fit ⊢
      omega
    exact ⟨q,learn_le f budget hq,perm⟩

theorem attempt_split_odd {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (edgeName : E ↪ Nat) (name : SplitRetag.SplitName ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected) (odd : parityOn univ charge = true)
    {k : Nat} (degree : ∀ v, (Multigraph.incidence ends v).card ≤ 3+k)
    {f : CNF Nat} (present : RowsInto (((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel name) f) :
    attempt k f = some false := by
  let orig := CNF.tseitinFormula ends charge
  let both : E ↪ Nat := ⟨name ∘ Sum.inl ∘ edgeName, name.injective.comp (Sum.inl_injective.comp edgeName.injective)⟩
  have fit : ∀ r ∈ orig.relabel edgeName, r.length ≤ 3+k := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    simpa only [Clause.length_relabel] using CNF.length_le_of_mem_tseitinFormula degree hq
  have recovered := learn_split name k fit present
  have form : (orig.relabel edgeName).relabel (name ∘ Sum.inl) = orig.relabel both := by
    simp only [CNF.relabel,List.map_map,Function.comp_def,SplitRetag.relabel_comp,both]
    rfl
  rw [form] at recovered
  have original : ParityCatalog.attempt (orig.relabel both) = some false := by
    simpa only [SplitDecode.attempt_roundtrip,odd,Bool.not_true] using
      SplitDecode.attempt_tseitin ends charge both connected
  exact ParityCatalog.reject_mono recovered original

end CanonicalResidual.BoundedInputResolution
