import ResidualTwoRowBinaryTwinsBarrier
import ResidualPhaseRelativeBorderClauseRefutationNative

/-! Falsifying the two retained literals of a ternary row forces its third
literal. Close this one forced unit before testing the incident binary rows. -/
namespace CanonicalResidual.LinearPivotUnitBinary

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth ProjectionWidth.RelativeBorder
open PhaseSubclause (removeLiteral)
open DistinctSupports (support support_mem)

abbrev Lit := Literal Nat
abbrev Row := Clause Nat

def touches (p : Row × Row) : Bool := p.2.any fun t => p.1.any fun l => l.1 == t.1

theorem touches_exact {r s : Row} : touches (r,s) = true ↔ ∃ v ∈ support r, v ∈ support s := by
  simp only [touches,List.any_eq_true,beq_iff_eq,support_mem]
  constructor
  · rintro ⟨t,ht,l,hl,same⟩
    exact ⟨t.1,⟨l,hl,same⟩,t,ht,rfl⟩
  · rintro ⟨v,⟨l,hl,lv⟩,t,ht,tv⟩
    exact ⟨t,ht,l,hl,lv.trans tv.symm⟩

def incident (p : CNF Nat × Row) : CNF Nat := p.1.filter fun s => touches (p.2,s)

def pins (p : Row × Lit) : Row := p.2 :: (removeLiteral p.1 p.2).map Unate.flip

theorem pins_support {r : Row} {l : Lit} (hit : l ∈ r) : ((pins (r,l)).map Prod.fst).toFinset = support r := by
  ext v
  simp only [List.mem_toFinset,List.mem_map,support_mem]
  constructor
  · rintro ⟨t,used,rfl⟩
    rcases List.mem_cons.mp used with equal | tail
    · exact ⟨l,hit,congrArg Prod.fst equal.symm⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp tail
      exact ⟨u,(List.mem_filter.mp hu).1,rfl⟩
  · rintro ⟨t,used,rfl⟩
    by_cases same : t = l
    · exact ⟨l,List.mem_cons.mpr (.inl rfl),congrArg Prod.fst same.symm⟩
    · have remains : t ∈ removeLiteral r l := List.mem_filter.mpr ⟨used,bne_iff_ne.mpr same⟩
      exact ⟨Unate.flip t,List.mem_cons.mpr (.inr (List.mem_map_of_mem remains)),rfl⟩

private theorem restrict_mono {f g : CNF Nat} (sub : f ⊆ g) (ps : Row) : f.restrictList ps ⊆ g.restrictList ps := by
  induction ps generalizing f g with
  | nil => exact sub
  | cons l ls ih =>
    apply ih
    intro r hr
    obtain ⟨s,used,off,eq⟩ := CNF.mem_restrict.mp hr
    exact CNF.mem_restrict.mpr ⟨s,sub used,off,eq⟩

private theorem origin {f : CNF Nat} {ps r : Row} (used : r ∈ f.restrictList ps) :
    ∃ s ∈ f, r ∈ CNF.restrictList ([s] : CNF Nat) ps := by
  induction ps generalizing f with
  | nil => exact ⟨r,used,List.mem_cons_self⟩
  | cons l ls ih =>
    obtain ⟨d,hd,child⟩ := ih used
    obtain ⟨s,hs,off,eq⟩ := CNF.mem_restrict.mp hd
    have mid : d ∈ CNF.restrict ([s] : CNF Nat) l.1 l.2 := CNF.mem_restrict.mpr ⟨s,List.mem_cons_self,off,eq⟩
    exact ⟨s,hs,restrict_mono (fun t ht => (List.mem_singleton.mp ht).symm ▸ mid) ls child⟩

theorem incident_exact {f : CNF Nat} (wide : ∀ r ∈ f,r.length = 3) {r : Row} {p : Lit} (pivot : p ∈ r)
    (d : Row) : d ∈ HornHull.binaryPart (f.restrictList (pins (r,p))) ↔
      d ∈ (incident (f,r)).restrictList (pins (r,p)) := by
  constructor
  · intro found
    obtain ⟨restricted,short⟩ := List.mem_filter.mp found
    obtain ⟨s,hs,child⟩ := origin restricted
    have touch : touches (r,s) = true := by
      by_contra away
      obtain ⟨t,ht,eq⟩ := HornPair.restrictList_view child
      have equal : t = s := List.mem_singleton.mp ht
      subst t
      rw [pins_support pivot] at eq
      have all : s.filter (fun l => decide (l.1 ∉ support r)) = s := by
        apply List.filter_eq_self.mpr
        intro l used
        exact decide_eq_true (fun on => away (touches_exact.mpr ⟨l.1,on,support_mem.mpr ⟨l,used,rfl⟩⟩))
      have thin : d.length ≤ 2 := Obstruction.binary_width _ d found
      rw [eq,all,wide s hs] at thin
      omega
    have inside : s ∈ incident (f,r) := List.mem_filter.mpr ⟨hs,touch⟩
    exact restrict_mono (fun t ht => (List.mem_singleton.mp ht).symm ▸ inside) _ child
  · intro localRow
    obtain ⟨s,hs,eq⟩ := HornPair.restrictList_view localRow
    obtain ⟨inF,meet⟩ := List.mem_filter.mp hs
    have inSource : d ∈ f.restrictList (pins (r,p)) := restrict_mono (fun _ h => (List.mem_filter.mp h).1) _ localRow
    apply List.mem_filter.mpr
    refine ⟨inSource,decide_eq_true ?_⟩
    obtain ⟨v,onR,onS⟩ := touches_exact.mp meet
    obtain ⟨l,used,same⟩ := support_mem.mp onS
    rw [pins_support pivot] at eq
    have off : l ∉ d := by rw [eq]; simp [same,onR]
    have sub : d.Sublist s := eq ▸ List.filter_sublist
    have strictly := lt_of_le_of_ne sub.length_le (fun eq => off ((sub.eq_of_length eq).symm ▸ used))
    have three := wide s inF
    omega

theorem incident_binary_on_linear {f : CNF Nat} (shape : HornPair.LinearThree f) {r : Row} (used : r ∈ f)
    {p : Lit} (pivot : p ∈ r) {d : Row} (kept : d ∈ (incident (f,r)).restrictList (pins (r,p))) : d.length = 2 := by
  have upper := Obstruction.binary_width _ _ ((incident_exact (fun r hr => (shape.1 r hr).1) pivot d).mpr kept)
  obtain ⟨s,seen,child⟩ := origin kept
  obtain ⟨inF,_⟩ := List.mem_filter.mp seen
  have other : s ≠ r := by
    rintro rfl
    have empty : CNF.restrict ([s] : CNF Nat) p.1 p.2 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      obtain ⟨row,one,off,_⟩ := CNF.mem_restrict.mp ht
      obtain rfl := List.mem_singleton.mp one
      exact off pivot
    change d ∈ (CNF.restrict ([s] : CNF Nat) p.1 p.2).restrictList _ at child
    rw [empty] at child
    have staysEmpty (ps : Row) : CNF.restrictList ([] : CNF Nat) ps = [] := by
      induction ps with
      | nil => rfl
      | cons p ps ih => exact ih
    rw [staysEmpty] at child
    exact List.not_mem_nil child
  obtain ⟨t,inSingle,eq⟩ := HornPair.restrictList_view child
  have equal : t = s := List.mem_singleton.mp inSingle
  subst t
  rw [pins_support pivot] at eq
  have low := HornPair.row_width s (support r)
  rw [← eq] at low
  have part := Finset.card_sdiff_add_card_inter (support s) (support r)
  have meet := shape.2 s inF r used other
  have three := (shape.1 s inF).2
  omega

def refutes (p : (CNF Nat × Row) × Lit) : Bool := ClauseRefutation.refutes p.1.1 (pins (p.1.2,p.2))

theorem local_test_exact {f : CNF Nat} (wide : ∀ r ∈ f,r.length = 3) {r : Row} {p : Lit} (pivot : p ∈ r) :
    refutes ((incident (f,r),r),p) = refutes ((f,r),p) := by
  have localWide (s : Row) (hs : s ∈ incident (f,r)) : s.length = 3 := wide s (List.mem_filter.mp hs).1
  have same (d : Row) :
      d ∈ HornHull.binaryPart ((incident (f,r)).restrictList (pins (r,p))) ↔
        d ∈ HornHull.binaryPart (f.restrictList (pins (r,p))) := by
    rw [incident_exact wide pivot,incident_exact localWide pivot]
    have idem : incident (incident (f,r),r) = incident (f,r) := by simp [incident,List.filter_filter]
    rw [idem]
  dsimp only [refutes,ClauseRefutation.refutes]
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  rw [TwoSAT.solve_eq_true_iff_mem,TwoSAT.solve_eq_true_iff_mem]
  have all (a : Nat → Bool) :
      (HornHull.binaryPart ((incident (f,r)).restrictList (pins (r,p)))).eval a = true ↔
      (HornHull.binaryPart (f.restrictList (pins (r,p)))).eval a = true := by
    simp only [CNF.eval_eq_true_iff,same]
  exact and_congr (iff_of_true (Obstruction.binary_width _) (Obstruction.binary_width _)) (exists_congr all)

theorem refutes_imp_body {f : CNF Nat} {r : Row} (used : r ∈ f) {p : Lit} (pivot : p ∈ r)
    (no : refutes ((incident (f,r),r),p) = true) {a : Nat → Bool} (yes : f.eval a = true) :
    (removeLiteral r p).eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro notBody
  have allOff : ¬ Twin.BinaryConsequences.Hit a (removeLiteral r p).toFinset := fun hit =>
    Bool.false_ne_true (notBody.symm.trans ((Twin.BinaryConsequences.hit_toFinset ..).mp hit))
  have onPivot : a p.1 = p.2 := by
    obtain ⟨l,inRow,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r used)
    by_cases equal : l = p
    · exact equal ▸ on
    · exact (allOff ⟨l,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨inRow,bne_iff_ne.mpr equal⟩),on⟩).elim
  have localModel : (incident (f,r)).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun s hs =>
    (CNF.eval_eq_true_iff ..).mp yes s (List.mem_filter.mp hs).1
  apply ClauseRefutation.refutes_sound no localModel
  intro l used
  rcases List.mem_cons.mp used with rfl | tail
  · exact onPivot
  · obtain ⟨t,inBody,rfl⟩ := List.mem_map.mp tail
    have off : a t.1 ≠ t.2 := fun h => allOff ⟨t,List.mem_toFinset.mpr inBody,h⟩
    exact (BinaryClauseMinimum.negated_value a t).mpr off

end CanonicalResidual.LinearPivotUnitBinary
