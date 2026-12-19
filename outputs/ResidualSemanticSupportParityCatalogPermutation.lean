import ResidualSemanticSupportParityCatalogExamples

/-! The parity catalog depends on signed-literal membership, independently of literal order. -/
namespace CanonicalResidual.SemanticSupport.ParityCatalog

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (nameFormula)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BlindTriples (read_word)

def RowsInto (f g : CNF Nat) : Prop := ∀ r ∈ f, ∃ s ∈ g, r.Perm s

theorem clause_eval_perm {r s : Clause Nat} (perm : r.Perm s) (a : Nat → Bool) : r.eval a = s.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,perm.mem_iff]

private theorem names_perm {r s : Clause Nat} (perm : r.Perm s) : (names r).Perm (names s) :=
  (perm.map Prod.fst).dedup

private theorem parity_perm {ns ms : List Nat} (perm : ns.Perm ms) (a : Nat → Bool) :
    wordParity (ns.map a) = wordParity (ms.map a) := by
  simp only [wordParity_eq_sum]
  exact (perm.map a).sum_eq

private theorem fit_perm {ns ms : List Nat} {r s : Clause Nat} (scope : ns.Perm ms) (row : r.Perm s) :
    fitsScope ns r = fitsScope ms s := by
  have sign (l : Literal Nat) : r.contains l = s.contains l := by
    exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (row.mem_iff.trans List.contains_iff_mem.symm))
  apply Bool.eq_iff_iff.mpr
  simp only [fitsScope,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,row.mem_iff,scope.mem_iff,sign]

theorem complete_assignment_iff (f : CNF Nat) (ns : List Nat) (b : Bool) (unique : ns.Nodup) :
    complete f ns b = true ↔ ns ≠ [] ∧
      ∀ a : Nat → Bool, wordParity (ns.map a) = b → ∃ r ∈ f, fitsScope ns r = true ∧ r.eval a = false := by
  rw [complete_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro full a tag
    have inside : ns.map a ∈ parityWords ns.length b := (mem_parityWords _ _ _).mpr ⟨List.length_map _,tag⟩
    obtain ⟨_,r,hr,fit,key⟩ := (mem_forbidden f ns b _).mp (full inside)
    exact ⟨r,hr,fit,(fingerprint_exact fit a).mpr key.symm⟩
  · intro exactRows w hw
    obtain ⟨len,tag⟩ := (mem_parityWords _ _ _).mp hw
    let a := SAT.assignment (nameFormula ns) w
    have read : ns.map a = w := read_word unique len
    obtain ⟨r,hr,fit,no⟩ := exactRows a (read ▸ tag)
    have key := (fingerprint_exact fit a).mp no
    exact (mem_forbidden f ns b w).mpr ⟨tag,r,hr,fit,key.symm.trans read⟩

private theorem complete_transport {f g : CNF Nat} (rows : RowsInto f g) {ns ms : List Nat}
    (scope : ns.Perm ms) (unique : ns.Nodup) (b : Bool) (h : complete f ns b = true) :
    complete g ms b = true := by
  obtain ⟨nonempty,full⟩ := (complete_assignment_iff f ns b unique).mp h
  apply (complete_assignment_iff g ms b (scope.nodup_iff.mp unique)).mpr
  refine ⟨fun nil => nonempty (List.Perm.nil_eq (nil ▸ scope.symm)).symm,?_⟩
  intro a tag
  obtain ⟨r,hr,fit,bad⟩ := full a ((parity_perm scope a).trans tag)
  obtain ⟨s,hs,perm⟩ := rows r hr
  exact ⟨s,hs,(fit_perm scope perm).symm.trans fit,(clause_eval_perm perm a).symm.trans bad⟩

private theorem selected_transport {f g : CNF Nat} (rows : RowsInto f g) {q : Key} (found : q ∈ selected f) :
    ∃ p ∈ selected g, q.1.Perm p.1 ∧ q.2 = p.2 := by
  have row : ∃ r ∈ f, names r = q.1 := by
    have key := (List.mem_filter.mp found).1
    obtain ⟨ns,b⟩ := q
    cases b <;> simpa [candidates,List.mem_map] using key
  obtain ⟨r,hr,eq⟩ := row
  obtain ⟨s,hs,perm⟩ := rows r hr
  have scopes : q.1.Perm (names s) := eq ▸ names_perm perm
  have unique : q.1.Nodup := eq ▸ List.nodup_dedup _
  have full := complete_transport rows scopes unique q.2 (List.mem_filter.mp found).2
  exact ⟨(names s,q.2),selected_of_scope hs _ full,scopes,rfl⟩

private theorem equation_perm {p q : Key} (scope : p.1.Perm q.1) (rhs : p.2 = q.2) (a : Nat → Bool) :
    (equation p).Holds a ↔ (equation q).Holds a := by
  simp only [equation,AffineEquation.Holds,← wordParity_eq_sum,parity_perm scope a,rhs]

private theorem model_transport {f g : CNF Nat} (rows : RowsInto f g) (a : Nat → Bool)
    (model : (extract g).Holds a) : (extract f).Holds a := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨q,hq,scope,rhs⟩ := selected_transport rows hp
  exact (equation_perm scope rhs a).mpr (model (equation q) (List.mem_map_of_mem hq))

private theorem excludes_perm {p q : Key} {r s : Clause Nat} (scope : p.1.Perm q.1) (rhs : p.2 = q.2)
    (row : r.Perm s) : excludes p r = excludes q s := by
  have agree (v : Nat) : r.contains (v,false) = s.contains (v,false) :=
    Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (row.mem_iff.trans List.contains_iff_mem.symm))
  have parity : wordParity (fingerprint p.1 r) = wordParity (fingerprint q.1 s) := by
    unfold fingerprint
    simp only [agree]
    exact parity_perm scope _
  simp only [excludes,fit_perm scope row,parity,rhs]

private theorem covered_transport {f g : CNF Nat} (rows : RowsInto f g) {r s : Clause Nat} (row : r.Perm s)
    (covered : ((selected f).any fun p => excludes p r) = true) : ((selected g).any fun q => excludes q s) = true := by
  obtain ⟨p,hp,hit⟩ := List.any_eq_true.mp covered
  obtain ⟨q,hq,scope,rhs⟩ := selected_transport rows hp
  exact List.any_eq_true.mpr ⟨q,hq,(excludes_perm scope rhs row).symm.trans hit⟩

private theorem cleared_transport {f g : CNF Nat} (out : RowsInto f g) (back : RowsInto g f)
    (clear : (residue f).isEmpty = true) : (residue g).isEmpty = true := by
  apply List.isEmpty_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s hs
  obtain ⟨r,hr,perm⟩ := back s (List.mem_filter.mp hs).1
  have covered : ((selected f).any fun p => excludes p r) = true := by
    by_contra h
    have alive : r ∈ residue f := List.mem_filter.mpr ⟨hr,by simpa using h⟩
    rw [List.isEmpty_iff.mp clear] at alive
    exact List.not_mem_nil alive
  have gone := covered_transport out perm.symm covered
  have left := (List.mem_filter.mp hs).2
  change (!((selected g).any fun q => excludes q s)) = true at left
  rw [gone] at left
  contradiction

theorem attempt_row_permutations {f g : CNF Nat} (out : RowsInto f g) (back : RowsInto g f) :
    attempt f = attempt g := by
  have emptyRow {f g : CNF Nat} (rel : RowsInto f g) (h : f.any List.isEmpty = true) : g.any List.isEmpty = true := by
    obtain ⟨r,hr,empty⟩ := List.any_eq_true.mp h
    obtain ⟨s,hs,perm⟩ := rel r hr
    exact List.any_eq_true.mpr ⟨s,hs,List.isEmpty_iff.mpr (List.Perm.nil_eq ((List.isEmpty_iff.mp empty) ▸ perm)).symm⟩
  have empty := Bool.eq_iff_iff.mpr ⟨emptyRow out,emptyRow back⟩
  have xor : XORSAT.solve (extract f) = XORSAT.solve (extract g) := by
    apply Bool.eq_iff_iff.mpr
    rw [XORSAT.solve_eq_true_iff,XORSAT.solve_eq_true_iff]
    exact exists_congr fun a => ⟨model_transport back a,model_transport out a⟩
  have clear := Bool.eq_iff_iff.mpr ⟨cleared_transport out back,cleared_transport back out⟩
  simp only [attempt,empty,xor,clear]

theorem reject_mono {f g : CNF Nat} (rows : RowsInto f g) (rejected : attempt f = some false) :
    attempt g = some false := by
  by_cases empty : f.any List.isEmpty = true
  · obtain ⟨r,hr,small⟩ := List.any_eq_true.mp empty
    obtain ⟨s,hs,perm⟩ := rows r hr
    have nil : s = [] := (List.Perm.nil_eq ((List.isEmpty_iff.mp small) ▸ perm)).symm
    have hit : g.any List.isEmpty = true := List.any_eq_true.mpr ⟨s,hs,List.isEmpty_iff.mpr nil⟩
    simp [attempt,hit]
  have no : XORSAT.solve (extract f) = false := by
    cases h : XORSAT.solve (extract f)
    · rfl
    · cases clear : (residue f).isEmpty <;> simp [attempt,empty,h,clear] at rejected
  have still : XORSAT.solve (extract g) = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp accepted
    have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,model_transport rows a model⟩
    rw [no] at yes
    contradiction
  simp [attempt,still]

end CanonicalResidual.SemanticSupport.ParityCatalog
