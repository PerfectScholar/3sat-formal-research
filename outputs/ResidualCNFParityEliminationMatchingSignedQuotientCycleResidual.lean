import ResidualCNFParityEliminationMatchingSignedQuotientCycleClasses

/-! For exact ternary source rows, the binary quotient deletes the copy wires
and returns the original constraints under one injective signed renaming. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier
  (Copy cycles cycle_endpoints)
open SignedPropagationSubstitution (signedValue tautology)

local notation "renameLit" => SignedPropagationSubstitution.rename

set_option maxHeartbeats 1250000
set_option maxRecDepth 12500
attribute [local irreducible] copyCoordinate sourceCoordinate contractedCopy
  HornPair.assignmentAt BinaryQuotient.edges BinaryQuotient.prepare

noncomputable def residualRow (f : CNF Nat) (r : Clause Nat) : Clause Nat :=
  r.map (renameLit (sourceCoordinate f))

abbrev contracted (f : CNF Nat) : CNF Nat := BinaryQuotient.prepare (oriented f)

private theorem sourceLiteral_mem {V : Type} {f : CNF V} {r : Clause V} {l : Literal V}
    (hr : r ∈ f) (hl : l ∈ r) : l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩

private theorem signed_comp (a p q : Bool) :
    signedValue (signedValue a p) q = signedValue a (signedValue p q) := by
  cases a <;> cases p <;> cases q <;> rfl

private theorem rewrite_copy_literal {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (repeated : RepeatedNames f) {l : Literal (Copy Nat)} (used : l.1 ∈ f.toThreeOccurrence.vars) :
    renameLit (binaryMap f) (copyLiteral f l) = renameLit (sourceCoordinate f) (l.1.1,l.2) := by
  have agree := contractedCopy_source shape repeated used
  change renameLit (binaryMap f) (copyLiteral f l) =
    ((sourceCoordinate f l.1.1).1,signedValue l.2 (sourceCoordinate f l.1.1).2)
  rw [← agree]
  unfold contractedCopy
  exact congrArg (fun b => ((binaryMap f (copyCoordinate f l.1).1).1,b)) (signed_comp _ _ _)

private theorem rewrite_copy_row {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (repeated : RepeatedNames f) {c : Clause (Copy Nat)} (used : c ∈ f.toThreeOccurrence) :
    (c.map (copyLiteral f)).map (renameLit (binaryMap f)) = residualRow f (c.relabel Prod.fst) := by
  simp only [residualRow,Clause.relabel,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro l hl
  exact rewrite_copy_literal shape repeated (sourceLiteral_mem used hl)

private theorem tautology_perm {r t : Clause Nat} (perm : r.Perm t) :
    tautology r = tautology t := by
  apply Bool.eq_iff_iff.mpr
  simp only [tautology,List.any_eq_true,List.contains_iff_mem,perm.mem_iff]

private theorem opposite_row (s : SignedPropagationSubstitution.Substitution Nat) (x : Nat) :
    tautology [renameLit s (x,false), renameLit s (x,true)] = true := by
  cases bit : (s x).2 <;> simp [tautology,SignedPropagationSubstitution.rename,
    signedValue,PropagationRepair.opposite,bit]

private theorem cycle_tautology {f : CNF Nat} {c : Clause (Copy Nat)} (used : c ∈ cycles f) :
    tautology (residualRow f (c.relabel Prod.fst)) = true := by
  obtain ⟨x,_,link⟩ := List.mem_flatMap.mp used
  obtain ⟨p,hp,q,hq,rfl⟩ := cycle_endpoints link
  have first : p.1 = x := beq_iff_eq.mp (List.mem_filter.mp hp).2
  have second : q.1 = x := beq_iff_eq.mp (List.mem_filter.mp hq).2
  change tautology [renameLit (sourceCoordinate f) (p.1,false),
    renameLit (sourceCoordinate f) (q.1,true)] = true
  rw [first,second]
  exact opposite_row _ _

theorem residualRow_names {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (repeated : RepeatedNames f) {r : Clause Nat} (used : r ∈ f) :
    ((residualRow f r).map Prod.fst).Nodup := by
  have names : (r.map Prod.fst).Nodup := (shape r used).2
  have same : ((r.map Prod.fst).map fun x => (sourceCoordinate f x).1).Nodup := by
    apply (List.nodup_map_iff_inj_on names).mpr
    intro x hx y hy eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact sourceCoordinate_injective shape repeated (sourceLiteral_mem used hp) (sourceLiteral_mem used hq) eq
  simpa only [residualRow,List.map_map,Function.comp_def,SignedPropagationSubstitution.rename] using same

private theorem no_tautology {r : Clause Nat} (names : (r.map Prod.fst).Nodup) :
    tautology r = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨p,hp,hq⟩ := List.any_eq_true.mp hit
  have eq := List.inj_on_of_nodup_map names hp (List.contains_iff_mem.mp hq)
    (show p.1 = (PropagationRepair.opposite p).1 from rfl)
  have opposite : p.2 = !p.2 := congrArg Prod.snd eq
  cases sign : p.2 <;> simp [sign] at opposite

private theorem contract_mem {f : CNF Nat} {r : Clause Nat} :
    r ∈ contracted f ↔ ∃ q ∈ oriented f,
      let u := q.map (renameLit (binaryMap f))
      tautology u = false ∧ r = u.dedup := by
  unfold contracted BinaryQuotient.prepare BinaryQuotient.contract HornPair.clean HornPair.quotientWith
    SignedPropagationSubstitution.rewrite
  simp only [List.mem_dedup,List.mem_map,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨u,⟨⟨q,hq,rfl⟩,plain⟩,rfl⟩
    exact ⟨q,hq,plain,rfl⟩
  · rintro ⟨q,hq,plain,rfl⟩
    exact ⟨_,⟨⟨q,hq,rfl⟩,plain⟩,rfl⟩

theorem contracted_row_forward {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (repeated : RepeatedNames f) {r : Clause Nat} (used : r ∈ contracted f) :
    ∃ c ∈ f, r.Perm (residualRow f c) := by
  have w : WidthThree f := fun r hr => (shape r hr).1.le
  obtain ⟨q,hq,plain,read⟩ := contract_mem.mp used
  obtain ⟨c,hc,perm⟩ := oriented_row_forward w repeated hq
  have proj := perm.map (renameLit (binaryMap f))
  rw [rewrite_copy_row shape repeated hc] at proj
  rcases List.mem_append.mp hc with original | link
  · have ofSource : c.relabel Prod.fst ∈ f := by
      rw [← CNF.relabel_occurrenceClauses f]
      exact List.mem_map_of_mem original
    have names := residualRow_names shape repeated ofSource
    have clean := proj.symm.nodup (names.of_map Prod.fst)
    refine ⟨_,ofSource,?_⟩
    rwa [read,List.dedup_eq_self.mpr clean]
  · have taut := (tautology_perm proj).trans (cycle_tautology link)
    rw [plain] at taut
    cases taut

theorem contracted_row_reverse {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (repeated : RepeatedNames f) {c : Clause Nat} (used : c ∈ f) :
    ∃ r ∈ contracted f, r.Perm (residualRow f c) := by
  have w : WidthThree f := fun r hr => (shape r hr).1.le
  have mapped := used
  rw [← CNF.relabel_occurrenceClauses f] at mapped
  obtain ⟨body,hb,rfl⟩ := List.mem_map.mp mapped
  have hc : body ∈ f.toThreeOccurrence := List.mem_append_left _ hb
  obtain ⟨q,hq,perm⟩ := oriented_row_reverse w repeated hc
  have proj := perm.map (renameLit (binaryMap f))
  rw [rewrite_copy_row shape repeated hc] at proj
  have names := residualRow_names shape repeated used
  have clean := proj.symm.nodup (names.of_map Prod.fst)
  have plain := (tautology_perm proj).trans (no_tautology names)
  exact ⟨_,contract_mem.mpr ⟨q,hq,plain,(List.dedup_eq_self.mpr clean).symm⟩,proj⟩

theorem contracted_exact_three {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (repeated : RepeatedNames f) : (contracted f).IsExactThreeDistinct := by
  intro r used
  obtain ⟨c,hc,p⟩ := contracted_row_forward shape repeated used
  have count : (residualRow f c).length = c.length := List.length_map _
  exact ⟨p.length_eq.trans (count.trans (shape c hc).1),
    ((p.map Prod.fst).nodup_iff).mpr (residualRow_names shape repeated hc)⟩

theorem contracted_vars {f : CNF Nat} (shape : f.IsExactThreeDistinct) (repeated : RepeatedNames f)
    (x : Nat) : x ∈ (contracted f).vars ↔ x ∈ f.vars.map (fun v => (sourceCoordinate f v).1) := by
  constructor
  · intro used
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
    obtain ⟨c,hc,p⟩ := contracted_row_forward shape repeated hr
    obtain ⟨l,live,read⟩ := List.mem_map.mp (p.mem_iff.mp hl)
    exact List.mem_map.mpr ⟨l.1,sourceLiteral_mem hc live,congrArg Prod.fst read⟩
  · intro used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hv
    obtain ⟨r,hr,p⟩ := contracted_row_reverse shape repeated hc
    exact CNF.mem_vars.mpr ⟨r,hr,(renameLit (sourceCoordinate f) (v,b)).2,
      p.mem_iff.mpr (List.mem_map_of_mem hl)⟩

theorem contracted_varCount {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (repeated : RepeatedNames f) : (contracted f).numVars = f.numVars := by
  let names := f.distinctVars.map (fun v => (sourceCoordinate f v).1)
  have unique : names.Nodup := (List.nodup_map_iff_inj_on (CNF.nodup_distinctVars f)).mpr
    (fun _ hx _ hy eq => sourceCoordinate_injective shape repeated
      (CNF.mem_distinctVars.mp hx) (CNF.mem_distinctVars.mp hy) eq)
  have same : (contracted f).distinctVars.toFinset = names.toFinset := by
    ext x
    have forSource : x ∈ names ↔ x ∈ f.vars.map (fun v => (sourceCoordinate f v).1) := by
      simp only [names,List.mem_map,CNF.mem_distinctVars]
    rw [List.mem_toFinset,List.mem_toFinset,CNF.mem_distinctVars,contracted_vars shape repeated]
    exact forSource.symm
  have count := congrArg Finset.card same
  rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),List.toFinset_card_of_nodup unique] at count
  change (contracted f).distinctVars.length = (f.distinctVars.map (fun v => (sourceCoordinate f v).1)).length at count
  simpa only [List.length_map,CNF.length_distinctVars] using count

theorem reduce_exact_three {f : CNF Nat} (shape : f.IsExactThreeDistinct) (repeated : RepeatedNames f) :
    ∃ q, reduce (boundedImage f) = some q ∧ q.IsExactThreeDistinct ∧ q.numVars = f.numVars :=
  ⟨contracted f,repeated_image_reduces (fun r hr => (shape r hr).1.le) repeated,
    contracted_exact_three shape repeated,contracted_varCount shape repeated⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
