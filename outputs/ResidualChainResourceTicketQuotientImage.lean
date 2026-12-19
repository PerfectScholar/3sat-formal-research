import ResidualChainResourceTicketQuotientClasses

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open SignedPropagationSubstitution (signedValue)
open LiveDemand
open Hardness (ticket conflict)

set_option maxHeartbeats 810000

attribute [local irreducible] sourceMap HornPair.assignmentAt BinaryQuotient.edges

private theorem literal_in_source {f : CNF Nat} {r : Clause Nat} {b : Literal Nat}
    (hr : r ∈ f) (hl : b ∈ r) : b.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,b.2,by simpa only [Prod.eta] using hl⟩

private theorem source_of_site {f : CNF Nat} {i v : Nat} (site : (i,v) ∈ Split.sites f) : v ∈ f.vars := by
  obtain ⟨r,hr,hv⟩ := Split.site_iff.mp site
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  exact literal_in_source (List.fst_mem_of_mem_zipIdx hr) hl

private theorem split_name {f : CNF Nat} {x : Nat} (used : x ∈ (Split.split f).vars) :
    (∃ v ∈ f.vars,x = Split.hub v) ∨ (∃ i v, (i,v) ∈ Split.sites f ∧ x = Split.copy i v) := by
  obtain ⟨r,hr,p,hl⟩ := CNF.mem_vars.mp used
  rcases Split.split_row_iff.mp hr with ⟨⟨r,i⟩,row,rfl⟩ | ⟨⟨i,v⟩,site,b,rfl⟩
  · obtain ⟨l,inside,eq⟩ := List.mem_map.mp hl
    have q : (i,l.1) ∈ Split.sites f := Split.site_iff.mpr ⟨r,row,List.mem_map_of_mem inside⟩
    exact .inr ⟨i,l.1,q,(congrArg Prod.fst eq).symm⟩
  · have name : x = Split.hub v ∨ x = Split.copy i v := by
      cases b <;> simp [Split.wire] at hl <;> rcases hl with eq | eq <;>
        first | exact .inl eq.1 | exact .inr eq.1
    exact name.elim (fun e => .inl ⟨v,source_of_site site,e⟩) (fun e => .inr ⟨i,v,site,e⟩)

private theorem ticket_bit (b : Bool) : signedValue true (!b) = b := by cases b <;> rfl

private theorem wire_renamed {f : CNF Nat} (shape : f.IsExactThreeDistinct) {p : Nat × Nat}
    (site : p ∈ Split.sites f) (b : Bool) :
    (packed (Split.wire b p)).map (SignedPropagationSubstitution.rename (substitution f)) =
      [SignedPropagationSubstitution.rename (sourceMap f) (p.2,true),SignedPropagationSubstitution.rename (sourceMap f) (p.2,false)] := by
  rcases p with ⟨i,v⟩
  have used := source_of_site site
  cases b <;> simp [Split.wire,packed,rename_hub shape used,rename_copy shape site,signedValue]

private theorem conflict_renamed {f : CNF Nat} (shape : f.IsExactThreeDistinct) {x : Nat}
    (used : x ∈ (Split.split f).vars) : ∃ v,
    (conflict x).map (SignedPropagationSubstitution.rename (substitution f)) = [SignedPropagationSubstitution.rename (sourceMap f) (v,true),SignedPropagationSubstitution.rename (sourceMap f) (v,false)] := by
  rcases split_name used with ⟨v,hv,rfl⟩ | ⟨i,v,hv,rfl⟩
  · exact ⟨v,by simp [conflict,rename_hub shape hv,signedValue]⟩
  · exact ⟨v,by simp [conflict,rename_copy shape hv,signedValue]⟩

private theorem opposite_row_taut (s : SignedPropagationSubstitution.Substitution Nat) (v : Nat) :
    SignedPropagationSubstitution.tautology [SignedPropagationSubstitution.rename s (v,true),SignedPropagationSubstitution.rename s (v,false)] = true := by
  cases h : (s v).2 <;> simp [SignedPropagationSubstitution.tautology,SignedPropagationSubstitution.rename,signedValue,PropagationRepair.opposite,h]

def residualRow (f : CNF Nat) (r : Clause Nat) : Clause Nat := r.reverse.map (SignedPropagationSubstitution.rename (sourceMap f))

private theorem body_renamed {f : CNF Nat} (shape : f.IsExactThreeDistinct) {r : Clause Nat} {i : Nat}
    (row : (r,i) ∈ f.zipIdx) : (packed (Split.body (r,i))).map (SignedPropagationSubstitution.rename (substitution f)) = residualRow f r := by
  simp only [packed,Split.body,← List.map_reverse,List.map_map,Function.comp_def,residualRow]
  apply List.map_congr_left
  intro l hl
  have site : (i,l.1) ∈ Split.sites f := Split.site_iff.mpr
    ⟨r,row,List.mem_map_of_mem (List.mem_reverse.mp hl)⟩
  simpa only [Split.copyLit,ticket_bit,Prod.eta] using rename_copy shape site l.2 true

private theorem residual_names {f : CNF Nat} (shape : f.IsExactThreeDistinct) {r : Clause Nat} (row : r ∈ f) :
    ((residualRow f r).map Prod.fst).Nodup := by
  have distinct : (r.reverse.map Prod.fst).Nodup := by simpa [List.map_reverse] using (shape r row).2
  have named : ((r.reverse.map Prod.fst).map (fun v => (sourceMap f v).1)).Nodup := by
    apply (List.nodup_map_iff_inj_on distinct).mpr
    intro x hx y hy eq
    obtain ⟨first,insideX,rfl⟩ := List.mem_map.mp hx
    obtain ⟨last,insideY,rfl⟩ := List.mem_map.mp hy
    exact source_rep_injective shape (literal_in_source row (List.mem_reverse.mp insideX))
      (literal_in_source row (List.mem_reverse.mp insideY)) eq
  simpa only [residualRow,List.map_map,Function.comp_def,SignedPropagationSubstitution.rename] using named

private theorem residual_plain {f : CNF Nat} (shape : f.IsExactThreeDistinct) {r : Clause Nat} (row : r ∈ f) :
    SignedPropagationSubstitution.tautology (residualRow f r) = false ∧ (residualRow f r).Nodup := by
  have names := residual_names shape row
  refine ⟨Bool.eq_false_of_not_eq_true ?_,names.of_map Prod.fst⟩
  intro many
  obtain ⟨l,hl,other⟩ := List.any_eq_true.mp many
  have same := List.inj_on_of_nodup_map names hl (List.contains_iff_mem.mp other)
    (show l.1 = (PropagationRepair.opposite l).1 from rfl)
  have impossible := congrArg Prod.snd same
  change l.2 = !l.2 at impossible
  have off (b : Bool) : b ≠ !b := by cases b <;> decide
  exact off l.2 impossible

theorem image_residual {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    prepare (Split.encode f) = (f.map (residualRow f)).dedup := by
  let ren := List.map (SignedPropagationSubstitution.rename (substitution f))
  let useful : Clause Nat → Bool := fun c => !SignedPropagationSubstitution.tautology c
  have conflictGone : ((Hardness.conflicts (Split.split f)).map ren).filter useful = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,eq⟩ := conflict_renamed shape (CNF.mem_distinctVars.mp hv)
    change ¬ (!SignedPropagationSubstitution.tautology ((conflict v).map (SignedPropagationSubstitution.rename (substitution f)))) = true
    rw [eq,opposite_row_taut]
    exact Bool.false_ne_true
  have wireGone (b : Bool) : ((((Split.sites f).map (Split.wire b)).map packed).map ren).filter useful = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    obtain ⟨pr,hpr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hpr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    change ¬ (!SignedPropagationSubstitution.tautology ((packed (Split.wire b p)).map (SignedPropagationSubstitution.rename (substitution f)))) = true
    rw [wire_renamed shape hp,opposite_row_taut]
    exact Bool.false_ne_true
  have bodyRows : (((f.zipIdx.map Split.body).map packed).map ren) = f.map (residualRow f) := by
    calc
      _ = f.zipIdx.map (fun p => residualRow f p.1) := by
        simp only [List.map_map,Function.comp_def]
        exact List.map_congr_left (fun p hp => body_renamed shape (by cases p; exact hp))
      _ = (List.map Prod.fst f.zipIdx).map (residualRow f) := by simp only [List.map_map,Function.comp_def]
      _ = _ := by rw [List.zipIdx_map_fst]
  have retain : (f.map (residualRow f)).filter useful = f.map (residualRow f) := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    simp [useful,(residual_plain shape hc).1]
  have clean : HornPair.clean (f.map (residualRow f)) = f.map (residualRow f) := by
    unfold HornPair.clean
    conv_rhs => rw [← List.map_id (f.map (residualRow f))]
    apply List.map_congr_left
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact List.dedup_eq_self.mpr (residual_plain shape hc).2
  change (HornPair.clean (((image f).map ren).filter useful)).dedup = _
  have expanded : (Split.split f).map packed = ((f.zipIdx.map Split.body ++
      (Split.sites f).map (Split.wire true)) ++ (Split.sites f).map (Split.wire false)).map packed := rfl
  rw [image_eq,expanded]
  simp only [List.map_append,List.filter_append]
  rw [conflictGone,wireGone true,wireGone false,bodyRows,retain]
  simp only [List.nil_append,List.append_nil,clean]

theorem residual_vars {f : CNF Nat} (shape : f.IsExactThreeDistinct) (w : Nat) :
    w ∈ (prepare (Split.encode f)).vars ↔ w ∈ (f.vars.map fun v => (sourceMap f v).1) := by
  rw [image_residual shape]
  constructor
  · intro h
    obtain ⟨d,hd,b,hl⟩ := CNF.mem_vars.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hd)
    obtain ⟨l,hl',hEq⟩ := List.mem_map.mp hl
    have name := congrArg Prod.fst hEq
    exact List.mem_map.mpr ⟨l.1,literal_in_source hr (List.mem_reverse.mp hl'),name⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
    have row : residualRow f r ∈ (f.map (residualRow f)).dedup := List.mem_dedup.mpr (List.mem_map_of_mem hr)
    have lit : SignedPropagationSubstitution.rename (sourceMap f) (v,b) ∈ residualRow f r :=
      List.mem_map_of_mem (List.mem_reverse.mpr hl)
    cases name : SignedPropagationSubstitution.rename (sourceMap f) (v,b) with
    | mk x s =>
      have agrees : x = (sourceMap f v).1 := (congrArg Prod.fst name).symm
      rw [name] at lit
      exact CNF.mem_vars.mpr ⟨residualRow f r,row,s,agrees ▸ lit⟩

theorem residual_name_count {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (prepare (Split.encode f)).distinctVars.length = f.distinctVars.length := by
  let names := f.distinctVars.map fun v => (sourceMap f v).1
  have were : names.Nodup := by
    apply (List.nodup_map_iff_inj_on (CNF.nodup_distinctVars f)).mpr
    exact fun _ hx _ hy eq => source_rep_injective shape (CNF.mem_distinctVars.mp hx) (CNF.mem_distinctVars.mp hy) eq
  have same : (prepare (Split.encode f)).distinctVars.toFinset = names.toFinset := by
    ext w
    simp only [List.mem_toFinset,CNF.mem_distinctVars,residual_vars shape,List.mem_map,names]
  have count := congrArg Finset.card same
  rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),List.toFinset_card_of_nodup were] at count
  simpa only [names,List.length_map] using count

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient
