import ResidualSplitPathBinaryDomainSound

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names mem_local)
open AutarkyWidth (Autarky)
open BranchAgreement (Lit)
open CanonicalResidual.PinSummary.ExteriorScope

theorem decode_mem {f : CNF Nat} {a : Nat → Bool} {v : Nat} :
    v ∈ decode f a ↔ v ∈ f.distinctVars ∧ a (present v true).1 = true :=
  List.mem_filter

private theorem links_read {f : CNF Nat} {a : Nat → Bool} {v : Nat}
    (model : (compile f).eval a = true) (live : v ∈ f.distinctVars) :
    let lo := a (paid (v,false) true).1
    let hi := a (paid (v,true) true).1
    a (present v true).1 = (lo || hi) ∧ (lo && hi) = false := by
  have rows : (links v).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
    (CNF.eval_eq_true_iff ..).mp model c (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,live,hc⟩))
  change a (3*v) = (a (3*v+1) || a (3*v+2)) ∧ (a (3*v+1) && a (3*v+2)) = false
  cases h : a (3*v) <;> cases lo : a (3*v+1) <;> cases hi : a (3*v+2) <;>
    simp [links,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
      present,paid,h,lo,hi] at rows ⊢

private theorem formula_name {f : CNF Nat} {r : Clause Nat} {l : Lit} (hr : r ∈ f) (hl : l ∈ r) :
    l.1 ∈ f.distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)

theorem compile_decodes {f : CNF Nat} {a : Nat → Bool}
    (small : ∀ r ∈ f, r.length ≤ 3) (model : (compile f).eval a = true) :
    BinaryBody f (decode f a) ∧ InternalModel f (decode f a) := by
  have scan (r : Clause Nat) (hr : r ∈ f) (c : Clause Nat) (hc : c ∈ obligations r ++ widths r) :
      c.eval a = true :=
    (CNF.eval_eq_true_iff ..).mp model c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,hc⟩))
  constructor
  · intro r used
    have hr := (mem_local.mp used).1
    by_cases len : r.length = 3
    · let c := r.map fun l => present l.1 false
      have h : c ∈ widths r := by simp [widths,len,c]
      obtain ⟨m,hm,off⟩ := (Clause.eval_eq_true_iff ..).mp (scan r hr c (List.mem_append_right _ h))
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
      have out : l.1 ∉ decode f a := by
        intro yes
        exact Bool.noConfusion ((decode_mem.mp yes).2.symm.trans off)
      have shorter : (trim (decode f a) r).length < r.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨l,hl,by simp [out]⟩
      omega
    · have bound := small r hr
      have le : (trim (decode f a) r).length ≤ r.length := List.length_filter_le ..
      omega
  · let sign (v : Nat) := a (paid (v,true) true).1
    refine ⟨sign,fun r touched => ?_⟩
    obtain ⟨hr,l,hl,inside⟩ := mem_local.mp touched
    let c := present l.1 false :: r.map (paid · true)
    have h : c ∈ obligations r := List.mem_map.mpr ⟨l,hl,rfl⟩
    obtain ⟨m,hm,yes⟩ := (Clause.eval_eq_true_iff ..).mp (scan r hr c (List.mem_append_left _ h))
    rcases List.mem_cons.mp hm with eq | pay
    · subst m
      exact Bool.noConfusion ((decode_mem.mp inside).2.symm.trans yes)
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp pay
      have live := formula_name hr hq
      have keys := links_read model live
      refine ⟨q,hq,decode_mem.mpr ⟨live,?_⟩,?_⟩
      · rcases q with ⟨v,b⟩
        cases b <;> simp_all
      · rcases q with ⟨v,b⟩
        cases b <;> simp_all [sign]

theorem binary_slice_recovers_seed {f : CNF Nat} {scope : Names} {a : Nat → Bool} {p : Lit}
    (small : ∀ r ∈ f, r.length ≤ 3) (live : p.1 ∈ f.distinctVars) (inside : p.1 ∈ scope)
    (sign : a p.1 = p.2) (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (tight : ∀ r ∈ condition (compile f) (close (SeedBoundary.setup f) (compile f) p), r.length ≤ 2) :
    p.1 ∈ region (SeedBoundary.setup f) (compile f) p ∧
    passes f (region (SeedBoundary.setup f) (compile f) p) = true := by
  let ctx := SeedBoundary.setup f
  let facts := close ctx (compile f) p
  let low := frame (compile f) facts
  let picked := TwoSAT.assignment low
  have includes : BranchAgreement.mark p ∈ facts := by
    have on : BranchAgreement.mark p ∈ BranchAgreement.initial ctx p :=
      List.mem_filter.mpr ⟨BranchAgreement.mem_roster.mpr live,by simp⟩
    exact List.mem_append_left _ (BranchAgreement.initial_sub_close ctx p on)
  have known := close_sound width valid inside sign
  have model : low.eval picked = true :=
    TwoSAT.eval_assignment_of_satisfiable (frame_width _ _)
      ⟨_,frame_lifts width valid known⟩
  have full : low = condition (compile f) facts :=
    List.filter_eq_self.mpr fun r hr => decide_eq_true (tight r hr)
  have reads := (GuardAnchorChain.condition_exact _ _ _).mp (full ▸ model)
  have presentPin : present p.1 true ∈ facts.flatMap pinsOf :=
    List.mem_flatMap.mpr ⟨BranchAgreement.mark p,includes,List.mem_cons_self⟩
  have presentSeed : picked (present p.1 true).1 = true :=
    beq_iff_eq.mp (reads.1 _ presentPin)
  have found : p.1 ∈ decode f picked := decode_mem.mpr ⟨live,presentSeed⟩
  have regionEq : region ctx (compile f) p = decode f picked := by
    change (if (decode f picked).contains p.1 then decode f picked else []) = _
    rw [ite_eq_left (List.contains_iff_mem.mpr found)]
  rw [regionEq]
  exact ⟨found,passes_iff.mpr (compile_decodes small reads.2)⟩

theorem binary_slice_erases_seed {f : CNF Nat} {scope : Names} {a : Nat → Bool} {p : Lit}
    (small : ∀ r ∈ f, r.length ≤ 3) (live : p.1 ∈ f.distinctVars) (inside : p.1 ∈ scope)
    (sign : a p.1 = p.2) (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (tight : ∀ r ∈ condition (compile f) (close (SeedBoundary.setup f) (compile f) p), r.length ≤ 2) :
    p.1 ∈ erasedNames f ∧ (erase f).length < f.length := by
  let ctx := SeedBoundary.setup f
  let d := region ctx (compile f) p
  obtain ⟨found,check⟩ := binary_slice_recovers_seed small live inside sign width valid tight
  have indexed : p ∈ ctx.1.2 := (GuardImplicationTable.vertices_mem f p).mpr (CNF.mem_distinctVars.mp live)
  have listed : d ∈ regions f := List.mem_dedup.mpr (List.mem_map.mpr ⟨p,indexed,rfl⟩)
  have gone : p.1 ∈ erasedNames f := List.mem_flatten.mpr
    ⟨d,List.mem_filter.mpr ⟨listed,check⟩,found⟩
  refine ⟨gone,List.length_filter_lt_length_iff_exists.mpr ?_⟩
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  have hit : TwoTerminal.touches (erasedNames f) r = true := (TwoTerminal.touches_iff ..).mpr ⟨(p.1,b),hl,gone⟩
  exact ⟨r,hr,by simp [hit]⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
