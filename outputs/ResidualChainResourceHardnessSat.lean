import ResidualChainResourceHardness

namespace CanonicalResidual.ChainMatching.Resources.Lifting.Hardness

open Cslib.Logic.PL

def ticketModel (a : Nat → Bool) (x : Nat) : Bool :=
  let p := (x / 2).unpair
  a p.1 == (p.2 == 1)

private theorem ticketModel_on (a : Nat → Bool) (l : Literal Nat) : ticketModel a (ticket l) = l.eval a := by
  have name : ticket l / 2 = Nat.pair l.1 (if l.2 then 1 else 0) := by
    unfold ticket
    omega
  rcases l with ⟨x,b⟩
  cases b <;> simp [ticketModel,name,Nat.unpair_pair,Literal.eval]

private theorem conflict_eval (b : Nat → Bool) (x : Nat) :
    (conflict x).eval b = true ↔ b (ticket (x,false)) = false ∨ b (ticket (x,true)) = false := by
  simp [conflict,Clause.eval_cons,Literal.eval,Bool.or_eq_true]

theorem clash_shape (f : CNF Nat) (x y : Nat) :
    clash (collisionTable (encode f)) x y = true ↔ ∃ v ∈ f.distinctVars,
      (x = ticket (v,false) ∧ y = ticket (v,true)) ∨ (x = ticket (v,true) ∧ y = ticket (v,false)) := by
  rw [clash,table_encode,Bool.or_eq_true]
  simp only [List.contains_iff_mem,conflicts,List.mem_map,conflict,List.cons.injEq,Prod.mk.injEq,and_true]
  constructor
  · rintro (⟨v,hv,hx,hy⟩ | ⟨v,hv,hy,hx⟩)
    · exact ⟨v,hv,.inl ⟨hx.symm,hy.symm⟩⟩
    · exact ⟨v,hv,.inr ⟨hx.symm,hy.symm⟩⟩
  · rintro ⟨v,hv,(⟨hx,hy⟩ | ⟨hx,hy⟩)⟩
    · exact .inl ⟨v,hv,hx.symm,hy.symm⟩
    · exact .inr ⟨v,hv,hy.symm,hx.symm⟩

theorem clash_has_unique_partner {f : CNF Nat} {x y z : Nat}
    (a : clash (collisionTable (encode f)) x y = true)
    (b : clash (collisionTable (encode f)) x z = true) : y = z := by
  obtain ⟨u,_,left⟩ := (clash_shape f x y).mp a
  obtain ⟨v,_,right⟩ := (clash_shape f x z).mp b
  rcases left with ⟨hx,rfl⟩ | ⟨hx,rfl⟩ <;> rcases right with ⟨hx',rfl⟩ | ⟨hx',rfl⟩
  · have same : u = v := congrArg Prod.fst (ticket_eq (hx.symm.trans hx'))
    exact congrArg (fun w => ticket (w,true)) same
  · cases congrArg Prod.snd (ticket_eq (hx.symm.trans hx'))
  · cases congrArg Prod.snd (ticket_eq (hx.symm.trans hx'))
  · have same : u = v := congrArg Prod.fst (ticket_eq (hx.symm.trans hx'))
    exact congrArg (fun w => ticket (w,false)) same

theorem projected_encode (f : CNF Nat) : (project (encode f) (demands (encode f))).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    rw [project,CNF.eval_append,Bool.and_eq_true,table_encode] at model
    let decoded (v : Nat) := a (ticket (v,true))
    refine ⟨decoded,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    have offered : (r.map ticket).reverse ∈ demands (encode f) := by
      rw [demands_encode]
      exact List.mem_map_of_mem hr
    obtain ⟨x,hx,on⟩ := (positiveRows_eval a).mp model.2 _ offered
    obtain ⟨⟨v,s⟩,hl,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    have var : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,s,hl⟩)
    have used : conflict v ∈ conflicts f := List.mem_map_of_mem var
    have exclusive := (conflict_eval a v).mp ((CNF.eval_eq_true_iff ..).mp model.1 _ used)
    refine (Clause.eval_eq_true_iff ..).mpr ⟨(v,s),hl,?_⟩
    cases s
    · exact exclusive.resolve_left (fun off => Bool.false_ne_true (off.symm.trans on))
    · exact on
  · rintro ⟨a,model⟩
    refine ⟨ticketModel a,?_⟩
    rw [project,CNF.eval_append,Bool.and_eq_true,table_encode]
    constructor
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
      apply (conflict_eval (ticketModel a) v).mpr
      cases h : a v <;> simp [ticketModel_on,Literal.eval,h]
    · apply (positiveRows_eval _).mpr
      intro xs hxs
      rw [demands_encode] at hxs
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hxs
      obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ hr)
      exact ⟨ticket l,List.mem_reverse.mpr (List.mem_map_of_mem hl),(ticketModel_on a l).trans (by simp [Literal.eval,on])⟩

theorem encode_sat (f : CNF Nat) : (encode f).Satisfiable ↔ f.Satisfiable :=
  (checked_sat (checked_encode f)).symm.trans (projected_encode f)

end CanonicalResidual.ChainMatching.Resources.Lifting.Hardness
