import ResidualTwoTerminalFactors
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

/-! An unrestricted two-terminal phase can contain an entire SAT instance. -/
namespace CanonicalResidual.TwoTerminal.PhaseHardness

open Cslib.Logic.PL Cslib.Complexity

def ports : Ends := (0,1)
def hub : Nat := 2
def trigger : Nat := 4

def guarded (f : CNF Nat) : CNF Nat :=
  f.map fun r => (0,false) :: r.relabel Nat.succ

def reserve (v : Nat) : Nat := v + 4

def body (f : CNF Nat) : CNF Nat := (toThreeSAT (guarded f)).relabel reserve

def switchRows : CNF Nat :=
  [[(0,true),(1,true),(trigger,false)],[(0,true),(1,false),(trigger,true)],
   [(0,false),(1,true),(trigger,true)],[(0,false),(1,false),(trigger,false)]]

def link (v : Nat) : Clause Nat := [(hub,true),(v,true)]

def front : CNF Nat := switchRows ++ [[(hub,true)],link trigger]

def compile (f : CNF Nat) : CNF Nat := front ++ body f ++ (body f).distinctVars.map link

def interior (f : CNF Nat) : Names := f.distinctVars.filter fun v => v != ports.1 && v != ports.2

theorem guarded_eval (f : CNF Nat) (a : Nat → Bool) :
    (guarded f).eval a = true ↔ a 0 = false ∨ f.eval (a ∘ Nat.succ) = true := by
  cases off : a 0
  · have model : (guarded f).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
      simp [Clause.eval_cons,Literal.eval,off]
    simp [model]
  · simp only [Bool.true_eq_false,false_or]
    rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    constructor
    · intro model r hr
      have h := model _ (List.mem_map_of_mem (f := fun c : Clause Nat => (0,false) :: c.relabel Nat.succ) hr)
      simpa [Clause.eval_cons,Literal.eval,off,Clause.eval_relabel] using h
    · intro model r hr
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
      simpa [Clause.eval_cons,Literal.eval,off,Clause.eval_relabel] using model c hc

private theorem switch_eval (a : Nat → Bool) : switchRows.eval a = true ↔ a trigger = (a 0 != a 1) := by
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases ht : a trigger <;>
    simp only [switchRows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀,h₁,ht] <;>
    decide

private theorem link_eval (a : Nat → Bool) (v : Nat) (on : a hub = true) : (link v).eval a = true := by
  simp [link,Clause.eval_cons,Literal.eval,on]

private theorem front_eval (a : Nat → Bool) :
    front.eval a = true ↔ a trigger = (a 0 != a 1) ∧ a hub = true := by
  rw [front,CNF.eval_append,Bool.and_eq_true,switch_eval]
  simp [link,CNF.eval_cons,Clause.eval_cons,Literal.eval]
  tauto

theorem compile_eval (f : CNF Nat) (a : Nat → Bool) :
    (compile f).eval a = true ↔ a trigger = (a 0 != a 1) ∧ a hub = true ∧ (body f).eval a = true := by
  rw [compile,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true,front_eval]
  constructor
  · exact fun h => ⟨h.1.1.1,h.1.1.2,h.1.2⟩
  · rintro ⟨select,on,main⟩
    refine ⟨⟨⟨select,on⟩,main⟩,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    exact link_eval a v on

def code (s : Nat ⊕ (Nat × Nat)) : Nat := reserve (splitVarToNat s)

theorem code_injective : Function.Injective code := by
  intro x y same
  apply splitVarToNat_injective
  exact Nat.add_right_cancel same

private theorem code_lower (s : Nat ⊕ (Nat × Nat)) : 4 ≤ code s := by simp [code,reserve]

private theorem code_trigger : code (.inl 0) = trigger := rfl

theorem body_eval (f : CNF Nat) (a : Nat → Bool) :
    (body f).eval a = (guarded f).to3CNF.eval (a ∘ code) := by
  simp only [body,toThreeSAT,CNF.eval_relabel,Function.comp_def,code]

theorem phase_on_compile (f : CNF Nat) (a b : Bool) :
    (∃ σ : Nat → Bool, (compile f).eval σ = true ∧ σ ports.1 = a ∧ σ ports.2 = b) ↔
      a = b ∨ f.Satisfiable := by
  constructor
  · rintro ⟨σ,model,left,right⟩
    obtain ⟨select,_,main⟩ := (compile_eval f σ).mp model
    have back := CNF.eval_comp_inl_of_eval_to3CNF ((body_eval f σ) ▸ main)
    rcases (guarded_eval f _).mp back with off | source
    · left
      change σ (code (.inl 0)) = false at off
      change σ 0 = a at left
      change σ 1 = b at right
      rw [code_trigger,select,left,right] at off
      simpa using off
    · exact .inr ⟨_,source⟩
  · intro can
    have source : ∃ σ : Nat → Bool, a = b ∨ f.eval σ = true := by
      rcases can with same | ⟨σ,yes⟩
      · exact ⟨fun _ => false,.inl same⟩
      · exact ⟨σ,.inr yes⟩
    obtain ⟨σ,caseTrue⟩ := source
    let root : Nat → Bool := fun
      | 0 => a != b
      | n+1 => σ n
    have rootOK : (guarded f).eval root = true := by
      apply (guarded_eval f root).mpr
      rcases caseTrue with same | yes
      · exact .inl (by simp [root,same])
      · exact .inr yes
    let τ := (guarded f).to3CNFAssignment root
    let reserved (v : Nat) := if v = 0 then a else if v = 1 then b else true
    let ω := Function.extend code τ reserved
    have decode : ω ∘ code = τ := Function.extend_comp code_injective _ _
    have low (v : Nat) (hv : v < 4) : ω v = reserved v := by
      apply Function.extend_apply' _ _ _
      rintro ⟨n,eq⟩
      exact (Nat.not_lt_of_ge (code_lower n)) (eq ▸ hv)
    have left : ω 0 = a := (low 0 (by decide)).trans rfl
    have right : ω 1 = b := (low 1 (by decide)).trans rfl
    have on : ω hub = true := (low hub (by decide)).trans rfl
    have select : ω trigger = (ω 0 != ω 1) := by
      rw [left,right,← code_trigger]
      exact congrFun decode (.inl 0)
    have main : (body f).eval ω = true := by
      rw [body_eval,decode]
      exact CNF.eval_to3CNF_to3CNFAssignment rootOK
    exact ⟨ω,(compile_eval f ω).mpr ⟨select,on,main⟩,left,right⟩

private theorem splitAux_nonempty {V : Type} (fresh : Nat → V) (j : Nat) (carry : Literal V)
    (rest : Clause V) : ∀ r ∈ Clause.splitAux fresh j carry rest, r ≠ [] := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest ih =>
    intro r hr
    rcases List.mem_cons.mp hr with h | h
    · simp [h]
    · exact ih r h
  | case2 j carry rest _ =>
    intro r hr
    simp [List.mem_singleton.mp hr]

private theorem guarded_nonempty {f : CNF Nat} {r : Clause Nat} (hr : r ∈ guarded f) : r ≠ [] := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  simp

private theorem body_nonempty {f : CNF Nat} {r : Clause Nat} (hr : r ∈ body f) : r ≠ [] := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨row,j⟩,present,split⟩ := List.mem_flatMap.mp hc
  have active : row ∈ guarded f := List.fst_mem_of_mem_zipIdx present
  cases row with
  | nil => exact (guarded_nonempty active rfl).elim
  | cons l ls =>
    have ne := splitAux_nonempty (fun i => Sum.inr (j,i)) 0 (Sum.inl l.1,l.2)
      (Clause.relabel Sum.inl ls) c split
    simpa [Clause.relabel] using ne

theorem body_name_lower {f : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ body f) (hl : l ∈ r) : 4 ≤ l.1 := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hl
  change 4 ≤ reserve p.1
  simp [reserve]

private theorem splitAux_min_width {V : Type} (fresh : Nat → V) (j : Nat) (carry : Literal V)
    (rest : Clause V) : rest ≠ [] → ∀ r ∈ Clause.splitAux fresh j carry rest, 2 ≤ r.length := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest ih =>
    intro _ r hr
    rcases List.mem_cons.mp hr with rfl | tail
    · simp
    · exact ih (by simp) r tail
  | case2 j carry rest _ =>
    intro nonempty r hr
    rw [List.mem_singleton.mp hr]
    have pos := List.length_pos_iff.mpr nonempty
    simp only [List.length_cons]
    omega

theorem body_min_width (f : CNF Nat) (nonempty : [] ∉ f) : ∀ r ∈ body f, 2 ≤ r.length := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨row,j⟩,listed,emitted⟩ := List.mem_flatMap.mp hc
  have fromBody : row ∈ guarded f := List.fst_mem_of_mem_zipIdx listed
  obtain ⟨src,hs,rfl⟩ := List.mem_map.mp fromBody
  have restNonempty : Clause.relabel (Sum.inl : Nat → Nat ⊕ (Nat × Nat)) (src.relabel Nat.succ) ≠ [] := by
    intro nil
    have len : src.length = 0 := by
      simpa only [Clause.length_relabel,List.length_nil] using congrArg List.length nil
    exact nonempty (List.length_eq_zero_iff.mp len ▸ hs)
  have size := splitAux_min_width (fun k => Sum.inr (j,k)) 0 (Sum.inl 0,false)
    (Clause.relabel Sum.inl (src.relabel Nat.succ)) restNonempty c emitted
  simpa only [Clause.length_relabel] using size

private theorem mem_compile {f : CNF Nat} {r : Clause Nat} :
    r ∈ compile f ↔ r ∈ front ∨ r ∈ body f ∨ r ∈ (body f).distinctVars.map link := by
  simp only [compile,List.mem_append,or_assoc]

private theorem body_width (f : CNF Nat) : ∀ r ∈ body f, r.length ≤ 3 := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
  simpa using CNF.length_le_three_of_mem_to3CNF hc

theorem compile_width (f : CNF Nat) : ∀ r ∈ compile f, r.length ≤ 3 := by
  intro r hr
  rcases mem_compile.mp hr with first | main | last
  · simp [front,switchRows,link] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact body_width f r main
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp last
    simp [link]

theorem compile_clause_count (f : CNF Nat) :
    (compile f).length = 6 + (body f).length + (body f).numVars := by
  simp only [compile,List.length_append,List.length_map,CNF.length_distinctVars,show front.length = 6 by decide]

theorem compile_clause_bound (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    (compile f).length ≤ 6 + 8 * f.length := by
  have bodyCount : (body f).length ≤ 2 * f.length := by
    simp only [body,toThreeSAT,CNF.relabel,List.length_map,CNF.length_to3CNF]
    have lift : ∀ m ∈ (guarded f).map (fun c => max 1 (c.length - 2)), m ≤ 2 := by
      intro m hm
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      have bound := width s hs
      simp only [List.length_cons,Clause.length_relabel]
      omega
    simpa [guarded,Nat.mul_comm] using List.sum_le_length_nsmul _ 2 lift
  have vars := CNF.numVars_le_mul_length (body_width f)
  rw [compile_clause_count]
  omega

private theorem mem_interior {f : CNF Nat} {v : Nat} :
    v ∈ interior f ↔ v ∈ f.distinctVars ∧ v ≠ 0 ∧ v ≠ 1 := by
  simp [interior,ports]

private theorem active {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ f) (hl : l ∈ r) :
    l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)

theorem localRows_compile (f : CNF Nat) : localRows (compile f) (interior (compile f)) = compile f := by
  apply List.filter_eq_self.mpr
  intro r hr
  apply (touches_iff _ _).mpr
  have use (l : Literal Nat) (hl : l ∈ r) (left : l.1 ≠ 0) (right : l.1 ≠ 1) :
      ∃ p ∈ r, p.1 ∈ interior (compile f) := ⟨l,hl,mem_interior.mpr ⟨active hr hl,left,right⟩⟩
  rcases mem_compile.mp hr with first | main | last
  · simp [front,switchRows,link] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    · exact use (trigger,false) (by simp) (by decide) (by decide)
    · exact use (trigger,true) (by simp) (by decide) (by decide)
    · exact use (trigger,true) (by simp) (by decide) (by decide)
    · exact use (trigger,false) (by simp) (by decide) (by decide)
    · exact use (hub,true) (by simp) (by decide) (by decide)
    · exact use (hub,true) (by simp) (by decide) (by decide)
  · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (body_nonempty main)
    have high := body_name_lower main hl
    exact use l hl (by omega) (by omega)
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp last
    exact use (hub,true) (by simp [link]) (by decide) (by decide)

theorem phase_on_interior (f : CNF Nat) (a b : Bool) :
    PhasePossible (compile f) ports (interior (compile f)) a b ↔ a = b ∨ f.Satisfiable := by
  rw [PhasePossible,localRows_compile]
  exact phase_on_compile f a b

theorem exactEquality_iff_unsat (f : CNF Nat) :
    ExactEquality (compile f) (ports,interior (compile f)) ↔ ¬ f.Satisfiable := by
  constructor
  · intro relation yes
    exact Bool.false_ne_true ((relation false true).mp ((phase_on_interior f false true).mpr (.inr yes)))
  · intro no a b
    exact (phase_on_interior f a b).trans (or_iff_left no)

private theorem fixed_active (f : CNF Nat) :
    0 ∈ (compile f).distinctVars ∧ 1 ∈ (compile f).distinctVars ∧ hub ∈ (compile f).distinctVars := by
  have row : [(0,true),(1,true),(trigger,false)] ∈ compile f := mem_compile.mpr (.inl (by decide))
  have pin : [(hub,true)] ∈ compile f := mem_compile.mpr (.inl (by decide))
  exact ⟨active (l := (0,true)) row (by simp),active (l := (1,true)) row (by simp),
    active (l := (hub,true)) pin (by simp)⟩

private theorem hub_active (f : CNF Nat) : hub ∈ interior (compile f) :=
  mem_interior.mpr ⟨(fixed_active f).2.2,by decide,by decide⟩

theorem compile_layout (f : CNF Nat) :
    Allowed (compile f) (interior (compile f)).length ports (interior (compile f)) ∧
      ports.1 ∈ (compile f).distinctVars ∧ ports.2 ∈ (compile f).distinctVars := by
  have actual := fixed_active f
  refine ⟨⟨by decide,?_,?_,List.ne_nil_of_mem (hub_active f),fun _ h => (mem_interior.mp h).1,le_rfl,?_⟩,
    actual.1,actual.2.1⟩
  · exact fun h => (mem_interior.mp h).2.1 rfl
  · exact fun h => (mem_interior.mp h).2.2 rfl
  · intro r hr l hl
    rw [localRows_compile f] at hr
    by_cases left : l.1 = 0
    · exact .inr (.inl left)
    by_cases right : l.1 = 1
    · exact .inr (.inr right)
    exact .inl (mem_interior.mpr ⟨active hr hl,left,right⟩)

private theorem interior_cases {f : CNF Nat} {v : Nat} (hv : v ∈ interior (compile f)) :
    v = hub ∨ v = trigger ∨ v ∈ (body f).distinctVars := by
  obtain ⟨live,left,right⟩ := mem_interior.mp hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  rcases mem_compile.mp hr with first | main | last
  · have limited : ∀ w ∈ front.distinctVars, w = 0 ∨ w = 1 ∨ w = hub ∨ w = trigger := by decide
    exact ((limited v (active first hl)).resolve_left left).resolve_left right |>.imp id Or.inl
  · exact .inr (.inr (active main hl))
  · obtain ⟨w,used,rfl⟩ := List.mem_map.mp last
    simp only [link,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl rfl
    · exact .inr (.inr used)

private theorem near_hub {f : CNF Nat} {v : Nat} (hv : v ∈ interior (compile f)) :
    v ∈ (localRows (compile f) [hub]).distinctVars := by
  have fromLink (w : Nat) (hr : link w ∈ compile f) : w ∈ (localRows (compile f) [hub]).distinctVars :=
    active (l := (w,true)) (mem_local.mpr ⟨hr,(hub,true),by simp [link],by simp⟩) (by simp [link])
  rcases interior_cases hv with rfl | rfl | bodyName
  · have hr : [(hub,true)] ∈ compile f := mem_compile.mpr (.inl (by decide))
    exact active (l := (hub,true)) (mem_local.mpr ⟨hr,(hub,true),by simp,by simp⟩) (by simp)
  · exact fromLink trigger (mem_compile.mpr (.inl (by decide)))
  · exact fromLink v (mem_compile.mpr (.inr (.inr (List.mem_map_of_mem bodyName))))

theorem flood_from_hub (f : CNF Nat) : flood 1 (compile f) ports hub = interior (compile f) := by
  simp only [flood,Function.iterate_one,grow,interior]
  apply List.filter_congr
  intro v hv
  apply Bool.eq_iff_iff.mpr
  simp only [ports,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,List.mem_singleton,bne_iff_ne]
  constructor
  · rintro (rfl | ⟨off,_⟩)
    · decide
    · exact off
  · intro off
    exact .inr ⟨off,near_hub (mem_interior.mpr ⟨hv,off⟩)⟩

end CanonicalResidual.TwoTerminal.PhaseHardness

#print axioms CanonicalResidual.TwoTerminal.PhaseHardness.phase_on_interior
#print axioms CanonicalResidual.TwoTerminal.PhaseHardness.exactEquality_iff_unsat
#print axioms CanonicalResidual.TwoTerminal.PhaseHardness.flood_from_hub
#print axioms CanonicalResidual.TwoTerminal.PhaseHardness.compile_clause_bound
