import ResidualSemanticSupportForcedFloodDetach
import ResidualChainMatchingLayout

/-! Project a positive core row through checked implications. Role witnesses
only guide the search; every emitted row has a direct CNF entailment proof. -/
namespace CanonicalResidual.LocalBinary.RelationalPorts

open Cslib.Logic.PL
open SemanticSupport.ForcedFlood.Detach (learned learned_sound)
open ChainMatching.Layout (sameLits sameLits_exact)
open BoundedInputResolution (opposite)

set_option maxHeartbeats 1250000

abbrev Lit := Literal Nat
abbrev Context := CNF Nat × List Nat × CNF Nat

def freePositive (f : CNF Nat) (v : Nat) : Bool := !(f.any fun r => r.contains (v,false))

def marksAt (f : CNF Nat) (v : Nat) (r : Clause Nat) : Bool :=
  (r.all Prod.snd && r.contains (v,true)) && r.all (fun l => l.1 == v || freePositive f l.1)

def marked (f : CNF Nat) (v : Nat) : Bool := f.any (marksAt f v)

def marks (f : CNF Nat) : List Nat := f.distinctVars.filter (marked f)

theorem freePositive_exact (f : CNF Nat) (v : Nat) :
    freePositive f v = true ↔ ∀ r ∈ f,(v,false) ∉ r := by
  simp [freePositive]

theorem marked_exact {f : CNF Nat} {v : Nat} :
    v ∈ marks f ↔ ∃ r ∈ f, (v,true) ∈ r ∧
      (∀ l ∈ r,l.2 = true) ∧ ∀ l ∈ r,l.1 ≠ v → freePositive f l.1 = true := by
  simp only [marks,List.mem_filter,marked,List.any_eq_true,marksAt,Bool.and_eq_true,List.all_eq_true,
    List.contains_iff_mem,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨_,r,hr,⟨positive,touched⟩,others⟩
    exact ⟨r,hr,touched,positive,fun l hl ne => (others l hl).resolve_left ne⟩
  · rintro ⟨r,hr,touched,positive,others⟩
    refine ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,true,touched⟩),r,hr,
      ⟨positive,touched⟩,fun l hl => ?_⟩
    by_cases eq : l.1 = v
    · exact .inl eq
    · exact .inr (others l hl eq)

def readRole (roles : List Nat) (v : Nat) (port : Bool) (r : Clause Nat) : Option Lit :=
  r.find? fun l => l.1 != v && (roles.contains l.1 == port)

def select (roles : List Nat) (units : CNF Nat) (v : Nat) (r : Clause Nat) : Option Lit :=
  let a := (readRole roles v false r).getD (0,false)
  let p := (readRole roles v true r).getD (0,false)
  if sameLits r [(v,false),a,p] && units.contains [opposite p] then some a else none

theorem select_uses_negative {roles : List Nat} {units : CNF Nat} {v : Nat} {r : Clause Nat} {l : Lit}
    (chosen : select roles units v r = some l) : (v,false) ∈ r := by
  unfold select at chosen
  dsimp only at chosen
  split at chosen
  · rename_i yes
    exact ((sameLits_exact ..).mp (Bool.and_eq_true_iff.mp yes).1).2 List.mem_cons_self
  · contradiction

def follow (ctx : Context) (v : Nat) : Option Lit :=
  (ctx.1.filterMap (select ctx.2.1 ctx.2.2 v)).head?

def projectRow (ctx : Context) (r : Clause Nat) : Option (Clause Nat) :=
  let ios := r.map (fun l => follow ctx l.1)
  if (r.all (fun l => l.2 && !ctx.2.1.contains l.1)) && ios.all Option.isSome
  then some (ios.filterMap id) else none

def prepare (k : Nat) (f : CNF Nat) : CNF Nat :=
  f.filterMap (projectRow (f,marks f,learned k f))

private theorem select_sound {roles : List Nat} {units : CNF Nat} {v : Nat}
    {r : Clause Nat} {l : Lit} (selected : select roles units v r = some l)
    {a : Nat → Bool} (guards : units.eval a = true) (row : r.eval a = true) (live : a v = true) :
    l.eval a = true := by
  unfold select at selected
  dsimp only at selected
  split at selected
  · rename_i check
    obtain rfl := (Option.some.inj selected).symm
    obtain ⟨same,unit⟩ := Bool.and_eq_true_iff.mp check
    let p := (readRole roles v true r).getD (0,false)
    have port := (CNF.eval_eq_true_iff ..).mp guards _ (List.contains_iff_mem.mp unit)
    have off : p.eval a = false := by
      change Clause.eval a [opposite p] = true at port
      obtain ⟨w,b⟩ := p
      cases b <;> cases h : a w <;> simp_all [opposite,Literal.eval,Clause.eval_cons]
    obtain ⟨t,ht,yes⟩ := (Clause.eval_eq_true_iff ..).mp row
    have options := ((sameLits_exact ..).mp same).1 ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at options
    rcases options with rfl | rfl | rfl
    · simp [live] at yes
    · exact (Literal.eval_eq_true_iff ..).mpr yes
    · exact (Bool.false_ne_true (off.symm.trans ((Literal.eval_eq_true_iff ..).mpr yes))).elim
  · contradiction

private theorem follow_sound {ctx : Context} {v : Nat} {l : Lit}
    (read : follow ctx v = some l) {a : Nat → Bool} (model : ctx.1.eval a = true)
    (units : ctx.2.2.eval a = true) (live : a v = true) : l.eval a = true := by
  obtain ⟨r,hr,hit⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? read)
  exact select_sound hit units ((CNF.eval_eq_true_iff ..).mp model r hr) live

theorem projectRow_sound {ctx : Context} {r q : Clause Nat} (projection : projectRow ctx r = some q)
    {a : Nat → Bool} (model : ctx.1.eval a = true) (units : ctx.2.2.eval a = true)
    (row : r.eval a = true) : q.eval a = true := by
  unfold projectRow at projection
  dsimp only at projection
  split at projection
  · rename_i well
    obtain rfl := (Option.some.inj projection).symm
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp row
    obtain ⟨chosen,read⟩ := Option.isSome_iff_exists.mp ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp well).2)
      (follow ctx l.1) (List.mem_map_of_mem hl))
    have pos := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp well).1 l hl)).1
    have live : a l.1 = true := yes.trans pos
    exact (Clause.eval_eq_true_iff ..).mpr ⟨chosen,List.mem_filterMap.mpr
      ⟨follow ctx l.1,List.mem_map_of_mem hl,read⟩,
      (Literal.eval_eq_true_iff ..).mp (follow_sound read model units live)⟩
  · contradiction

theorem prepare_entails (k : Nat) {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (prepare k f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q used
  obtain ⟨r,hr,project⟩ := List.mem_filterMap.mp used
  exact projectRow_sound project model (learned_sound (k := k) model) ((CNF.eval_eq_true_iff ..).mp model r hr)

#print axioms marked_exact
#print axioms select_uses_negative
#print axioms prepare_entails

end CanonicalResidual.LocalBinary.RelationalPorts
