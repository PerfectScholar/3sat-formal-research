import ResidualJointBoundaryUnateFourDiscover

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour

open Cslib.Logic.PL
open BooleanWitnessAlgebra.Conditional.Syndrome.WideGrid (opening opening_fresh)

set_option maxHeartbeats 1150000
set_option maxRecDepth 13500

def normalizeWith (v : Word) (f : CNF Nat) : Table :=
  (f.map (fun row => canon v (row.map Prod.fst))).dedup

def normalized (f : CNF Nat) : Table := normalizeWith f.distinctVars f

theorem normalized_canonical (f : CNF Nat) : CanonicalTable f.distinctVars (normalized f) := by
  refine ⟨List.nodup_dedup _,?_⟩
  intro r used
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact canon_stable _ _

private theorem row_named {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) :
    r.map Prod.fst ⊆ f.distinctVars := by
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩)

private theorem normalize_row {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) :
    (canon f.distinctVars (r.map Prod.fst)).toFinset = (r.map Prod.fst).toFinset := by
  ext v
  simp only [List.mem_toFinset,mem_canon]
  exact ⟨And.right,fun h => ⟨row_named used h,h⟩⟩

theorem normalized_sets {f : CNF Nat} {s : Row} :
    s ∈ sets (normalized f) ↔ ∃ r ∈ f,(r.map Prod.fst).toFinset = s := by
  rw [mem_sets]
  constructor
  · rintro ⟨row,used,same⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    exact ⟨r,hr,(normalize_row hr).symm.trans same⟩
  · rintro ⟨r,hr,same⟩
    exact ⟨_,List.mem_dedup.mpr (List.mem_map_of_mem hr),(normalize_row hr).trans same⟩

def coherent (ls : Clause Nat) : Bool :=
  ls.all fun l => !ls.contains (l.1,!l.2)

def signAt (ls : Clause Nat) (v : Nat) : Bool :=
  ((ls.find? (fun l => l.1 == v)).getD (v,false)).2

theorem sign_agrees {ls : Clause Nat} (good : coherent ls = true) {l : Literal Nat} (used : l ∈ ls) :
    signAt ls l.1 = l.2 := by
  cases picked : ls.find? (fun w => w.1 == l.1) with
  | none =>
    have impossible := List.find?_eq_none.mp picked l used
    simp at impossible
  | some w =>
    have inList := List.mem_of_find?_eq_some picked
    have eq : w.1 = l.1 := beq_iff_eq.mp (List.find?_some (p := fun x : Literal Nat => x.1 == l.1) picked)
    have badFree : (l.1,!l.2) ∉ ls := by
      have okay := List.all_eq_true.mp good l used
      simpa using okay
    have sign : w.2 = l.2 := by
      by_contra neq
      have inverse := Bool.eq_not_of_ne neq
      have equal : w = (l.1,!l.2) := Prod.ext eq inverse
      exact badFree (equal ▸ inList)
    simp [signAt,picked,sign]

theorem normalized_exact {f : CNF Nat} (good : coherent f.flatten = true) (a : Nat → Bool) :
    f.eval a = true ↔ Target (sets (normalized f)) (signAt f.flatten) a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all s used
    obtain ⟨r,hr,rfl⟩ := normalized_sets.mp used
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp (all r hr)
    have agree := sign_agrees good (List.mem_flatten.mpr ⟨r,hr,hl⟩)
    exact ⟨l.1,List.mem_toFinset.mpr (List.mem_map_of_mem hl),on.trans agree.symm⟩
  · intro every r hr
    obtain ⟨v,hv,on⟩ := every _ (normalized_sets.mpr ⟨r,hr,rfl⟩)
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have agrees := sign_agrees good (List.mem_flatten.mpr ⟨r,hr,hl⟩)
    have value : a l.1 = signAt f.flatten l.1 := eq.symm ▸ on
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,value.trans agrees⟩

def gate (ls : Clause Nat) (t : Table) : Bool :=
  coherent ls && !t.isEmpty && t.all (fun r => r.length == 4)

private theorem gate_shape {f : CNF Nat} (ok : gate f.flatten (normalized f) = true) :
    coherent f.flatten = true ∧ normalized f ≠ [] ∧ Shape (sets (normalized f)) := by
  rw [gate,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨consistent,live⟩,all⟩ := ok
  have nonempty : normalized f ≠ [] := by simpa using live
  refine ⟨consistent,nonempty,?_,?_⟩
  · have seen : (normalized f).headD [] ∈ normalized f := by cases h : normalized f <;> simp_all
    exact ⟨_,mem_sets.mpr ⟨_,seen,rfl⟩⟩
  · intro r hr
    obtain ⟨w,hw,rfl⟩ := mem_sets.mp hr
    have unique := canonical_nodup ((normalized_canonical f).2 w hw) (CNF.nodup_distinctVars f)
    exact (List.toFinset_card_of_nodup unique).trans (beq_iff_eq.mp (List.all_eq_true.mp all w hw))

def signed (ls : Clause Nat) (t : Table) : CNF Nat :=
  t.map (fun r => r.map (fun v => (v,signAt ls v)))

theorem signed_exact (ls : Clause Nat) (t : Table) (a : Nat → Bool) :
    (signed ls t).eval a = true ↔ Target (sets t) (signAt ls) a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro model s hs
    obtain ⟨r,hr,rfl⟩ := mem_sets.mp hs
    have hit := model _ (List.mem_map_of_mem hr)
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact ⟨v,List.mem_toFinset.mpr hv,yes⟩
  · intro target row used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨v,hv,yes⟩ := target _ (mem_sets.mpr ⟨r,hr,rfl⟩)
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨(v,signAt ls v),List.mem_map_of_mem (List.mem_toFinset.mp hv),yes⟩

def selectorName (f : CNF Nat) : Nat := opening f.flatten

def emitAt (x : Nat) (ls : Clause Nat) (p : Split) : CNF Nat :=
  TwoShared.selector x (signed ls p.1,signed ls p.2)

def emit (ls : Clause Nat) (p : Split) : CNF Nat := emitAt (opening ls) ls p

private theorem emit_width_at {x : Nat} {ls : Clause Nat} {p : Split} (left : ∀ r ∈ p.1,r.length = 2) (right : ∀ r ∈ p.2,r.length = 2) :
    ∀ r ∈ emitAt x ls p,r.length ≤ 3 := by
  apply TwoShared.selector_width
  · intro r used
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp used
    simp [left row hr]
  · intro r used
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp used
    simp [right row hr]

theorem emit_width {ls : Clause Nat} {p : Split} (left : ∀ r ∈ p.1,r.length = 2)
    (right : ∀ r ∈ p.2,r.length = 2) : ∀ r ∈ emit ls p,r.length ≤ 3 := emit_width_at left right

private theorem emit_width_from_factor {x : Nat} {f : CNF Nat} {p : Split}
    (wl : CanonicalTable f.distinctVars p.1) (wr : CanonicalTable f.distinctVars p.2)
    (split : Factor (sets (normalized f)) (sets p.1) (sets p.2)) :
    ∀ r ∈ emitAt x f.flatten p,r.length ≤ 3 := by
  have widthSide {t : Table} (well : CanonicalTable f.distinctVars t)
      (narrow : ∀ s ∈ sets t,s.card = 2) (r : Word) (used : r ∈ t) : r.length = 2 := by
    have nd := canonical_nodup (well.2 r used) (CNF.nodup_distinctVars f)
    exact (List.toFinset_card_of_nodup nd).symm.trans (narrow _ (mem_sets.mpr ⟨r,used,rfl⟩))
  exact emit_width_at (widthSide wl split.1) (widthSide wr split.2.1)

private theorem signed_support {f : CNF Nat} {t : Table} (well : CanonicalTable f.distinctVars t) :
    (signed f.flatten t).vars ⊆ f.vars := by
  intro v hit
  obtain ⟨row,used,b,seen⟩ := CNF.mem_vars.mp hit
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨w,hw,same⟩ := List.mem_map.mp seen
  have name : w = v := congrArg Prod.fst same
  subst w
  exact CNF.mem_distinctVars.mp ((mem_canon.mp ((well.2 r hr).symm ▸ hw)).1)

private theorem emit_exact {x : Nat} {f : CNF Nat} (fresh : x ∉ f.vars)
    (good : coherent f.flatten = true) {p : Split}
    (wl : CanonicalTable f.distinctVars p.1) (wr : CanonicalTable f.distinctVars p.2)
    (split : Factor (sets (normalized f)) (sets p.1) (sets p.2)) (a : Nat → Bool) :
    ExtendsBy (emitAt x f.flatten p) {x} a ↔ f.eval a = true := by
  have outside {t : Table} (well : CanonicalTable f.distinctVars t) :
      ∀ row ∈ signed f.flatten t,∀ l ∈ row,l.1 ≠ x := by
    intro row used l seen eq
    apply fresh
    exact signed_support well (eq ▸ CNF.mem_vars.mpr ⟨row,used,l.2,seen⟩)
  unfold emitAt
  rw [TwoShared.selector_exact (p := (signed f.flatten p.1,signed f.flatten p.2))
      (x := x) (outside wl) (outside wr),signed_exact,signed_exact,normalized_exact good,
    split.2.2.2,target_product]

abbrev Pack := Clause Nat × Table

def prepare (f : CNF Nat) : Pack := (f.flatten,normalized f)

def dispatchAt (x : Nat) (p : Pack) : Option (CNF Nat) :=
  if gate p.1 p.2 then (discover p.2).map (emitAt x p.1) else none

def dispatch (p : Pack) : Option (CNF Nat) := dispatchAt (opening p.1) p

def compileAt (x : Nat) (f : CNF Nat) : Option (CNF Nat) := dispatchAt x (prepare f)

def compile (f : CNF Nat) : Option (CNF Nat) := compileAt (selectorName f) f

private theorem compiled {x : Nat} {f g : CNF Nat} (hit : compileAt x f = some g) :
    coherent f.flatten = true ∧ ∃ p : Split,CanonicalTable f.distinctVars p.1 ∧
       CanonicalTable f.distinctVars p.2 ∧ Factor (sets (normalized f)) (sets p.1) (sets p.2) ∧
       g = emitAt x f.flatten p := by
  unfold compileAt dispatchAt at hit
  split at hit
  · rename_i ok
    have gateOK : gate f.flatten (normalized f) = true := ok
    obtain ⟨p,found,eq⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨wl,wr,spec⟩ := discover_exact (CNF.nodup_distinctVars f) (normalized_canonical f) found
    exact ⟨(gate_shape gateOK).1,p,wl,wr,spec,eq.symm⟩
  · contradiction

theorem compile_at_exact {x : Nat} {f g : CNF Nat} (hit : compileAt x f = some g)
    (fresh : x ∉ f.vars) (a : Nat → Bool) :
    ExtendsBy g {x} a ↔ f.eval a = true := by
  obtain ⟨good,_,wl,wr,spec,rfl⟩ := compiled hit
  exact emit_exact fresh good wl wr spec a

theorem compile_at_width {x : Nat} {f g : CNF Nat} (hit : compileAt x f = some g) :
    ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨_,_,wl,wr,spec,rfl⟩ := compiled hit
  exact emit_width_from_factor wl wr spec

theorem compile_at_support {x : Nat} {f g : CNF Nat} (hit : compileAt x f = some g) :
    g.vars ⊆ x :: f.vars := by
  obtain ⟨_,p,wl,wr,_,rfl⟩ := compiled hit
  intro v used
  rcases TwoShared.selector_support used with same | left | right
  · exact List.mem_cons.mpr (Or.inl same)
  · exact List.mem_cons_of_mem _ (signed_support wl left)
  · exact List.mem_cons_of_mem _ (signed_support wr right)

theorem selector_name_fresh (f : CNF Nat) : selectorName f ∉ f.vars := by
  intro live
  obtain ⟨row,used,b,seen⟩ := CNF.mem_vars.mp live
  have lt := opening_fresh (List.mem_flatten.mpr ⟨row,used,seen⟩)
  exact (Nat.lt_irrefl _) lt

theorem compile_exact {f g : CNF Nat} (hit : compile f = some g) (a : Nat → Bool) :
    ExtendsBy g {selectorName f} a ↔ f.eval a = true :=
  compile_at_exact hit (selector_name_fresh f) a

theorem compile_width {f g : CNF Nat} (hit : compile f = some g) : ∀ r ∈ g,r.length ≤ 3 :=
  compile_at_width hit

theorem compile_sat {f g : CNF Nat} (hit : compile f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨a,(compile_exact hit a).mp ⟨a,fun _ _ => rfl,yes⟩⟩
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (compile_exact hit a).mpr yes
    exact ⟨b,model⟩

theorem accepts_iff {f : CNF Nat} (ready : gate f.flatten (normalized f) = true) :
    (compile f).isSome = true ↔ ∃ g : CNF Nat,∃ aux : Finset Nat,
      aux.card ≤ 1 ∧ (∀ r ∈ g,r.length ≤ 3) ∧ RepresentsRelation g aux (fun a => f.eval a = true) := by
  constructor
  · intro accepted
    obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp accepted
    exact ⟨g,{selectorName f},by simp,compile_width hit,compile_exact hit⟩
  · rintro ⟨g,aux,few,width,exact⟩
    obtain ⟨good,live,shape⟩ := gate_shape ready
    have same : RepresentsRelation g aux (Target (sets (normalized f)) (signAt f.flatten)) :=
      fun a => (exact a).trans (normalized_exact good a)
    have possible := one_aux_factors shape (signAt f.flatten) few same width
    have accepted := discover_complete (CNF.nodup_distinctVars f) (normalized_canonical f) live possible
    unfold compile compileAt dispatchAt
    change (if gate f.flatten (normalized f) then
      (discover (normalized f)).map (emitAt (selectorName f) f.flatten) else none).isSome = true
    rw [ite_eq_left ready,Option.isSome_map]
    exact accepted

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour
