import ResidualPrivateXORProjection
import ResidualPhaseAffineProjection

/-! Project a private parity row whose variables each guard at most one distinct exterior clause. -/
namespace CanonicalResidual.PhaseJoin.PrivateParity

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment AgreesOutside)
open AffineRows (Eqn Equations)
open AffineDenialFusion (Query)

abbrev Guard := Literal Nat × Clause Nat
abbrev Guards := List Guard
abbrev Candidate := Query × Eqn

def inside (p : List Nat × Literal Nat) : Bool := p.1.contains p.2.1
def hidden (p : List Nat × Clause Nat) : Clause Nat := p.2.filter fun l => inside (p.1,l)
def body (p : List Nat × Clause Nat) : Clause Nat := p.2.filter fun l => !inside (p.1,l)
def outside (p : List Nat × Clause Nat) : Bool := (hidden p).isEmpty
def exterior (p : List Nat × CNF Nat) : CNF Nat := p.2.filter fun c => outside (p.1,c)
def entry (p : List Nat × Clause Nat) : Guard := ((hidden p).headD (0,false),body p)
def guards (p : List Nat × CNF Nat) : Guards := (p.2.filter fun c => !outside (p.1,c)).map fun c => entry (p.1,c)
def lookup (p : Guards × Nat) : Option Guard := p.1.find? (fun g => decide (g.1.1 = p.2))
def idle (p : Guards × Nat) : Bool := ((lookup p).map fun g => g.1.2).getD false

def rest (p : Equations × Eqn) : Equations := p.1.filter fun e => decide (e ≠ p.2)

def distinct (ns : List Nat) : Bool := decide (ns.dedup.length = ns.length)

theorem distinct_exact (ns : List Nat) : distinct ns = true ↔ ns.Nodup := by
  constructor
  · intro h
    have same := (List.dedup_sublist ns).eq_of_length (of_decide_eq_true h)
    exact same ▸ List.nodup_dedup ns
  · intro h
    simp [distinct,List.dedup_eq_self.mpr h]

def check (p : Candidate) : Bool :=
  let ns := p.2.vars
  let gs := guards (ns,p.1.2)
  (((p.1.1.contains p.2 && distinct ns) &&
    (rest (p.1.1,p.2)).all (fun e => e.vars.all fun v => !(ns.contains v))) &&
    p.1.2.all (fun c => decide ((hidden (ns,c)).length ≤ 1))) &&
    gs.all (fun g => decide (lookup (gs,g.1.1) = some g))

structure Valid (p : Candidate) : Prop where
  present : p.2 ∈ p.1.1
  nodup : p.2.vars.Nodup
  scope : ∀ e ∈ rest (p.1.1,p.2), ∀ v ∈ e.vars, v ∉ p.2.vars
  clauseShape : ∀ c ∈ p.1.2, (hidden (p.2.vars,c)).length ≤ 1
  deterministic : ∀ g ∈ guards (p.2.vars,p.1.2), lookup (guards (p.2.vars,p.1.2),g.1.1) = some g

theorem check_exact (p : Candidate) : check p = true ↔ Valid p := by
  simp only [check,Bool.and_eq_true,List.contains_iff_mem,distinct_exact,List.all_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨present,nd⟩,scope⟩,shape⟩,ds⟩ => ⟨present,nd,
    fun e he v hv seen => scope e he v hv (List.contains_iff_mem.mpr seen),shape,ds⟩,
    fun h => ⟨⟨⟨⟨h.present,h.nodup⟩,fun e he v hv seen => h.scope e he v hv (List.contains_iff_mem.mp seen)⟩,
      h.clauseShape⟩,h.deterministic⟩⟩

def idleParity (p : List Nat × Guards) : Bool := (p.1.map fun v => idle (p.2,v)).sum
def hasFree (p : List Nat × Guards) : Bool := p.1.any fun v => (lookup (p.2,v)).isNone
def combined (gs : Guards) : Clause Nat := (gs.flatMap Prod.snd).dedup

def extra (e : Eqn) (gs : Guards) : CNF Nat :=
  if decide (idleParity (e.vars,gs) = e.rhs) || hasFree (e.vars,gs) then [] else [combined gs]

def projectRow (p : Candidate) : Query :=
  (rest (p.1.1,p.2),exterior (p.2.vars,p.1.2) ++ extra p.2 (guards (p.2.vars,p.1.2)))

private theorem guard_source {ns : List Nat} {f : CNF Nat} {g : Guard} (hg : g ∈ guards (ns,f)) :
    ∃ c ∈ f, outside (ns,c) = false ∧ g = entry (ns,c) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
  exact ⟨c,(List.mem_filter.mp hc).1,by simpa using (List.mem_filter.mp hc).2,rfl⟩

private theorem hidden_one {ns : List Nat} {c : Clause Nat} (touched : outside (ns,c) = false)
    (shape : (hidden (ns,c)).length ≤ 1) : hidden (ns,c) = [(entry (ns,c)).1] := by
  unfold entry
  cases h : hidden (ns,c) with
  | nil => simp [outside,h] at touched
  | cons l ls =>
    have len : ls.length = 0 := by
      rw [h,List.length_cons] at shape
      omega
    rw [List.eq_nil_of_length_eq_zero len]
    rfl

private theorem hidden_name {ns : List Nat} {c : Clause Nat} (touched : outside (ns,c) = false)
    (shape : (hidden (ns,c)).length ≤ 1) : (entry (ns,c)).1.1 ∈ ns := by
  have finds : (entry (ns,c)).1 ∈ hidden (ns,c) := by rw [hidden_one touched shape]; simp
  exact List.contains_iff_mem.mp (List.mem_filter.mp finds).2

private theorem body_outside {ns : List Nat} {c : Clause Nat} {l : Literal Nat} (h : l ∈ body (ns,c)) : l.1 ∉ ns := by
  have test := (List.mem_filter.mp h).2
  simpa [inside,List.contains_iff_mem] using test

theorem exterior_outside {ns : List Nat} {c : Clause Nat} (h : outside (ns,c) = true) {l : Literal Nat}
    (hl : l ∈ c) : l.1 ∉ ns := by
  intro v
  have m : l ∈ hidden (ns,c) := List.mem_filter.mpr ⟨hl,List.contains_iff_mem.mpr v⟩
  rw [List.isEmpty_iff.mp h] at m
  exact List.not_mem_nil m

theorem clause_agrees {ns : List Nat} {c : Clause Nat} {a b : Assignment} (same : AgreesOutside ns b a)
    (scope : ∀ l ∈ c, l.1 ∉ ns) : c.eval b = c.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  exact ⟨fun ⟨l,hl,h⟩ => ⟨l,hl,(same l.1 (scope l hl)).symm.trans h⟩,
    fun ⟨l,hl,h⟩ => ⟨l,hl,(same l.1 (scope l hl)).trans h⟩⟩

private theorem frame_agrees {p : Candidate} (valid : Valid p) {a b : Assignment} (same : AgreesOutside p.2.vars b a) :
    AffineUnitPropagation.Holds ((projectRow p).1,exterior (p.2.vars,p.1.2)) b ↔
      AffineUnitPropagation.Holds ((projectRow p).1,exterior (p.2.vars,p.1.2)) a := by
  have eq (e : Eqn) (he : e ∈ (projectRow p).1) : e.Holds b ↔ e.Holds a := by
    unfold AffineEquation.Holds
    rw [List.map_congr_left (fun v hv => same v (valid.scope e he v hv))]
  have ec (c : Clause Nat) (hc : c ∈ exterior (p.2.vars,p.1.2)) : c.eval b = c.eval a :=
    clause_agrees same (fun _ => exterior_outside (List.mem_filter.mp hc).2)
  simp only [AffineUnitPropagation.Holds,AffineSystem.Holds,CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨f,c⟩
    exact ⟨fun e he => (eq e he).mp (f e he),fun d hd => (ec d hd).symm.trans (c d hd)⟩
  · rintro ⟨f,c⟩
    exact ⟨fun e he => (eq e he).mpr (f e he),fun d hd => (ec d hd).trans (c d hd)⟩

private theorem touched_clause {ns : List Nat} {c : Clause Nat} (touched : outside (ns,c) = false)
    (shape : (hidden (ns,c)).length ≤ 1) (a : Assignment) :
    c.eval a = true ↔ a (entry (ns,c)).1.1 = (entry (ns,c)).1.2 ∨ (entry (ns,c)).2.eval a = true := by
  have only := hidden_one touched shape
  simp only [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,h⟩
    by_cases occurs : inside (ns,l) = true
    · have mem : l ∈ hidden (ns,c) := List.mem_filter.mpr ⟨hl,occurs⟩
      rw [only] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact Or.inl h
    · exact Or.inr ⟨l,List.mem_filter.mpr ⟨hl,by simpa using occurs⟩,h⟩
  · rintro (on | ⟨l,hl,h⟩)
    · have mem : (entry (ns,c)).1 ∈ hidden (ns,c) := by rw [only]; simp
      exact ⟨_,(List.mem_filter.mp mem).1,on⟩
    · exact ⟨l,(List.mem_filter.mp hl).1,h⟩

theorem guard_frame {ns : List Nat} {f : CNF Nat} (shape : ∀ c ∈ f, (hidden (ns,c)).length ≤ 1)
    (a : Assignment) : f.eval a = true ↔ (exterior (ns,f)).eval a = true ∧
      ∀ g ∈ guards (ns,f), a g.1.1 = g.1.2 ∨ g.2.eval a = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro all
    refine ⟨fun c hc => all _ (List.mem_filter.mp hc).1,fun g hg => ?_⟩
    obtain ⟨c,hc,hit,rfl⟩ := guard_source hg
    exact (touched_clause hit (shape _ hc) a).mp (all c hc)
  · rintro ⟨ext,rule⟩ c hc
    cases h : outside (ns,c) with
    | true => exact ext _ (List.mem_filter.mpr ⟨hc,h⟩)
    | false =>
      have has : entry (ns,c) ∈ guards (ns,f) :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hc,by simp [h]⟩)
      exact (touched_clause h (shape _ hc) a).mpr (rule _ has)

theorem guard_scope {ns : List Nat} {f : CNF Nat} (shape : ∀ c ∈ f, (hidden (ns,c)).length ≤ 1)
    {g : Guard} (hg : g ∈ guards (ns,f)) : g.1.1 ∈ ns ∧ ∀ l ∈ g.2, l.1 ∉ ns := by
  obtain ⟨c,hc,h,rfl⟩ := guard_source hg
  exact ⟨hidden_name h (shape c hc),fun _ hl => body_outside hl⟩

private theorem lookup_spec {gs : Guards} {v : Nat} {g : Guard} (h : lookup (gs,v) = some g) :
    g ∈ gs ∧ g.1.1 = v :=
  ⟨List.mem_of_find?_eq_some h,of_decide_eq_true (List.find?_some (p := fun (g : Guard) => decide (g.1.1 = v)) h)⟩

private theorem extra_exact (e : Eqn) (gs : Guards) (a : Assignment) : (extra e gs).eval a = true ↔
    idleParity (e.vars,gs) = e.rhs ∨ (∃ v ∈ e.vars, lookup (gs,v) = none) ∨ ∃ g ∈ gs, g.2.eval a = true := by
  have free : hasFree (e.vars,gs) = true ↔ ∃ v ∈ e.vars, lookup (gs,v) = none := by
    simp [hasFree,List.any_eq_true,Option.isNone_iff_eq_none]
  have clause : (combined gs).eval a = true ↔ ∃ g ∈ gs, g.2.eval a = true := by
    simp only [combined,Clause.eval_eq_true_iff,List.mem_dedup,List.mem_flatMap]
    exact ⟨fun ⟨l,⟨g,hg,hl⟩,h⟩ => ⟨g,hg,l,hl,h⟩,fun ⟨g,hg,l,hl,h⟩ => ⟨l,⟨g,hg,hl⟩,h⟩⟩
  by_cases same : idleParity (e.vars,gs) = e.rhs
  · simp [extra,same]
  · by_cases openSlot : hasFree (e.vars,gs) = true
    · simp [extra,same,openSlot,free.mp openSlot]
    · have none : ¬ (∃ v ∈ e.vars, lookup (gs,v) = none) := fun h => openSlot (free.mpr h)
      rw [or_iff_right same,or_iff_right none]
      simpa [extra,same,openSlot] using clause

theorem row_projection {p : Candidate} (valid : Valid p) (a : Assignment) :
    AffineUnitPropagation.Holds (projectRow p) a ↔
      ∃ b : Assignment, AgreesOutside p.2.vars b a ∧ AffineUnitPropagation.Holds p.1 b := by
  let gs := guards (p.2.vars,p.1.2)
  have find (g : Guard) (hg : g ∈ gs) : lookup (gs,g.1.1) = some g := valid.deterministic g hg
  have inactive (g : Guard) (hg : g ∈ gs) : idle (gs,g.1.1) = g.1.2 := by simp [idle,find g hg]
  have names (g : Guard) (hg : g ∈ gs) : g.1.1 ∈ p.2.vars := by
    obtain ⟨c,hc,h,rfl⟩ := guard_source hg
    exact hidden_name h (valid.clauseShape c hc)
  have bodySame (g : Guard) (hg : g ∈ gs) {b : Assignment} (same : AgreesOutside p.2.vars b a) :
      g.2.eval b = g.2.eval a := by
    obtain ⟨c,_,_,rfl⟩ := guard_source hg
    exact clause_agrees same (fun _ h => body_outside h)
  have separate (b : Assignment) : p.1.1.Holds b ↔ (projectRow p).1.Holds b ∧ p.2.Holds b := by
    constructor
    · exact fun h => ⟨fun e he => h e (List.mem_filter.mp he).1,h p.2 valid.present⟩
    · rintro ⟨tail,row⟩ e he
      by_cases same : e = p.2
      · simpa only [same] using row
      · exact tail e (List.mem_filter.mpr ⟨he,decide_eq_true same⟩)
  have view : AffineUnitPropagation.Holds (projectRow p) a ↔
      AffineUnitPropagation.Holds ((projectRow p).1,exterior (p.2.vars,p.1.2)) a ∧ (extra p.2 gs).eval a = true := by
    simp only [gs,AffineUnitPropagation.Holds,projectRow,CNF.eval_append,Bool.and_eq_true,and_assoc]
  constructor
  · intro h
    obtain ⟨frame,extraModel⟩ := view.mp h
    let b : Assignment := fun v => if p.2.vars.contains v then idle (gs,v) else a v
    have withIdle (v : Nat) (inside : v ∈ p.2.vars) : b v = idle (gs,v) := by
      simp [b,inside]
    have same : AgreesOutside p.2.vars b a := by
      intro v hv
      simp [b,hv]
    have make (w : Assignment) (agree : AgreesOutside p.2.vars w a) (rowOk : p.2.Holds w)
        (guardOk : ∀ g ∈ gs, w g.1.1 = g.1.2 ∨ g.2.eval w = true) :
        ∃ b : Assignment, AgreesOutside p.2.vars b a ∧ AffineUnitPropagation.Holds p.1 b := by
      obtain ⟨newF,newC⟩ := (frame_agrees valid agree).mpr frame
      exact ⟨w,agree,(separate w).mpr ⟨newF,rowOk⟩,(guard_frame valid.clauseShape w).mpr ⟨newC,guardOk⟩⟩
    rcases (extra_exact _ _ _).mp extraModel with parity | option
    · have rowOk : p.2.Holds b := by
        unfold AffineEquation.Holds
        rw [List.map_congr_left withIdle]
        exact parity
      exact make b same rowOk fun g hg => Or.inl ((withIdle _ (names g hg)).trans (inactive g hg))
    · have escape : ∃ v ∈ p.2.vars, ∀ g ∈ gs, g.1.1 = v → g.2.eval a = true := by
        rcases option with ⟨v,hv,none⟩ | ⟨g,hg,loads⟩
        · refine ⟨v,hv,fun g hg eq => ?_⟩
          have present := find g hg
          rw [eq,none] at present
          cases present
        · refine ⟨g.1.1,names g hg,fun g' hg' eq => ?_⟩
          have sameKey := find _ hg'
          rw [eq,find g hg] at sameKey
          obtain rfl := (Option.some.inj sameKey).symm
          exact loads
      obtain ⟨v,hv,escape⟩ := escape
      obtain ⟨bit,hold⟩ := AffineRows.witness valid.nodup hv b
      let w := Function.update b v bit
      have agree : AgreesOutside p.2.vars w a := by
        intro u hu
        have neq : u ≠ v := fun eq => hu (eq ▸ hv)
        exact (Function.update_of_ne neq _ _).trans (same u hu)
      apply make w agree hold
      intro g hg
      by_cases isV : g.1.1 = v
      · exact Or.inr ((bodySame g hg agree).trans (escape g hg isV))
      · exact Or.inl ((Function.update_of_ne isV _ _).trans ((withIdle _ (names g hg)).trans (inactive g hg)))
  · rintro ⟨b,agree,board,cnf⟩
    obtain ⟨f,localRow⟩ := (separate b).mp board
    obtain ⟨out,each⟩ := (guard_frame valid.clauseShape b).mp cnf
    refine view.mpr ⟨(frame_agrees valid agree).mp ⟨f,out⟩,(extra_exact _ _ _).mpr ?_⟩
    by_cases many : (∃ v ∈ p.2.vars, lookup (gs,v) = none) ∨ ∃ g ∈ gs, g.2.eval a = true
    · exact Or.inr many
    · apply Or.inl
      have eq (v : Nat) (hv : v ∈ p.2.vars) : b v = idle (gs,v) := by
        cases h : lookup (gs,v) with
        | none => exact (many (Or.inl ⟨v,hv,h⟩)).elim
        | some g =>
          obtain ⟨hg,key⟩ := lookup_spec h
          rcases each g hg with matched | bodyOk
          · simpa [idle,h,key] using matched
          · exact (many (Or.inr ⟨g,hg,(bodySame g hg agree).symm.trans bodyOk⟩)).elim
      change (p.2.vars.map _).sum = p.2.rhs
      rw [← List.map_congr_left eq]
      exact localRow

end CanonicalResidual.PhaseJoin.PrivateParity

#print axioms CanonicalResidual.PhaseJoin.PrivateParity.check_exact
#print axioms CanonicalResidual.PhaseJoin.PrivateParity.row_projection
