import ResidualBinaryTorsoCenterContractionNative

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector

open Cslib.Logic.PL
open CenterContraction (touches hit hit_eval)

def outside (p : Pins) (l : Literal Nat) : Bool := l.1 != p.1 && l.1 != p.2

def remainder (p : Pins) (r : Clause Nat) : Clause Nat := r.filter (outside p)

def assign (p : Pins) (s : Bool) (a : Nat → Bool) (v : Nat) : Bool :=
  if v = p.1 then s else if v = p.2 then !s else a v

def output (p : Pins) (selector : Nat) (r : Clause Nat) : CNF Nat :=
  if touches p r then
    if hit p (false,true) r then
      if hit p (true,false) r then [] else [(selector,false) :: remainder p r]
    else [(selector,true) :: remainder p r]
  else [r]

def compile (q : Query) : CNF Nat := q.1.flatMap (output q.2 (TwinCenters.center q))

theorem one_output (p : Pins) (selector : Nat) (r : Clause Nat) : (output p selector r).length ≤ 1 := by
  by_cases on : touches p r = true <;> by_cases low : hit p (false,true) r = true <;>
    by_cases high : hit p (true,false) r = true <;> simp [output,on,low,high]

theorem output_count (q : Query) : (compile q).length ≤ q.1.length := by
  let emit := output q.2 (TwinCenters.center q)
  have go (f : CNF Nat) : (f.flatMap emit).length ≤ f.length := by
    induction f with
    | nil => rfl
    | cons r rs ih =>
      have size := one_output q.2 (TwinCenters.center q) r
      change (emit r).length ≤ 1 at size
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact go q.1

theorem remainder_shorter {p : Pins} {r : Clause Nat} (h : touches p r = true) :
    (remainder p r).length < r.length := by
  obtain ⟨l,hl,on⟩ := List.any_eq_true.mp h
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨l,hl,?_⟩
  rcases Bool.or_eq_true_iff.mp on with first | second
  · simp [outside,beq_iff_eq.mp first]
  · simp [outside,beq_iff_eq.mp second]

theorem output_width (p : Pins) (selector : Nat) {r c : Clause Nat} (h : c ∈ output p selector r) :
    c.length ≤ r.length := by
  by_cases on : touches p r = true
  · have smaller := remainder_shorter on
    cases low : hit p (false,true) r <;> cases high : hit p (true,false) r <;>
      simp [output,on,low,high] at h <;> subst c <;> simp only [List.length_cons] <;> omega
  · have same : c = r := by simpa [output,on] using h
    simp [same]

theorem width_preserved (q : Query) (width : ∀ r ∈ q.1,r.length ≤ 3) :
    ∀ r ∈ compile q,r.length ≤ 3 := by
  intro r hr
  obtain ⟨src,hs,hit⟩ := List.mem_flatMap.mp hr
  exact (output_width _ _ hit).trans (width src hs)

theorem output_literal {p : Pins} {selector : Nat} {r c : Clause Nat} {l : Literal Nat}
    (row : c ∈ output p selector r) (lit : l ∈ c) :
    l.1 = selector ∨ (l ∈ r ∧ l.1 ≠ p.1 ∧ l.1 ≠ p.2) := by
  have wrapped (b : Bool) (h : l ∈ (selector,b) :: remainder p r) :
      l.1 = selector ∨ (l ∈ r ∧ l.1 ≠ p.1 ∧ l.1 ≠ p.2) := by
    rcases List.mem_cons.mp h with rfl | inRest
    · exact .inl rfl
    · obtain ⟨original,away⟩ := List.mem_filter.mp inRest
      exact .inr ⟨original,by simpa [outside,Bool.and_eq_true] using away⟩
  cases on : touches p r
  · have same : c = r := by simpa [output,on] using row
    subst c
    exact .inr ⟨lit,CenterContraction.untouched on lit⟩
  · cases low : hit p (false,true) r <;> cases high : hit p (true,false) r <;>
      simp [output,on,low,high] at row <;> subst c <;> exact wrapped _ lit

theorem compile_names (q : Query) {v : Nat} (h : v ∈ (compile q).vars) :
    v ≠ q.2.1 ∧ v ≠ q.2.2 ∧ (v = TwinCenters.center q ∨ v ∈ q.1.vars) := by
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp h
  obtain ⟨src,hs,emitted⟩ := List.mem_flatMap.mp hc
  rcases output_literal emitted hl with atSelector | ⟨original,left,right⟩
  · have first := TwinCenters.anchor_lt_center ((TwinCenters.mem_anchors q q.2.1).mpr (.inl rfl))
    have second := TwinCenters.anchor_lt_center ((TwinCenters.mem_anchors q q.2.2).mpr (.inr (.inl rfl)))
    change v = TwinCenters.center q at atSelector
    exact ⟨by omega,by omega,.inl atSelector⟩
  · exact ⟨left,right,.inr (CNF.mem_vars.mpr ⟨src,hs,b,original⟩)⟩

theorem one_side_hits {p : Pins} {r : Clause Nat} (h : touches p r = true) :
    hit p (false,true) r = true ∨ hit p (true,false) r = true := by
  obtain ⟨⟨v,b⟩,hl,near⟩ := List.any_eq_true.mp h
  have casesV : v = p.1 ∨ v = p.2 := by simpa [Bool.or_eq_true] using near
  rcases casesV with rfl | rfl <;> cases b
  · exact .inl (by simp [hit,hl])
  · exact .inr (by simp [hit,hl])
  · exact .inr (by simp [hit,hl])
  · exact .inl (by simp [hit,hl])

theorem row_eval (p : Pins) (a : Nat → Bool) (s : Bool) (r : Clause Nat) (sep : p.1 ≠ p.2) :
    r.eval (assign p s a) = (hit p (s,!s) r || (remainder p r).eval a) := by
  have x : assign p s a p.1 = s := by simp [assign]
  have y : assign p s a p.2 = !s := by simp [assign,Ne.symm sep]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true]
  constructor
  · intro model
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp model
    by_cases first : l.1 = p.1
    · have sign : l.2 = s := by simpa only [first,x] using yes.symm
      have eq : l = (p.1,s) := Prod.ext first sign
      have present : (p.1,s) ∈ r := eq ▸ hl
      exact .inl (by simp [hit,present])
    · by_cases second : l.1 = p.2
      · have sign : l.2 = !s := by simpa only [second,y] using yes.symm
        have eq : l = (p.2,!s) := Prod.ext second sign
        have present : (p.2,!s) ∈ r := eq ▸ hl
        exact .inl (by simp [hit,present])
      · exact .inr ((Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,by simp [outside,first,second]⟩,
          by simpa [assign,first,second] using yes⟩)
  · rintro (h | h)
    · exact hit_eval x y h
    · obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp h
      have off : l.1 ≠ p.1 ∧ l.1 ≠ p.2 := by simpa [outside,Bool.and_eq_true] using (List.mem_filter.mp hl).2
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,by simpa [assign,off.1,off.2] using yes⟩

theorem output_eval (p : Pins) (selector : Nat) (a : Nat → Bool) (r : Clause Nat) (sep : p.1 ≠ p.2) :
    (output p selector r).eval a = r.eval (assign p (a selector) a) := by
  by_cases on : touches p r = true
  · have covered := one_side_hits on
    rw [row_eval _ _ _ _ sep]
    cases low : hit p (false,true) r <;> cases high : hit p (true,false) r <;> cases b : a selector <;>
      simp_all [output,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Literal.eval]
  · have off : touches p r = false := Bool.eq_false_iff.mpr on
    rw [output,ite_eq_right on,CNF.eval_cons,CNF.eval_nil,Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff]
    constructor <;> rintro ⟨l,hl,yes⟩ <;>
      obtain ⟨left,right⟩ := CenterContraction.untouched off hl <;>
      exact ⟨l,hl,by simpa [assign,left,right] using yes⟩

theorem flatMap_output_eval (q : Query) (selector : Nat) (sep : q.2.1 ≠ q.2.2) (a : Nat → Bool) :
    CNF.eval a (q.1.flatMap (output q.2 selector)) = q.1.eval (assign q.2 (a selector) a) := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_flatMap_eq_true_iff,CNF.eval_eq_true_iff]
  constructor <;> intro h r hr
  · rw [← output_eval q.2 selector a r sep]
    exact h r hr
  · rw [output_eval q.2 selector a r sep]
    exact h r hr

theorem compile_eval (q : Query) (sep : q.2.1 ≠ q.2.2) (a : Nat → Bool) :
    (compile q).eval a = q.1.eval (assign q.2 (a (TwinCenters.center q)) a) :=
  flatMap_output_eval q (TwinCenters.center q) sep a

theorem compile_phase (q : Query) (sep : q.2.1 ≠ q.2.2) (s : Bool) :
    (∃ a : Nat → Bool, (compile q).eval a = true ∧ a (TwinCenters.center q) = s) ↔ admits q (s,!s) := by
  constructor
  · rintro ⟨a,model,h⟩
    rw [compile_eval q sep,h] at model
    exact ⟨assign q.2 s a,model,by simp [assign],by simp [assign,Ne.symm sep]⟩
  · rintro ⟨a,model,left,right⟩
    let m (v : Nat) := if v = TwinCenters.center q then s else a v
    have selected : m (TwinCenters.center q) = s := by simp [m]
    refine ⟨m,?_,selected⟩
    rw [compile_eval q sep,selected]
    have agreement (v : Nat) (hv : v ∈ q.1.vars) : assign q.2 s m v = a v := by
      have lt := TwinCenters.anchor_lt_center ((TwinCenters.mem_anchors q v).mpr (.inr (.inr hv)))
      by_cases x : v = q.2.1
      · simpa [assign,x] using left.symm
      · by_cases y : v = q.2.2
        · simpa [assign,y,Ne.symm sep] using right.symm
        · simp [assign,x,y,m,show v ≠ TwinCenters.center q by omega]
    exact (CNF.eval_congr agreement).trans model

theorem compile_union (q : Query) (sep : q.2.1 ≠ q.2.2) :
    (compile q).Satisfiable ↔ admits q (false,true) ∨ admits q (true,false) := by
  constructor
  · rintro ⟨a,model⟩
    cases h : a (TwinCenters.center q)
    · exact .inl ((compile_phase q sep false).mp ⟨a,model,h⟩)
    · exact .inr ((compile_phase q sep true).mp ⟨a,model,h⟩)
  · rintro (h | h)
    · obtain ⟨a,model,_⟩ := (compile_phase q sep false).mpr h
      exact ⟨a,model⟩
    · obtain ⟨a,model,_⟩ := (compile_phase q sep true).mpr h
      exact ⟨a,model⟩

theorem compile_if_opposite (q : Query) (sep : q.2.1 ≠ q.2.2)
    (opposite : ∀ a, q.1.eval a = true → a q.2.1 ≠ a q.2.2) :
    (compile q).Satisfiable ↔ q.1.Satisfiable := by
  rw [compile_union q sep]
  constructor
  · rintro (⟨a,model,_,_⟩ | ⟨a,model,_,_⟩) <;> exact ⟨a,model⟩
  · rintro ⟨a,model⟩
    have candidate : admits q (a q.2.1,a q.2.2) := ⟨a,model,rfl,rfl⟩
    have ne := opposite a model
    cases x : a q.2.1 <;> cases y : a q.2.2
    · exact (ne (x.trans y.symm)).elim
    · exact .inl (by simpa only [x,y] using candidate)
    · exact .inr (by simpa only [x,y] using candidate)
    · exact (ne (x.trans y.symm)).elim

theorem guard_forces_opposite {q : Query} (cert : CenterContraction.hasGuard q = true)
    (a : Nat → Bool) (model : q.1.eval a = true) : a q.2.1 ≠ a q.2.2 :=
  fun same => CenterContraction.guard_excludes_equal (b := (a q.2.1,a q.2.2)) cert same ⟨a,model,rfl,rfl⟩

theorem compile_guarded (q : Query) (sep : q.2.1 ≠ q.2.2) (cert : CenterContraction.hasGuard q = true) :
    (compile q).Satisfiable ↔ q.1.Satisfiable :=
  compile_if_opposite q sep (guard_forces_opposite cert)

theorem agrees_with_strip {q : Query} {f : CNF Nat} (h : CenterContraction.strip q = some f) : compile q = f := by
  obtain ⟨ok,rfl⟩ := CenterContraction.strip_some.mp h
  have go (rs : CNF Nat) (valid : ∀ r ∈ rs,CenterContraction.accepted q.2 r = true) :
      rs.flatMap (output q.2 (TwinCenters.center q)) = rs.filter (fun r => !touches q.2 r) := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have rest := ih (fun c hc => valid c (List.mem_cons_of_mem _ hc))
      cases on : touches q.2 r
      · simp [on,rest,output]
      · have hits : hit q.2 (false,true) r = true ∧ hit q.2 (true,false) r = true := by
          simpa [CenterContraction.accepted,CenterContraction.dropped,on,Bool.and_eq_true] using valid r List.mem_cons_self
        simp [on,hits.1,hits.2,rest,output]
  exact go q.1 ok

def eligible (q : Query) : Bool := (q.2.1 != q.2.2) && CenterContraction.hasGuard q

theorem eligible_exact (q : Query) : eligible q = true ↔ q.2.1 ≠ q.2.2 ∧ CenterContraction.hasGuard q = true := by
  simp [eligible,Bool.and_eq_true]

def select (f : CNF Nat) : Option Pins := (candidates f).find? fun p => eligible (f,p)

def solve (f : CNF Nat) : Option Bool := (select f).bind fun p => Articulation.Contraction.Sweep.solve (compile (f,p))

theorem solve_exact {f : CNF Nat} {a : Bool} (h : solve f = some a) : a = true ↔ f.Satisfiable := by
  cases found : select f with
  | none => simp [solve,found] at h
  | some p =>
    have located : (candidates f).find? (fun r => eligible (f,r)) = some p := found
    have ok := List.find?_some located
    have selected := (eligible_exact (f,p)).mp ok
    exact (Articulation.Contraction.Sweep.solve_exact (by simpa [solve,found] using h)).trans
      (compile_guarded (f,p) selected.1 selected.2)

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector
