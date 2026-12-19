import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchors

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 2300000

/-- A failing cell can forbid a whole row or column when its neighbor fails too. -/
def forbidCell (d : Move) (sign : Bool) (p : Bool × Bool) : Rows :=
  if readBit d.2 p.1 p.2 == sign then []
  else if readBit d.2 p.1 (!p.2) != sign then [[(d.1.2.1,!p.1)]]
  else if readBit d.2 (!p.1) p.2 != sign then [[(d.1.2.2,!p.2)]]
  else [[(d.1.2.1,!p.1),(d.1.2.2,!p.2)]]

def guards (d : Move) (sign : Bool) : Rows := cells.flatMap (forbidCell d sign)

private theorem eq_or_flip (a b : Bool) : a = b ∨ a = !b := by cases a <;> cases b <;> decide

private theorem cell_allows {d : Move} {sign : Bool} {a : Nat → Bool}
    (yes : chooseValue d a = sign) (p : Bool × Bool) : (forbidCell d sign p).eval a = true := by
  obtain ⟨x,z⟩ := p
  unfold forbidCell
  dsimp only []
  split
  · rfl
  · next no =>
    have missed : readBit d.2 x z ≠ sign := fun eq => no (beq_iff_eq.mpr eq)
    split
    · next other =>
      have diff : a d.1.2.1 ≠ x := by
        intro eq
        rcases eq_or_flip (a d.1.2.2) z with same | flip
        · exact missed (by simpa [chooseValue,eq,same] using yes)
        · have hit : readBit d.2 x (!z) = sign := by simpa [chooseValue,eq,flip] using yes
          exact (bne_iff_ne.mp other) hit
      have lit : a d.1.2.1 = !x := (eq_or_flip _ _).resolve_left diff
      simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,lit]
    · split
      · next other =>
        have diff : a d.1.2.2 ≠ z := by
          intro eq
          rcases eq_or_flip (a d.1.2.1) x with same | flip
          · exact missed (by simpa [chooseValue,eq,same] using yes)
          · have hit : readBit d.2 (!x) z = sign := by simpa [chooseValue,eq,flip] using yes
            exact (bne_iff_ne.mp other) hit
        have lit : a d.1.2.2 = !z := (eq_or_flip _ _).resolve_left diff
        simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,lit]
      · rcases eq_or_flip (a d.1.2.1) x with hx | hx
        · rcases eq_or_flip (a d.1.2.2) z with hz | hz
          · exact (missed (by simpa [chooseValue,hx,hz] using yes)).elim
          · simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,hz]
        · simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,hx]

theorem guards_exact (d : Move) (sign : Bool) (a : Nat → Bool) :
    (guards d sign).eval a = true ↔ chooseValue d a = sign := by
  constructor
  · intro every
    by_contra no
    let p := (a d.1.2.1,a d.1.2.2)
    have member : p ∈ cells := by dsimp [p]; cases a d.1.2.1 <;> cases a d.1.2.2 <;> decide +kernel
    have passes : (forbidCell d sign p).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr
        (fun r hr => (CNF.eval_eq_true_iff ..).mp every r (List.mem_flatMap.mpr ⟨p,member,hr⟩))
    have first : (readBit d.2 p.1 p.2 == sign) = false := by
      apply beq_eq_false_iff_ne.mpr
      exact no
    unfold forbidCell at passes
    simp only [first,Bool.false_eq_true,ite_false] at passes
    split at passes
    · simp [p,CNF.eval_cons,Clause.eval_cons,Literal.eval] at passes
    · split at passes <;> simp [p,CNF.eval_cons,Clause.eval_cons,Literal.eval] at passes
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp used
    exact (CNF.eval_eq_true_iff ..).mp (cell_allows yes p) r hp

def mergeRow (r h : Clause') : Clause' := Canonical.canonical (r ++ h)

def withGuards (d : Move) (sign : Bool) (r : Clause') : Rows :=
  ((guards d sign).map (mergeRow r)).filter fun c => !SignedPropagationSubstitution.tautology c

def emitRow (d : Move) (r : Clause') : Rows :=
  if r.contains (d.1.1,false) then
    if r.contains (d.1.1,true) then [] else withGuards d false (tail r d.1.1)
  else if r.contains (d.1.1,true) then withGuards d true (tail r d.1.1)
  else [r]

def fitsWidth (f : Rows) (d : Move) : Bool :=
  f.all fun r => (emitRow d r).all (fun t => decide (t.length ≤ 3))

def rewrite (f : Rows) (d : Move) : Rows := (f.flatMap (emitRow d)).dedup

private theorem merge_eval (r h : Clause') (a : Nat → Bool) :
    (mergeRow r h).eval a = true ↔ r.eval a = true ∨ h.eval a = true := by
  simp only [mergeRow,Clause.eval_eq_true_iff,Canonical.mem_canonical,List.mem_append]
  constructor
  · rintro ⟨l,inside,on⟩
    exact inside.elim (fun hr => .inl ⟨l,hr,on⟩) (fun hr => .inr ⟨l,hr,on⟩)
  · rintro (⟨l,inside,on⟩ | ⟨l,inside,on⟩)
    · exact ⟨l,.inl inside,on⟩
    · exact ⟨l,.inr inside,on⟩

private theorem withGuards_eval (d : Move) (sign : Bool) (r : Clause') (a : Nat → Bool) :
    (withGuards d sign r).eval a = true ↔ r.eval a = true ∨ chooseValue d a = sign := by
  rw [← guards_exact]
  constructor
  · intro formula
    by_cases tailYes : r.eval a = true
    · exact .inl tailYes
    · apply Or.inr
      apply (CNF.eval_eq_true_iff ..).mpr
      intro h used
      have localYes : (mergeRow r h).eval a = true := by
        cases key : SignedPropagationSubstitution.tautology (mergeRow r h)
        · exact (CNF.eval_eq_true_iff ..).mp formula _
            (List.mem_filter.mpr ⟨List.mem_map_of_mem used,by simp [key]⟩)
        · exact SignedPropagationSubstitution.tautology_true _ a key
      exact ((merge_eval r h a).mp localYes).resolve_left tailYes
  · intro possible
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨h,hr,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    exact (merge_eval r h a).mpr (possible.imp id (fun frame => (CNF.eval_eq_true_iff ..).mp frame h hr))

theorem emitRow_eval (d : Move) (r : Clause') (a : Nat → Bool) :
    (emitRow d r).eval a = true ↔ r.eval (restore d a) = true := by
  rw [restore,row_after_update]
  by_cases no : (d.1.1,false) ∈ r <;> by_cases yes : (d.1.1,true) ∈ r
  · cases chooseValue d a <;> simp [emitRow,no,yes]
  · rw [show emitRow d r = withGuards d false (tail r d.1.1) by simp [emitRow,no,yes],withGuards_eval]
    cases chooseValue d a <;> simp [no,yes]
  · rw [show emitRow d r = withGuards d true (tail r d.1.1) by simp [emitRow,no,yes],withGuards_eval]
    cases chooseValue d a <;> simp [no,yes]
  · simp only [emitRow,List.contains_iff_mem,no,yes,ite_false,CNF.eval_cons,CNF.eval_nil,Bool.and_true]
    have avoid (l : Literal Nat) (used : l ∈ r) : l.1 ≠ d.1.1 := by
      obtain ⟨v,b⟩ := l
      intro eq
      change v = d.1.1 at eq
      subst v
      cases b
      · exact no used
      · exact yes used
    have outside : (tail r d.1.1).eval a = true ↔ r.eval a = true := by
      simp only [Clause.eval_eq_true_iff,tail_mem]
      exact ⟨fun ⟨l,h,v⟩ => ⟨l,h.1,v⟩,fun ⟨l,h,v⟩ => ⟨l,⟨h,avoid l h⟩,v⟩⟩
    rw [outside]
    cases chooseValue d a <;> simp [no,yes]

theorem rewrite_eval (f : Rows) (d : Move) (a : Nat → Bool) :
    (rewrite f d).eval a = true ↔ f.eval (restore d a) = true := by
  simp only [rewrite,CNF.eval_eq_true_iff,List.mem_dedup,List.mem_flatMap]
  constructor
  · intro yes r hr
    apply (emitRow_eval d r a).mp
    exact (CNF.eval_eq_true_iff ..).mpr (fun c hc => yes c ⟨r,hr,hc⟩)
  · rintro original c ⟨r,hr,hc⟩
    exact (CNF.eval_eq_true_iff ..).mp ((emitRow_eval d r a).mpr (original r hr)) c hc

theorem rewrite_projects {f : Rows} {d : Move}
    (x : d.1.2.1 ≠ d.1.1) (z : d.1.2.2 ≠ d.1.1) (safe : Safe f d) (a : Nat → Bool) :
    (rewrite f d).eval a = true ↔ ∃ b,f.eval (Function.update a d.1.1 b) = true := by
  constructor
  · intro yes
    exact ⟨chooseValue d a,(rewrite_eval f d a).mp yes⟩
  · rintro ⟨b,model⟩
    have checked := safe _ model
    have same : restore d (Function.update a d.1.1 b) = restore d a := by
      unfold restore chooseValue
      rw [Function.update_of_ne x,Function.update_of_ne z,Function.update_idem]
    exact (rewrite_eval f d a).mpr (by rwa [same] at checked)

private theorem guard_names {d : Move} {sign : Bool} {r : Clause'} (used : r ∈ guards d sign)
    {l : Literal Nat} (hl : l ∈ r) : l.1 = d.1.2.1 ∨ l.1 = d.1.2.2 := by
  obtain ⟨p,_,inside⟩ := List.mem_flatMap.mp used
  unfold forbidCell at inside
  split at inside
  · simp at inside
  · split at inside
    · obtain rfl := List.mem_singleton.mp inside
      obtain rfl := List.mem_singleton.mp hl
      exact .inl rfl
    · split at inside
      · obtain rfl := List.mem_singleton.mp inside
        obtain rfl := List.mem_singleton.mp hl
        exact .inr rfl
      · obtain rfl := List.mem_singleton.mp inside
        rcases List.mem_cons.mp hl with rfl | other
        · exact .inl rfl
        · obtain rfl := List.mem_singleton.mp other
          exact .inr rfl

private theorem emit_uses {d : Move} {r c : Clause'} (used : c ∈ emitRow d r) {l : Literal Nat} (hl : l ∈ c) :
    l.1 ≠ d.1.1 ∨ l.1 = d.1.2.1 ∨ l.1 = d.1.2.2 := by
  have guarded (b : Bool) (h : c ∈ withGuards d b (tail r d.1.1)) :
      l.1 ≠ d.1.1 ∨ l.1 = d.1.2.1 ∨ l.1 = d.1.2.2 := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    have parts : l ∈ tail r d.1.1 ++ q := Canonical.mem_canonical.mp hl
    exact (List.mem_append.mp parts).elim (fun old => .inl (tail_mem.mp old).2)
      (fun added => .inr (guard_names hq added))
  unfold emitRow at used
  split at used
  · split at used
    · simp at used
    · exact guarded false used
  · next neg =>
    split at used
    · exact guarded true used
    · next pos =>
      obtain rfl := List.mem_singleton.mp used
      apply Or.inl
      obtain ⟨v,b⟩ := l
      intro hv
      change v = d.1.1 at hv
      subst v
      cases b
      · exact neg (List.contains_iff_mem.mpr hl)
      · exact pos (List.contains_iff_mem.mpr hl)

theorem rewrite_removes {f : Rows} {d : Move} (x : d.1.2.1 ≠ d.1.1) (z : d.1.2.2 ≠ d.1.1) :
    d.1.1 ∉ (rewrite f d).vars := by
  intro used
  obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨q,_,part⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  rcases emit_uses part lit with away | hx | hz
  · exact away rfl
  · exact x hx.symm
  · exact z hz.symm

theorem width_exact (f : Rows) (d : Move) : fitsWidth f d = true ↔
    ∀ r ∈ rewrite f d,r.length ≤ 3 := by
  simp only [fitsWidth,List.all_eq_true,decide_eq_true_eq,rewrite,List.mem_dedup,List.mem_flatMap]
  exact ⟨fun h r ⟨c,used,clause⟩ => h c used r clause,fun h c used r clause => h r ⟨c,used,clause⟩⟩

#print axioms guards_exact
#print axioms rewrite_eval
#print axioms rewrite_projects
#print axioms rewrite_removes
#print axioms width_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors
