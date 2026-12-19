import AffineConditionalSyndromeSharedPivot

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedPivot

open Cslib.Logic.PL Cslib.Complexity
open SharedChoice (Groups Group row independent panel panel_exact countercheck)
open SharedTernary (anchors alt on block group initial privateName field challenge)

private def ShortModel (gs : Groups) (a : Nat → Bool) : Prop :=
  ∀ g ∈ gs, (g.1++g.2).length ≤ 2 → (g.1++g.2).eval a = true

private theorem shortModel {gs : Groups} {a : Nat → Bool}
    (ok : (binaryPart (independent gs)).eval a = true) : ShortModel gs a := by
  intro g hg two
  exact (CNF.eval_eq_true_iff ..).mp ok _ (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨g,hg,rfl⟩,decide_eq_true two⟩)

private theorem flags {base : Nat} {a : Nat → Bool} (ok : ShortModel (anchors base) a) :
    a base = true ∧ a (base+3) = false ∧ (a (alt base) = false ∨ a (on base) = false) := by
  have y := ok ([(base,true)],[(base,true)]) (by simp [anchors]) (by simp)
  have d := ok ([(base+3,false)],[(base+3,false)]) (by simp [anchors]) (by simp)
  have exclus := ok ([(alt base,false)],[(on base,false)]) (by simp [anchors]) (by simp)
  simp [Clause.eval_cons,Literal.eval,Bool.or_eq_true] at y d exclus
  exact ⟨y,d,exclus⟩

private theorem local_flags {s w u : Nat} {first : Literal Nat} {tail : Clause Nat} {a : Nat → Bool}
    (ok : ShortModel (block s w u first tail) a) :
    (a u = false ∨ a s = false) ∧ (a w = false ∨ a u = true) := by
  have left := ok ([(u,false)],[(s,false)]) (by simp [block]) (by simp)
  have right := ok ([(w,false)],[(u,true)]) (by simp [block]) (by simp)
  simp [Clause.eval_cons,Literal.eval,Bool.or_eq_true] at left right
  exact ⟨left,right⟩

private theorem block_passes_left {s w u : Nat} {first : Literal Nat} {tail : Clause Nat} {a : Nat → Bool}
    (sOn : a s = true) (wOff : a w = false) (ok : ShortModel (block s w u first tail) a) :
    ∀ g ∈ block s w u first tail, (row g false).eval a = true := by
  have uOff := (local_flags ok).1.resolve_right (by simp [sOn])
  simp [block,row,Clause.eval_cons,Literal.eval,sOn,wOff,uOff]

private theorem block_passes_right {s w u : Nat} {first : Literal Nat} {tail : Clause Nat} {a : Nat → Bool}
    (sOff : a s = false) (wOn : a w = true) (ok : ShortModel (block s w u first tail) a)
    (tailOK : tail.eval a = true) : ∀ g ∈ block s w u first tail, (row g true).eval a = true := by
  have uOn := (local_flags ok).2.resolve_left (by simp [wOn])
  simp [block,row,Clause.eval_cons,Literal.eval,sOff,uOn,tailOK]

private theorem group_passes {base : Nat} {p : Clause Nat × Nat} {a : Nat → Bool} {mode : Bool}
    (ok : ShortModel (group base p) a)
    (caseMode : if mode then a (on base) = false ∧ a (alt base) = true else
      a (on base) = true ∧ a (alt base) = false) :
    ∀ g ∈ group base p, (row g mode).eval a = true := by
  unfold group at ok ⊢
  intro g used
  have useFirst : ShortModel (block (on base) (alt base) (privateName base p.2 1) (field base p.1 0)
      [(alt base,true),(privateName base p.2 0,true)]) a :=
    fun c seen => ok c (List.mem_append_left _ (List.mem_append_left _ seen))
  have useSecond : ShortModel (block (on base) (alt base) (privateName base p.2 2) (field base p.1 1)
      [(privateName base p.2 0,false),field base p.1 2]) a :=
    fun c seen => ok c (List.mem_append_left _ (List.mem_append_right _ seen))
  have lastRow := ok ([(alt base,false)],[(privateName base p.2 0,false)]) (by simp) (by simp)
  have last := List.mem_append.mp used
  cases mode
  · obtain ⟨s,w⟩ := caseMode
    rcases last with before | final
    · rcases List.mem_append.mp before with one | two
      · exact block_passes_left s w useFirst g one
      · exact block_passes_left s w useSecond g two
    · have same := List.mem_singleton.mp final
      subst g
      simp [row,Clause.eval_cons,Literal.eval,w]
  · obtain ⟨s,w⟩ := caseMode
    have code : a (privateName base p.2 0) = false := by
      simpa [Clause.eval_cons,Literal.eval,w] using lastRow
    rcases last with before | final
    · rcases List.mem_append.mp before with one | two
      · exact block_passes_right s w useFirst (by simp [Clause.eval_cons,Literal.eval,w]) g one
      · exact block_passes_right s w useSecond (by simp [Clause.eval_cons,Literal.eval,code]) g two
    · have same := List.mem_singleton.mp final
      subst g
      simp [row,Clause.eval_cons,Literal.eval,code]

private def control (base : Nat) (mode : Bool) : Clause Nat :=
  [(if mode then alt base else on base,true)]

private theorem control_mem (f : CNF Nat) (mode : Bool) :
    control (initial f) mode ∈ panel (challenge f) mode := by
  cases mode
  · exact List.mem_map.mpr ⟨([(on (initial f),true)],[(initial f,true)]),
      List.mem_append_left _ (by simp [anchors]),rfl⟩
  · exact List.mem_map.mpr ⟨([(initial f,true)],[(alt (initial f),true)]),
      List.mem_append_left _ (by simp [anchors]),rfl⟩

private theorem opposite_panels {f : CNF Nat} {a : Nat → Bool}
    (left : (panel (challenge f) false).eval a = true)
    (right : (panel (challenge f) true).eval a = true) : False := by
  have memRight : [(on (initial f),false)] ∈ panel (challenge f) true :=
    List.mem_map.mpr ⟨([(alt (initial f),false)],[(on (initial f),false)]),
      List.mem_append_left _ (by simp [anchors]),rfl⟩
  have pos := (CNF.eval_eq_true_iff ..).mp left _ (control_mem f false)
  have neg := (CNF.eval_eq_true_iff ..).mp right _ memRight
  simp [control,Clause.eval_cons,Literal.eval] at pos neg
  exact Bool.false_ne_true (neg.symm.trans pos)

theorem certifies_control (f : CNF Nat) (mode : Bool) :
    witnesses (binaryPart (independent (challenge f))) (panel (challenge f) mode)
      (control (initial f) mode) = true := by
  apply (witnesses_exact (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2) _).mpr
  intro a yes active
  let base := initial f
  have short := shortModel yes
  obtain ⟨y,d,exclusive⟩ := flags (fun g hg => short g (List.mem_append_left _ hg))
  have current : if mode then a (on base) = false ∧ a (alt base) = true else
      a (on base) = true ∧ a (alt base) = false := by
    cases mode
    · have s : a (on base) = true := by simpa [control,Clause.eval_cons,Literal.eval] using active
      exact ⟨s,exclusive.resolve_right (fun off => Bool.false_ne_true (off.symm.trans s))⟩
    · have w : a (alt base) = true := by simpa [control,Clause.eval_cons,Literal.eval] using active
      exact ⟨exclusive.resolve_left (fun off => Bool.false_ne_true (off.symm.trans w)),w⟩
  apply (panel_exact ..).mpr
  intro g hg
  rcases List.mem_append.mp hg with inAnchors | inBody
  · cases mode
    · obtain ⟨s,w⟩ := current
      simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at inAnchors
      rcases inAnchors with rfl | rfl | rfl | rfl | rfl <;>
        simp [row,Clause.eval_cons,Literal.eval,y,d,s,w,base]
    · obtain ⟨s,w⟩ := current
      simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at inAnchors
      rcases inAnchors with rfl | rfl | rfl | rfl | rfl <;>
        simp [row,Clause.eval_cons,Literal.eval,y,d,s,w,base]
  · obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp inBody
    have localModel : ShortModel (group base p) a := fun r hr =>
      short r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,hr⟩))
    exact group_passes localModel current g used

private theorem anchors_not_controls (f : CNF Nat) (mode : Bool) :
    let base := initial f
    let test := witnesses (binaryPart (independent (challenge f))) (panel (challenge f) mode)
    test [(base,true)] = false ∧ test [(base+3,false)] = false := by
  obtain ⟨a,other⟩ := SharedTernary.both_live f (!mode)
  have both : ¬ (panel (challenge f) mode).eval a = true := by
    intro same
    cases mode
    · exact opposite_panels same other
    · exact opposite_panels other same
  have independentOK := SharedChoice.shared_sound ⟨!mode,other⟩
  have short : (binaryPart (independent (challenge f))).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp independentOK c (List.mem_filter.mp hc).1
  obtain ⟨y,d,_⟩ := flags (fun g hg => shortModel short g (List.mem_append_left _ hg))
  have unsuitable (p : Clause Nat) (holds : p.eval a = true) :
      witnesses (binaryPart (independent (challenge f))) (panel (challenge f) mode) p = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact both ((witnesses_exact (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2) p).mp yes a short holds)
  exact ⟨unsuitable _ (by simp [Clause.eval_cons,Literal.eval,y]),
    unsuitable _ (by simp [Clause.eval_cons,Literal.eval,d])⟩

theorem part_selects_control (f : CNF Nat) (mode : Bool) :
    part (challenge f) mode = [control (initial f) mode] := by
  let base := initial f
  let test := witnesses (binaryPart (independent (challenge f))) (panel (challenge f) mode)
  obtain ⟨y,d⟩ := anchors_not_controls f mode
  have yes := certifies_control f mode
  change (match (panel (challenge f) mode).find? test with
    | none => panel (challenge f) mode
    | some p => [p]) = _
  cases mode
  · have firstRows : panel (challenge f) false = [(base,true)] :: [(base+3,false)] ::
        [(on base,true)] :: [(base,true)] :: [(alt base,false)] ::
        (f.zipIdx.flatMap (group base)).map (fun g => row g false) := rfl
    have yes : test [(on base,true)] = true := yes
    have y : test [(base,true)] = false := y
    have d : test [(base+3,false)] = false := d
    simp [firstRows,y,d,yes,control]
    rfl
  · have firstRows : panel (challenge f) true = [(base,true)] :: [(base+3,false)] ::
        [(base,true)] :: [(alt base,true)] :: [(on base,false)] ::
        (f.zipIdx.flatMap (group base)).map (fun g => row g true) := rfl
    have yes : test [(alt base,true)] = true := yes
    have y : test [(base,true)] = false := y
    have d : test [(base+3,false)] = false := d
    simp [firstRows,y,d,yes,control]
    rfl

theorem challenge_one_query (f : CNF Nat) : (pool (challenge f)).length = 1 := by
  simp [pool_length,part_selects_control]

def uniqueQuery (f : CNF Nat) : CNF Nat := (pool (challenge f)).headD []

theorem uniqueQuery_switches (f : CNF Nat) :
    uniqueQuery f = countercheck (independent (challenge f))
      [(on (initial f),true)] [(alt (initial f),true)] := by
  simp [uniqueQuery,pool,part_selects_control,control]

theorem challenge_pool (f : CNF Nat) : pool (challenge f) = [uniqueQuery f] := by
  have one := challenge_one_query f
  cases got : pool (challenge f) with
  | nil => simp [got] at one
  | cons c rest =>
    have nil : rest = [] := by
      apply List.length_eq_zero_iff.mp
      have lengthEq := congrArg List.length got
      rw [challenge_one_query] at lengthEq
      simp only [List.length_cons] at lengthEq
      omega
    simp [uniqueQuery,got,nil]

theorem challenge_query_exact {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 3) :
    (uniqueQuery f).Satisfiable ↔ f.Satisfiable := by
  rw [← SharedTernary.unsafe_iff_sat width,pool_exact,challenge_pool]
  simp

theorem challenge_query_ThreeSAT {f : CNF Nat} (width : ∀ c ∈ f, c.length ≤ 3) :
    uniqueQuery f ∈ ThreeSAT ↔ f.Satisfiable := by
  have belongs : uniqueQuery f ∈ pool (challenge f) := by rw [challenge_pool]; simp
  have small := pool_width (SharedTernary.baseline_width f) belongs
  exact (and_iff_right small).trans (challenge_query_exact width)

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedPivot
