import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchors

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors

open Cslib.Logic.PL Cslib.Complexity
open Merge (Edges connected connected_exact)
open SignedSharing (Triple Source rowHolds)

abbrev State := Query × Edges

def colour (v : State) (x : Nat) : Option Bool :=
  if connected v.2 v.1.2.1 x then some true
  else if connected v.2 v.1.2.2 x then some false
  else none

theorem colour_sound {v : State} {b : Nat → Bool} {x : Nat} {c : Bool}
    (known : Respect v.2 b) (l : b v.1.2.1 = true) (r : b v.1.2.2 = false)
    (seen : colour v x = some c) : b x = c := by
  unfold colour at seen
  split at seen
  · rename_i route
    obtain rfl := Option.some.inj seen
    exact (path_equal known ((connected_exact ..).mp route)).symm.trans l
  · split at seen
    · rename_i route
      obtain rfl := Option.some.inj seen
      exact (path_equal known ((connected_exact ..).mp route)).symm.trans r
    · cases seen

def rowCNF (t : Triple) : CNF Nat :=
  [[(t.1,false),(t.2.1,true),(t.2.2,true)],[(t.1,true),(t.2.1,false),(t.2.2,false)]]

theorem rowCNF_exact (a : Nat → Bool) (t : Triple) :
    (rowCNF t).eval a = true ↔ rowHolds t a := by
  cases x : a t.1 <;> cases y : a t.2.1 <;> cases z : a t.2.2 <;>
    simp [rowCNF,rowHolds,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,z]

def clauseResidual (v : State) (r : Clause Nat) : CNF Nat :=
  if r.any (fun l => colour v l.1 == some l.2) then []
  else [r.filter (fun l => (colour v l.1).isNone)]

theorem clauseResidual_exact (v : State) (a : Nat → Bool) (known : Respect v.2 a)
    (l : a v.1.2.1 = true) (r : a v.1.2.2 = false) (c : Clause Nat) :
    (clauseResidual v c).eval a = true ↔ c.eval a = true := by
  unfold clauseResidual
  split
  · rename_i h
    obtain ⟨lit,member,accepted⟩ := List.any_eq_true.mp h
    constructor
    · intro _
      have yes : a lit.1 = lit.2 := colour_sound known l r (beq_iff_eq.mp accepted)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨lit,member,by simp [yes]⟩
    · intro _
      rfl
  · rename_i h
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
    rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨lit,member,ok⟩
      exact ⟨lit,(List.mem_filter.mp member).1,ok⟩
    · rintro ⟨⟨name,bit⟩,member,ok⟩
      refine ⟨(name,bit),List.mem_filter.mpr ⟨member,?_⟩,ok⟩
      cases pin : colour v name with
      | none => rfl
      | some fixed =>
        have value := colour_sound known l r pin
        have actual : a name = bit := by simpa [Literal.eval] using ok
        have clash : fixed = bit := value.symm.trans actual
        exact (h (List.any_eq_true.mpr ⟨(name,bit),member,by simp [pin,clash]⟩)).elim

def implied (v : State) (t : Triple) : Bool :=
  connected v.2 t.1 t.2.1 || connected v.2 t.1 t.2.2

theorem implied_sound {v : State} {t : Triple} {a : Nat → Bool} (known : Respect v.2 a)
    (test : implied v t = true) : rowHolds t a := by
  simp only [implied,Bool.or_eq_true,connected_exact] at test
  exact test.imp (path_equal known) (path_equal known)

def rowResidual (v : State) (t : Triple) : CNF Nat :=
  if implied v t then [] else (rowCNF t).flatMap (clauseResidual v)

private theorem flatMap_eval {α : Type} (xs : List α) (encode : α → CNF Nat) (a : Nat → Bool) :
    CNF.eval a (xs.flatMap encode) = true ↔ ∀ x ∈ xs,(encode x).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro all x hx c inside
    exact all c (List.mem_flatMap.mpr ⟨x,hx,inside⟩)
  · intro all c inside
    obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp inside
    exact all x hx c hc

theorem rowResidual_exact (v : State) (a : Nat → Bool) (known : Respect v.2 a)
    (l : a v.1.2.1 = true) (r : a v.1.2.2 = false) (t : Triple) :
    (rowResidual v t).eval a = true ↔ rowHolds t a := by
  unfold rowResidual
  split
  · rename_i h
    exact ⟨fun _ => implied_sound known h,fun _ => rfl⟩
  · rw [flatMap_eval,← rowCNF_exact a t,CNF.eval_eq_true_iff]
    exact forall_congr' (fun c => forall_congr' (fun _ => clauseResidual_exact v a known l r c))

def compile (v : State) : CNF Nat :=
  Merge.pinned v.2 [v.1.2.1] [v.1.2.2] ++ v.1.1.flatMap (rowResidual v)

theorem compile_exact (v : State) (a : Nat → Bool) :
    (compile v).eval a = true ↔
      Source v.1.1 a ∧ a v.1.2.1 = true ∧ a v.1.2.2 = false ∧ Respect v.2 a := by
  rw [compile,CNF.eval_append,Bool.and_eq_true,Merge.pinned_exact,flatMap_eval]
  simp only [List.mem_singleton,forall_eq]
  constructor
  · rintro ⟨⟨l,r,eq⟩,all⟩
    exact ⟨fun t hit => (rowResidual_exact v a eq l r t).mp (all t hit),l,r,eq⟩
  · rintro ⟨model,l,r,eq⟩
    exact ⟨⟨l,r,eq⟩,fun t hit => (rowResidual_exact v a eq l r t).mpr (model t hit)⟩

theorem compile_sat (q : Query) : (compile (q,saturated q)).Satisfiable ↔ Pinned q := by
  constructor
  · rintro ⟨b,valid⟩
    obtain ⟨source,l,r,_⟩ := (compile_exact ..).mp valid
    exact ⟨b,source,l,r⟩
  · rintro ⟨b,source,l,r⟩
    exact ⟨b,(compile_exact ..).mpr ⟨source,l,r,saturate_respects source l r⟩⟩

def narrow (f : CNF Nat) : Bool := f.all fun c => c.length ≤ 2

theorem narrow_exact {f : CNF Nat} : narrow f = true ↔ ∀ c ∈ f,c.length ≤ 2 := by
  simp only [narrow,List.all_eq_true,decide_eq_true_eq]

private theorem clauseResidual_short (v : State) {c : Clause Nat}
    (len : c.length = 3) {lit : Literal Nat} (found : lit ∈ c) (fixed : (colour v lit.1).isSome = true) :
    ∀ d ∈ clauseResidual v c,d.length ≤ 2 := by
  unfold clauseResidual
  split
  · intro d h
    exact (List.not_mem_nil h).elim
  · intro d h
    obtain rfl : d = c.filter (fun l => (colour v l.1).isNone) := List.mem_singleton.mp h
    have short : (c.filter (fun l => (colour v l.1).isNone)).length < c.length :=
      List.length_filter_lt_length_iff_exists.mpr
        ⟨lit,found,by cases eq : colour v lit.1 <;> simp_all⟩
    omega

theorem covered_narrow (v : State)
    (cover : ∀ t ∈ v.1.1,implied v t = true ∨ ∃ x ∈ Pivot.rowNames t,(colour v x).isSome = true) :
    narrow (compile v) = true := by
  apply narrow_exact.mpr
  intro d occurs
  rcases List.mem_append.mp occurs with graph | rows
  · exact Merge.pinned_rank _ _ _ d graph
  · obtain ⟨t,present,h⟩ := List.mem_flatMap.mp rows
    rcases cover t present with trivialRow | ⟨x,which,active⟩
    · simp only [rowResidual,trivialRow,ite_true,List.not_mem_nil] at h
    · unfold rowResidual at h
      split at h
      · exact (List.not_mem_nil h).elim
      · obtain ⟨c,clause,inside⟩ := List.mem_flatMap.mp h
        simp only [rowCNF,List.mem_cons,List.not_mem_nil,or_false] at clause
        simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at which
        rcases clause with rfl | rfl <;> rcases which with rfl | rfl | rfl
        · exact clauseResidual_short v rfl (lit := (t.1,false)) (by simp) active d inside
        · exact clauseResidual_short v rfl (lit := (t.2.1,true)) (by simp) active d inside
        · exact clauseResidual_short v rfl (lit := (t.2.2,true)) (by simp) active d inside
        · exact clauseResidual_short v rfl (lit := (t.1,true)) (by simp) active d inside
        · exact clauseResidual_short v rfl (lit := (t.2.1,false)) (by simp) active d inside
        · exact clauseResidual_short v rfl (lit := (t.2.2,false)) (by simp) active d inside

def decide (q : Query) : Option Bool :=
  let reach := saturated q
  if connected reach q.2.1 q.2.2 then some false
  else let formula := compile (q,reach)
       if narrow formula then some (TwoSAT.solve formula) else none

theorem decide_sound {q : Query} {answer : Bool} (hit : decide q = some answer) :
    answer = true ↔ Pinned q := by
  change (if connected (saturated q) q.2.1 q.2.2 then some false else
    if narrow (compile (q,saturated q)) then some (TwoSAT.solve (compile (q,saturated q))) else none) =
      some answer at hit
  split at hit
  · rename_i linked
    have none := connected_rejects linked
    cases hit
    simp [none]
  · split at hit
    · rename_i ready
      cases hit
      rw [TwoSAT.solve_eq_true_iff,and_iff_right (narrow_exact.mp ready),compile_sat]
    · cases hit

theorem decide_covers (q : Query)
    (cover : ∀ t ∈ q.1,implied (q,saturated q) t = true ∨
      ∃ x ∈ Pivot.rowNames t,(colour (q,saturated q) x).isSome = true) :
    ∃ b,decide q = some b := by
  have ready := covered_narrow (q,saturated q) cover
  by_cases linked : connected (saturated q) q.2.1 q.2.2 = true
  · exact ⟨false,by simp [decide,linked]⟩
  · exact ⟨TwoSAT.solve (compile (q,saturated q)),by simp [decide,linked,ready]⟩

def solve (q : Query) : Option Bool := (decide q).or (Ports.Bundle.solve q)

theorem solve_sound {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Pinned q := by
  cases h : decide q with
  | none => exact Ports.Bundle.solve_sound (by simpa [solve,h] using hit)
  | some t => exact decide_sound (by simpa [solve,h] using hit)

theorem solve_retains {q : Query} {b : Bool} (older : Ports.Bundle.solve q = some b) : solve q = some b := by
  cases h : decide q with
  | none => simpa [solve,h] using older
  | some t =>
    have same := Bool.eq_iff_iff.mpr ((decide_sound h).trans (Ports.Bundle.solve_sound older).symm)
    simp [solve,h,same]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors
