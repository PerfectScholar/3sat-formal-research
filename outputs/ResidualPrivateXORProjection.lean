import ResidualAffineUnitPropagation
import ResidualPairProjection
import GuardedAffineResearch

/-! Eliminate a private odd XOR triple whose selected bits activate conjunctions of literals. -/
namespace CanonicalResidual.PhaseJoin.PrivateXORProjection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineDenialFusion (Query)

abbrev Triple := Nat × Nat × Nat
abbrev Loads := Clause Nat × Clause Nat × Clause Nat

def names (t : Triple) : List Nat := [t.1,t.2.1,t.2.2]

def row (t : Triple) : Eqn := ⟨names t,true⟩

def unitCNF (ls : Clause Nat) : CNF Nat := ls.map fun l => [l]

def factor (loads : Loads) (a : Assignment) : Bool :=
  loads.1.all (Literal.eval a) || loads.2.1.all (Literal.eval a) || loads.2.2.all (Literal.eval a)

def expand (loads : Loads) : CNF Nat :=
  PairProjection.disjoin (PairProjection.disjoin (unitCNF loads.1) (unitCNF loads.2.1)) (unitCNF loads.2.2)

private theorem units_eval (ls : Clause Nat) (a : Assignment) : (unitCNF ls).eval a = true ↔
    ∀ l ∈ ls, Literal.eval a l = true := by
  simp [unitCNF,CNF.eval_map_eq_true_iff,Clause.eval_cons]

theorem expand_eval (loads : Loads) (a : Assignment) : (expand loads).eval a = factor loads a := by
  apply Bool.eq_iff_iff.mpr
  simp only [expand,PairProjection.disjoin_eval,units_eval,factor,Bool.or_eq_true,List.all_eq_true]

theorem expand_count (loads : Loads) :
    (expand loads).length = loads.1.length * loads.2.1.length * loads.2.2.length := by
  simp only [expand,PairProjection.disjoin_length,unitCNF,List.length_map]

def exterior (p : Triple × CNF Nat) : CNF Nat := p.2.filter fun c => !(c.any fun l => (names p.1).contains l.1)

def matchSide (p : List Nat × Nat) (first other : Literal Nat) : Bool :=
  decide (first = (p.2,false)) && !(p.1.contains other.1)

def offered (p : (List Nat × Nat) × Clause Nat) : Clause Nat :=
  let first := p.2.headD (0,false)
  let other := p.2.getD 1 (0,false)
  if decide (p.2.length = 2) then
    if matchSide p.1 first other then [other]
    else if matchSide p.1 other first then [first] else []
  else []

private theorem offered_mem {hs : List Nat} {v : Nat} (hv : v ∈ hs) {c : Clause Nat} {l : Literal Nat} :
    l ∈ offered ((hs,v),c) ↔ l.1 ∉ hs ∧ (c = [(v,false),l] ∨ c = [l,(v,false)]) := by
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
  · simp [offered]
  · simp [offered]
  · by_cases left : x = (v,false) ∧ y.1 ∉ hs
    · cases l with
      | mk z b => simp [offered,matchSide,left,List.cons.injEq]; aesop
    · by_cases right : y = (v,false) ∧ x.1 ∉ hs
      · simp [offered,matchSide,right,List.cons.injEq]; aesop
      · simp [offered,matchSide,left,right,List.cons.injEq]; aesop
  · simp [offered]

def load (p : (List Nat × Nat) × CNF Nat) : Clause Nat := p.2.flatMap fun c => offered (p.1,c)

def loads (p : Triple × CNF Nat) : Loads :=
  (load ((names p.1,p.1.1),p.2),load ((names p.1,p.1.2.1),p.2),load ((names p.1,p.1.2.2),p.2))

def touches (p : Triple × Clause Nat) : Bool := p.2.any fun l => (names p.1).contains l.1

def legal (p : Triple × Clause Nat) : Bool :=
  (!touches p) || (names p.1).any fun v => !(offered ((names p.1,v),p.2)).isEmpty

private theorem touches_false {t : Triple} {c : Clause Nat} : touches (t,c) = false ↔ ∀ l ∈ c, l.1 ∉ names t := by
  have detect : touches (t,c) = true ↔ ∃ l ∈ c, l.1 ∈ names t := by
    change (c.any fun l => (names t).contains l.1) = true ↔ _
    simp only [List.any_eq_true,List.contains_iff_mem]
  rw [Bool.eq_false_iff]
  refine (not_congr detect).trans ?_
  exact ⟨fun no l hc hm => no ⟨l,hc,hm⟩,fun no ⟨l,hc,hm⟩ => no l hc hm⟩

private theorem clauses_eval {t : Triple} {f : CNF Nat} (valid : ∀ c ∈ f, legal (t,c) = true) (a : Assignment) :
    f.eval a = true ↔ (exterior (t,f)).eval a = true ∧
      ∀ v ∈ names t, a v = true → ∀ l ∈ load ((names t,v),f), Literal.eval a l = true := by
  constructor
  · intro all
    have h := (CNF.eval_eq_true_iff ..).mp all
    refine ⟨(CNF.eval_eq_true_iff ..).mpr fun c cm => h c (List.mem_filter.mp cm).1,?_⟩
    intro v hv on l hl
    obtain ⟨c,hc,part⟩ := List.mem_flatMap.mp hl
    rcases ((offered_mem hv).mp part).2 with eq | eq
    · simpa [eq,Clause.eval_cons,Literal.eval,on] using h c hc
    · simpa [eq,Clause.eval_cons,Literal.eval,on] using h c hc
  · rintro ⟨frame,enabled⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    have pass := Bool.or_eq_true_iff.mp (valid c hc)
    rcases pass with untouched | found
    · exact (CNF.eval_eq_true_iff ..).mp frame c (List.mem_filter.mpr ⟨hc,untouched⟩)
    · obtain ⟨v,hv,has⟩ := List.any_eq_true.mp found
      have nonempty : offered ((names t,v),c) ≠ [] := by
        intro nil
        simp [nil] at has
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonempty
      have part : l ∈ load ((names t,v),f) := List.mem_flatMap.mpr ⟨c,hc,hl⟩
      have implies : a v = true → l.eval a = true := fun on => enabled v hv on l part
      rcases ((offered_mem hv).mp hl).2 with eq | eq <;>
        cases on : a v <;> simp [eq,Clause.eval_cons,Literal.eval,on] at implies ⊢ <;> exact implies

def Agrees (t : Triple) (a b : Assignment) : Prop := ∀ v ∉ names t, a v = b v

private theorem load_agrees {t : Triple} {f : CNF Nat} {a b : Assignment} (agrees : Agrees t a b)
    {v : Nat} (hv : v ∈ names t) : (load ((names t,v),f)).all (Literal.eval a) =
      (load ((names t,v),f)).all (Literal.eval b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have same (l : Literal Nat) (hl : l ∈ load ((names t,v),f)) : l.eval a = l.eval b := by
    obtain ⟨c,_,seen⟩ := List.mem_flatMap.mp hl
    have free := ((offered_mem hv).mp seen).1
    simp [Literal.eval,agrees l.1 free]
  exact ⟨fun h l hl => (same l hl).symm.trans (h l hl),fun h l hl => (same l hl).trans (h l hl)⟩

private theorem exterior_agrees {t : Triple} {f : CNF Nat} {a b : Assignment} (agrees : Agrees t a b) :
    (exterior (t,f)).eval a = (exterior (t,f)).eval b := by
  apply CNF.eval_congr
  intro v seen
  obtain ⟨c,hc,s,hl⟩ := CNF.mem_vars.mp seen
  have notTouch : (!touches (t,c)) = true := (List.mem_filter.mp hc).2
  rw [Bool.not_eq_true'] at notTouch
  exact agrees v ((touches_false.mp notTouch) (v,s) hl)

private theorem board_agrees {t : Triple} {F : Equations} {a b : Assignment} (agrees : Agrees t a b)
    (separate : ∀ e ∈ F, ∀ v ∈ e.vars, v ∉ names t) : F.Holds a ↔ F.Holds b := by
  unfold AffineSystem.Holds
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  unfold AffineEquation.Holds
  rw [List.map_congr_left (g := b) (fun v hv => agrees v (separate e he v hv))]

private theorem row_eval (t : Triple) (a : Assignment) : (row t).Holds a ↔
    ((a t.1 ^^ a t.2.1) ^^ a t.2.2) = true := by
  simp [row,names,AffineEquation.Holds,Bool.add_eq_xor]

theorem projection_exact (t : Triple) (F : Equations) (f : CNF Nat) (a : Assignment)
    (distinct : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (separate : ∀ e ∈ F, ∀ v ∈ e.vars, v ∉ names t) (valid : ∀ c ∈ f, legal (t,c) = true) :
    (∃ b : Assignment, Agrees t a b ∧ AffineUnitPropagation.Holds (row t :: F,f) b) ↔
      F.Holds a ∧ (exterior (t,f)).eval a = true ∧ factor (loads (t,f)) a = true := by
  have h0 : t.1 ∈ names t := by simp [names]
  have h1 : t.2.1 ∈ names t := by simp [names]
  have h2 : t.2.2 ∈ names t := by simp [names]
  constructor
  · rintro ⟨b,agree,board,formula⟩
    have tail : F.Holds b := fun e he => board e (List.mem_cons_of_mem _ he)
    obtain ⟨outside,each⟩ := (clauses_eval valid b).mp formula
    refine ⟨(board_agrees agree separate).mpr tail,(exterior_agrees agree).trans outside,?_⟩
    have use (v : Nat) (hv : v ∈ names t) (on : b v = true) :
        (load ((names t,v),f)).all (Literal.eval a) = true :=
      (load_agrees agree hv).trans (List.all_eq_true.mpr (each v hv on))
    have odd := (row_eval t b).mp (board _ List.mem_cons_self)
    apply Bool.or_eq_true_iff.mpr
    cases x : b t.1
    · cases y : b t.2.1
      · exact Or.inr (use _ h2 (by simpa [x,y] using odd))
      · exact Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (use _ h1 y)))
    · exact Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (use _ h0 x)))
  · rintro ⟨board,frame,choice⟩
    let ls := loads (t,f)
    let x := ls.1.all (Literal.eval a)
    let y := ls.2.1.all (Literal.eval a)
    let z := ls.2.2.all (Literal.eval a)
    let sel := Research.select x y z
    have good : Research.SelectorConstraints x y z sel.1 sel.2.1 sel.2.2 :=
      Research.selectCorrect x y z (by simpa only [factor,Bool.or_eq_true,or_assoc] using choice)
    let b : Assignment := fun v => if v = t.1 then sel.1 else if v = t.2.1 then sel.2.1 else if v = t.2.2 then sel.2.2 else a v
    have agree : Agrees t a b := by
      intro v notHere
      have no : v ≠ t.1 ∧ v ≠ t.2.1 ∧ v ≠ t.2.2 := by simpa [names,not_or] using notHere
      simp [b,no.1,no.2.1,no.2.2]
    have hit0 : b t.1 = sel.1 := by simp [b]
    have hit1 : b t.2.1 = sel.2.1 := by simp [b,Ne.symm distinct.1]
    have hit2 : b t.2.2 = sel.2.2 := by simp [b,Ne.symm distinct.2.1,Ne.symm distinct.2.2]
    refine ⟨b,agree,?_,(clauses_eval valid b).mpr ⟨(exterior_agrees agree).symm.trans frame,?_⟩⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | tail
      · apply (row_eval t b).mpr
        simpa only [hit0,hit1,hit2] using good.1
      · exact (board_agrees agree separate).mp board e tail
    · intro v hv on
      have now : (load ((names t,v),f)).all (Literal.eval a) = true := by
        simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact good.2.1 (hit0.symm.trans on)
        · exact good.2.2.1 (hit1.symm.trans on)
        · exact good.2.2.2 (hit2.symm.trans on)
      exact List.all_eq_true.mp ((load_agrees agree hv).symm.trans now)

def headRow (q : Query) : Eqn := q.1.headD ⟨[],false⟩

def hidden (q : Query) : Triple :=
  let vs := (headRow q).vars
  (vs.getD 0 0,vs.getD 1 0,vs.getD 2 0)

def frame (q : Query) : Equations := q.1.drop 1

def distinctNames (t : Triple) : Bool := decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

def separate (p : Triple × Equations) : Bool := p.2.all fun e => e.vars.all fun v => !(names p.1).contains v

def check (q : Query) : Bool :=
  let t := hidden q
  let goodHead := (headRow q).rhs && decide ((headRow q).vars.length = 3)
  ((goodHead && distinctNames t) && separate (t,frame q)) && q.2.all fun c => legal (t,c)

def output (q : Query) : Query := (frame q,exterior (hidden q,q.2) ++ expand (loads (hidden q,q.2)))

def outputCount (q : Query) : Nat :=
  let ls := loads (hidden q,q.2)
  (exterior (hidden q,q.2)).length + ls.1.length * ls.2.1.length * ls.2.2.length

abbrev Factored := Equations × CNF Nat × Loads

def factored (q : Query) : Factored := (frame q,exterior (hidden q,q.2),loads (hidden q,q.2))

def FactoredHolds (p : Factored) (a : Assignment) : Prop :=
  p.1.Holds a ∧ p.2.1.eval a = true ∧ factor p.2.2 a = true

private theorem load_count (key : List Nat × Nat) (f : CNF Nat) : (load (key,f)).length ≤ f.length := by
  have atMostOne (l r : Literal Nat) (width left right : Bool) :
      (if width then if left then [r] else if right then [l] else [] else []).length ≤ 1 := by
    cases width <;> cases left <;> cases right <;> simp
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change (offered (key,c) ++ load (key,cs)).length ≤ cs.length+1
    rw [List.length_append]
    have cap : (offered (key,c)).length ≤ 1 := atMostOne _ _ _ _ _
    omega

theorem factored_count (q : Query) : (factored q).2.1.length + (factored q).2.2.1.length +
    (factored q).2.2.2.1.length + (factored q).2.2.2.2.length ≤ 4*q.2.length := by
  have ext : (exterior (hidden q,q.2)).length ≤ q.2.length := List.length_filter_le _ _
  have first := load_count (names (hidden q),(hidden q).1) q.2
  have second := load_count (names (hidden q),(hidden q).2.1) q.2
  have third := load_count (names (hidden q),(hidden q).2.2) q.2
  simp only [factored,loads]
  omega

theorem output_count (q : Query) : (output q).2.length = outputCount q := by
  simp [output,outputCount,expand_count]

def tryBounded (q : Query) : Option Query :=
  if check q && decide (outputCount q ≤ q.2.length) then some (output q) else none

private theorem source_row_eq {q : Query} (rhs : (headRow q).rhs = true) (count : (headRow q).vars.length = 3) :
    q.1 = row (hidden q) :: frame q := by
  obtain ⟨F,C⟩ := q
  cases F with
  | nil => cases rhs
  | cons e es =>
    obtain ⟨vars,b⟩ := e
    change b = true at rhs
    subst b
    change vars.length = 3 at count
    rcases vars with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨v,vs⟩⟩⟩⟩ <;> simp_all [row,names,hidden,frame,headRow]

theorem output_projection {q : Query} (checked : check q = true) (a : Assignment) :
    AffineUnitPropagation.Holds (output q) a ↔
      ∃ b : Assignment, Agrees (hidden q) a b ∧ AffineUnitPropagation.Holds q b := by
  have bits := Bool.and_eq_true_iff.mp checked
  have base := Bool.and_eq_true_iff.mp bits.1
  have head := Bool.and_eq_true_iff.mp base.1
  have shape := source_row_eq (Bool.and_eq_true_iff.mp head.1).1 (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp head.1).2)
  have distinct := decide_eq_true_eq.mp head.2
  have scope : ∀ e ∈ frame q, ∀ v ∈ e.vars, v ∉ names (hidden q) := by
    simpa [separate,List.all_eq_true,List.contains_iff_mem] using base.2
  have okay := List.all_eq_true.mp bits.2
  have exactHere := projection_exact (hidden q) (frame q) q.2 a distinct scope okay
  simpa only [AffineUnitPropagation.Holds,output,CNF.eval_append,Bool.and_eq_true,expand_eval,← shape] using exactHere.symm

theorem factored_projection {q : Query} (checked : check q = true) (a : Assignment) :
    FactoredHolds (factored q) a ↔
      ∃ b : Assignment, Agrees (hidden q) a b ∧ AffineUnitPropagation.Holds q b := by
  simpa only [output,AffineUnitPropagation.Holds,CNF.eval_append,Bool.and_eq_true,expand_eval,FactoredHolds,factored]
    using output_projection checked a

theorem tryBounded_exact {q r : Query} (found : tryBounded q = some r) :
    AffineClauseVolume.Satisfiable r ↔ AffineClauseVolume.Satisfiable q := by
  unfold tryBounded at found
  split at found
  · rename_i gate
    obtain rfl := (Option.some.inj found).symm
    have checked := (Bool.and_eq_true_iff.mp gate).1
    constructor
    · rintro ⟨a,ha,ca⟩
      obtain ⟨b,_,hb⟩ := (output_projection checked a).mp ⟨ha,ca⟩
      exact ⟨b,hb.1,hb.2⟩
    · rintro ⟨a,ha,ca⟩
      have h := (output_projection checked a).mpr ⟨a,fun _ _ => rfl,ha,ca⟩
      exact ⟨a,h.1,h.2⟩
  · cases found

theorem tryBounded_size {q r : Query} (found : tryBounded q = some r) :
    r.1.length + 1 = q.1.length ∧ r.2.length ≤ q.2.length := by
  unfold tryBounded at found
  split at found
  · rename_i test
    obtain rfl := (Option.some.inj found).symm
    have cap := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp test).2
    have full := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1
    have both := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp full.1).1).1
    have head := Bool.and_eq_true_iff.mp both
    have shape := source_row_eq head.1 (decide_eq_true_eq.mp head.2)
    refine ⟨?_,by simpa only [output_count] using cap⟩
    have length := congrArg List.length shape
    exact length.symm
  · cases found

end CanonicalResidual.PhaseJoin.PrivateXORProjection

#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.projection_exact
#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.expand_count
#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.tryBounded_exact
#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.tryBounded_size
#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.factored_projection
#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.factored_count
