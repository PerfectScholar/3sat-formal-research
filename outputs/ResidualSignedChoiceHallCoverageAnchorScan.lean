import ResidualSignedChoiceHallCoverageAnchors
import ResidualSignedChoiceHallTightClosureNative
import ResidualHornPairSaturationNative

/-! Recognize mandatory binary coverage, then consolidate its signed equalities. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL Cslib.Complexity
open PairSaturation (menu options)

set_option maxHeartbeats 1500000

abbrev RecordTable := List (Nat × Clause Nat)

def offered (q : SignQuery) (k : Nat) : Clause Nat :=
  ((PairSaturation.alphabet q).filter (fun l => (menu q l).contains k)).dedup

def table (q : SignQuery) : RecordTable := q.2.1.dedup.map (fun k => (k,offered q k))

def binary (rows : RecordTable) : RecordTable := rows.filter (fun row => row.2.length == 2)

def keys (rows : RecordTable) : List Nat := (binary rows).map Prod.fst

def contact (owned xs : List Nat) : Bool := (xs.filter owned.contains).dedup.length == 1

def gate (q : SignQuery) (rows : RecordTable) : Bool :=
  let owned := keys rows
  owned.dedup.length == q.2.2.length &&
    q.2.2.all (fun p => contact owned p.1 && contact owned p.2)

def formula (rows : RecordTable) : CNF Nat := rows.map Prod.snd

def toEdge (r : Clause Nat) : ParityReach.Edge :=
  let l := r.headD (0,false)
  let p := r.getD 1 (0,false)
  (l.1,p.1,!(l.2 ^^ p.2))

def edges (rows : RecordTable) : List ParityReach.Edge := (binary rows).map (fun row => toEdge row.2)

def prepared (rows : RecordTable) : CNF Nat := HornPair.clean (HornPair.quotientWith (formula rows) (edges rows))

def decidePrepared (f : CNF Nat) : Option Bool :=
  if f.all (fun c => decide (c.length ≤ 2)) then some (TwoSAT.solve f) else none

def attempt (q : SignQuery) : Option Bool :=
  let rows := table q
  if gate q rows then decidePrepared (prepared rows) else none

def run (q : SignQuery) : Option Bool :=
  let answer := attempt q
  if answer.isSome then answer else TightClosure.run q

theorem offered_spec {q : SignQuery} {k : Nat} {l : Literal Nat} :
    l ∈ offered q k ↔ ∃ i : Fin q.2.2.length, i.val = l.1 ∧ k ∈ options q i l.2 := by
  simp only [offered,List.mem_dedup,List.mem_filter,PairSaturation.alphabet_mem,List.contains_iff_mem]
  constructor
  · rintro ⟨fits,yes⟩
    exact ⟨⟨l.1,fits⟩,rfl,List.mem_toFinset.mpr yes⟩
  · rintro ⟨i,eq,yes⟩
    have key : (i.val,l.2) = l := Prod.ext eq rfl
    rw [← key]
    exact ⟨i.isLt,List.mem_toFinset.mp yes⟩

private theorem record_spec {q : SignQuery} {p : Nat × Clause Nat} (recorded : p ∈ table q) :
    p.1 ∈ q.2.1.toFinset ∧ p.2 = offered q p.1 := by
  obtain ⟨k,needed,rfl⟩ := List.mem_map.mp recorded
  exact ⟨List.mem_toFinset.mpr (List.mem_dedup.mp needed),rfl⟩

theorem anchor_contained (q : SignQuery) : (keys (table q)).toFinset ⊆ q.2.1.toFinset := by
  intro k used
  obtain ⟨p,seen,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
  exact (record_spec (List.mem_filter.mp seen).1).1

private theorem contact_exact (owned xs : List Nat) : contact owned xs = true ↔ (xs.toFinset ∩ owned.toFinset).card = 1 := by
  have hits : (xs.filter owned.contains).toFinset = xs.toFinset ∩ owned.toFinset := by
    ext k
    simp
  simp [contact,PairSaturation.dedup_count,hits]

theorem gate_exact (q : SignQuery) (rows : RecordTable) : gate q rows = true ↔
    (keys rows).toFinset.card = Fintype.card (Fin q.2.2.length) ∧
      ∀ i b, (options q i b ∩ (keys rows).toFinset).card = 1 := by
  simp only [gate,Bool.and_eq_true_iff,beq_iff_eq,PairSaturation.dedup_count,Fintype.card_fin,List.all_eq_true,contact_exact]
  apply and_congr_right
  intro _
  constructor
  · intro every i b
    have read : q.2.2.getD i.val ([],[]) = q.2.2[i.val] := by simp [List.getD_eq_getElem?_getD]
    have fits := every _ (List.getElem_mem i.isLt)
    cases b
    · change (((q.2.2.getD i.val ([],[])).1).toFinset ∩ (keys rows).toFinset).card = 1
      rw [read]
      exact fits.1
    · change (((q.2.2.getD i.val ([],[])).2).toFinset ∩ (keys rows).toFinset).card = 1
      rw [read]
      exact fits.2
  · intro every p found
    obtain ⟨j,fit,rfl⟩ := List.mem_iff_getElem.mp found
    let i : Fin q.2.2.length := ⟨j,fit⟩
    have read : q.2.2.getD i.val ([],[]) = q.2.2[i.val] := by simp [List.getD_eq_getElem?_getD]
    have low := every i false
    have high := every i true
    change (((q.2.2.getD i.val ([],[])).1).toFinset ∩ (keys rows).toFinset).card = 1 at low
    change (((q.2.2.getD i.val ([],[])).2).toFinset ∩ (keys rows).toFinset).card = 1 at high
    rw [read] at low high
    exact ⟨low,high⟩

theorem formula_eval (q : SignQuery) (a : Nat → Bool) : (formula (table q)).eval a = true ↔
    Covers q.2.1.toFinset (fun i => options q i (a i.val)) := by
  constructor
  · intro all k needed
    have record : (k,offered q k) ∈ table q := List.mem_map.mpr ⟨k,List.mem_dedup.mpr (List.mem_toFinset.mp needed),rfl⟩
    have has := (CNF.eval_eq_true_iff ..).mp all (offered q k)
      (List.mem_map_of_mem (f := Prod.snd) record)
    obtain ⟨l,used,right⟩ := (Clause.eval_eq_true_iff ..).mp has
    obtain ⟨i,eq,hit⟩ := offered_spec.mp used
    refine ⟨i,?_⟩
    change k ∈ options q i (a i.val)
    rw [eq,right]
    exact hit
  · intro eligible
    apply (CNF.eval_eq_true_iff ..).mpr
    intro clause seen
    obtain ⟨p,recorded,rfl⟩ := List.mem_map.mp seen
    obtain ⟨needed,eq⟩ := record_spec recorded
    obtain ⟨i,hit⟩ := eligible p.1 needed
    rw [eq]
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(i.val,a i.val),offered_spec.mpr ⟨i,rfl,hit⟩,rfl⟩

theorem formula_exact {q : SignQuery} (ready : gate q (table q) = true) :
    (formula (table q)).Satisfiable ↔ Feasible q.2.1.toFinset (options q) := by
  classical
  obtain ⟨size,one⟩ := (gate_exact q _).mp ready
  rw [feasibility_iff_cover (anchor_contained q) size one]
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨fun i => a i.val,(formula_eval q a).mp yes⟩
  · rintro ⟨sign,cover⟩
    let a (v : Nat) := if h : v < q.2.2.length then sign ⟨v,h⟩ else false
    refine ⟨a,(formula_eval q a).mpr (fun k needed => ?_)⟩
    obtain ⟨i,hit⟩ := cover k needed
    exact ⟨i,by simpa only [a,dite_eq_left i.isLt] using hit⟩

private theorem parity_rule (a b x y : Bool) (either : a = x ∨ b = y) (notBoth : ¬ (a = x ∧ b = y)) :
    (a ^^ b) = !(x ^^ y) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all

theorem edges_entailed {q : SignQuery} (ready : gate q (table q) = true) (a : Nat → Bool)
    (model : (formula (table q)).eval a = true) (e : ParityReach.Edge) (used : e ∈ edges (table q)) :
    (a e.1 ^^ a e.2.1) = e.2.2 := by
  obtain ⟨⟨k,row⟩,checked,rfl⟩ := List.mem_map.mp used
  obtain ⟨fromTable,short⟩ := List.mem_filter.mp checked
  have supportEq := (record_spec fromTable).2
  rcases row with _ | ⟨l,_ | ⟨r,tail⟩⟩
  · simp at short
  · simp at short
  have nil : tail = [] := List.length_eq_zero_iff.mp (by
    have length := beq_iff_eq.mp short
    simp only [List.length_cons] at length
    omega)
  subst tail
  change [l,r] = offered q k at supportEq
  obtain ⟨size,one⟩ := (gate_exact q _).mp ready
  let sign (i : Fin q.2.2.length) := a i.val
  let anchors := (keys (table q)).toFinset
  have cover : Covers anchors (fun i => options q i (sign i)) :=
    fun k needed => (formula_eval q a).mp model k (anchor_contained q needed)
  have anchored : k ∈ anchors := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) checked)
  have rowIn : [l,r] ∈ formula (table q) := List.mem_map_of_mem (f := Prod.snd) fromTable
  have either : a l.1 = l.2 ∨ a r.1 = r.2 := by
    obtain ⟨p,hp,holds⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ rowIn)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl holds
    · exact Or.inr holds
  have notBoth : ¬ (a l.1 = l.2 ∧ a r.1 = r.2) := by
    rintro ⟨left,right⟩
    have offeredL : l ∈ offered q k := by rw [← supportEq]; exact List.mem_cons_self
    have offeredR : r ∈ offered q k := by rw [← supportEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨i,idx,legal⟩ := offered_spec.mp offeredL
    obtain ⟨j,jdx,other⟩ := offered_spec.mp offeredR
    have agree : (i,l.2) = (j,r.2) := anchor_at_most_one size (fun i => one i _) cover anchored legal other
      (show a i.val = l.2 by rwa [idx]) (show a j.val = r.2 by rwa [jdx])
    have same : l = r := Prod.ext (idx.symm.trans ((congrArg (fun p => p.1.val) agree).trans jdx))
      (congrArg (fun p : Fin q.2.2.length × Bool => p.2) agree)
    have distinct : ([l,r] : Clause Nat).Nodup := by rw [supportEq]; exact List.nodup_dedup _
    exact (List.nodup_cons.mp distinct).1 (by simp [same])
  exact parity_rule _ _ _ _ either notBoth

theorem prepared_exact {q : SignQuery} (ready : gate q (table q) = true) :
    (prepared (table q)).Satisfiable ↔ Feasible q.2.1.toFinset (options q) := by
  have clean : (prepared (table q)).Satisfiable ↔ (HornPair.quotientWith (formula (table q)) (edges (table q))).Satisfiable :=
    exists_congr (fun a => by rw [prepared,HornPair.clean_eval])
  exact clean.trans ((HornPair.quotientWith_sat (edges_entailed ready)).trans (formula_exact ready))

theorem decidePrepared_exact {f : CNF Nat} {b : Bool} (reply : decidePrepared f = some b) : b = true ↔ f.Satisfiable := by
  have fits : f.all (fun c => decide (c.length ≤ 2)) = true := by
    by_contra declined
    simp only [decidePrepared,ite_eq_right declined,reduceCtorEq] at reply
  have bounded : ∀ c ∈ f,c.length ≤ 2 := fun c found => of_decide_eq_true (List.all_eq_true.mp fits c found)
  have answer : TwoSAT.solve f = b := Option.some.inj (by simpa only [decidePrepared,ite_eq_left fits] using reply)
  rw [← answer,TwoSAT.solve_eq_true_iff]
  exact ⟨And.right,fun sat => ⟨bounded,sat⟩⟩

theorem attempt_exact {q : SignQuery} {b : Bool} (reply : attempt q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (options q) := by
  have checked : gate q (table q) = true := by
    by_contra declined
    simp only [attempt,ite_eq_right declined,reduceCtorEq] at reply
  exact (decidePrepared_exact (by simpa only [attempt,ite_eq_left checked] using reply)).trans (prepared_exact checked)

theorem run_exact {q : SignQuery} {b : Bool} (out : run q = some b) : b = true ↔ Feasible q.2.1.toFinset (options q) := by
  by_cases got : (attempt q).isSome = true
  · exact attempt_exact (by simpa only [run,ite_eq_left got] using out)
  · exact TightClosure.run_exact (by simpa only [run,ite_eq_right got] using out)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
