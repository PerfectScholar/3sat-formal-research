import ResidualAffineCoverSlackClosure

/-! Fresh positive units can make bounded sets of forbidden coverage
counts invisible to every affine consequence. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Padding

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query SAT)
open AffineClauseVolume (deny deny_exact)
open AffineCoverMultiplicity (hits tally)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (twist twist_holds)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (value indicator)

set_option maxRecDepth 17000
set_option maxHeartbeats 3500000

def lifted (r : Nat) (f : CNF Nat) : CNF Nat := f.relabel (r+·)

def units (r : Nat) : CNF Nat := (List.range r).map fun v => [(v,true)]

def padded (r : Nat) (f : CNF Nat) : CNF Nat := lifted r f ++ units r

def query (f : CNF Nat) : Query := ([],f.map deny)

def tail (r : Nat) (a : Assignment) : Assignment := fun v => a (r+v)

def fill (r : Nat) (old : Assignment) (cold : List Nat) : Assignment :=
  fun v => if v < r then !cold.contains v else old (v-r)

@[simp] theorem tail_fill (r : Nat) (old : Assignment) (cold : List Nat) :
    tail r (fill r old cold) = old := by
  funext v
  have notSmall : ¬ r+v < r := by omega
  have row : r+v-r = v := by omega
  simp [tail,fill,notSmall,row]

theorem query_sat (f : CNF Nat) : SAT (query f) ↔ f.Satisfiable := by
  refine exists_congr (fun a => ?_)
  have blank : AffineSystem.Holds ([] : Equations) a := by simp [AffineSystem.Holds]
  simp only [query,blank,true_and,List.forall_mem_map,CNF.eval_eq_true_iff]
  apply forall₂_congr
  intro d _
  rw [deny_exact]
  cases d.eval a <;> simp

theorem padded_sat (r : Nat) (f : CNF Nat) : (padded r f).Satisfiable ↔ f.Satisfiable := by
  simp only [CNF.Satisfiable,padded,lifted,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel]
  constructor
  · rintro ⟨a,old,_⟩
    exact ⟨tail r a,old⟩
  · rintro ⟨old,ho⟩
    refine ⟨fill r old [],?_,?_⟩
    · simpa only [show fill r old [] ∘ (r+·) = tail r (fill r old []) from rfl,tail_fill] using ho
    · simp only [units,CNF.eval_eq_true_iff,List.forall_mem_map]
      intro v hv
      have inside : v < r := List.mem_range.mp hv
      simp [Clause.eval_cons,fill,inside]

private theorem hits_append (a : Assignment) (xs ys : List Equations) :
    hits a (xs ++ ys) = hits a xs + hits a ys := by
  classical
  simp only [hits,tally,List.map_append,List.sum_append]

private theorem hits_lifted (r : Nat) (f : CNF Nat) (a : Assignment) :
    hits a ((query (lifted r f)).2) = hits (tail r a) ((query f).2) := by
  classical
  simp only [query,lifted,CNF.relabel,hits,tally,List.map_map,Function.comp_def,decide_eq_true_eq]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [deny_exact,Clause.eval_relabel,Function.comp_def]
  rfl

private theorem hits_filtered {α : Type} (test : α → Bool) (ds : List α) :
    tally test ds = (ds.filter test).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases hot : test d <;> simp [tally,hot] at * <;> omega

private theorem hits_fill_units {r : Nat} (old : Assignment) {cold : List Nat}
    (nd : cold.Nodup) (sub : cold ⊆ List.range r) :
    hits (fill r old cold) ((query (units r)).2) = cold.length := by
  classical
  simp only [hits,query,units,tally,List.map_map,Function.comp_def,decide_eq_true_eq]
  have term (v : Nat) (seen : v ∈ List.range r) :
      (if (deny [(v,true)]).Holds (fill r old cold) then (1 : Nat) else 0) =
        if cold.contains v then 1 else 0 := by
    simp [deny_exact,Clause.eval_cons,fill,List.mem_range.mp seen]
  rw [List.map_congr_left term]
  change tally cold.contains (List.range r) = _
  rw [hits_filtered]
  have unique : ((List.range r).filter cold.contains).Nodup := List.nodup_range.filter _
  apply List.Perm.length_eq ((List.perm_ext_iff_of_nodup unique nd).mpr ?_)
  intro v
  simp only [List.mem_filter,List.contains_iff_mem]
  exact ⟨And.right,fun h => ⟨sub h,h⟩⟩

theorem hits_fill {r : Nat} (f : CNF Nat) (old : Assignment) {cold : List Nat}
    (nd : cold.Nodup) (sub : cold ⊆ List.range r) :
    hits (fill r old cold) (query (padded r f)).2 = hits old (query f).2 + cold.length := by
  have rows : (query (padded r f)).2 = (query (lifted r f)).2 ++ (query (units r)).2 := by
    simp only [query,padded,List.map_append]
  rw [rows,hits_append,hits_lifted,tail_fill,hits_fill_units old nd sub]

private theorem surviving_pair (excluded : Finset Nat) {d : Nat} (bound : excluded.card ≤ d) (base : Nat) :
    ∃ j ≤ d, base + 2*j ∉ excluded ∧ (base + 2*j)+1 ∉ excluded := by
  classical
  by_contra! no
  let pick (j : Nat) := if base+2*j ∈ excluded then base+2*j else base+2*j+1
  have included (j : Nat) (used : j ∈ Finset.range (d+1)) : pick j ∈ excluded := by
    have small := Finset.mem_range.mp used
    by_cases h : base+2*j ∈ excluded
    · simp [pick,h]
    · have yes := no j (by omega) h
      simpa [pick,h] using yes
  have distinct : Set.InjOn pick (↑(Finset.range (d+1)) : Set Nat) := by
    intro i _ j _ same
    unfold pick at same
    split at same <;> split at same <;> omega
  have impossible := Finset.card_le_card_of_injOn pick included distinct
  rw [Finset.card_range] at impossible
  omega

def put (a : Assignment) (v : Nat) (b : Bool) : Assignment :=
  fun x => if x = v then b else a x

private theorem pad_flip {f : CNF Nat} {excluded : Finset Nat} {d : Nat}
    (bound : excluded.card ≤ d) (old : Assignment) {v : Nat} (inside : v < 2*d+1) :
    ∃ left right : Assignment,
      tail (2*d+1) left = old ∧ tail (2*d+1) right = old ∧
      hits left (query (padded (2*d+1) f)).2 ∉ excluded ∧
      hits right (query (padded (2*d+1) f)).2 ∉ excluded ∧
      right = put left v false ∧ left v = true := by
  classical
  let r := 2*d+1
  obtain ⟨j,jd,one,two⟩ := surviving_pair excluded bound (hits old (query f).2)
  let cold := ((List.range r).erase v).take (2*j)
  have coldSub := (List.take_sublist (2*j) ((List.range r).erase v)).trans (List.erase_sublist ..)
  have rangeUnique : (List.range r).Nodup := List.nodup_range
  have coldUnique := coldSub.nodup rangeUnique
  have here : v ∈ List.range r := List.mem_range.mpr inside
  have coldSize : cold.length = 2*j := by
    simp only [cold,List.length_take,List.length_erase_of_mem here,List.length_range]
    exact Nat.min_eq_left (by change 2*j ≤ 2*d+1-1; omega)
  have absent : v ∉ cold := by
    intro hit
    exact ((rangeUnique.mem_erase_iff.mp ((List.take_sublist ..).subset hit)).1) rfl
  have insideR : v < r := inside
  have rightSub : v::cold ⊆ List.range r := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | earlier
    · exact here
    · exact coldSub.subset earlier
  refine ⟨fill r old cold,fill r old (v::cold),tail_fill ..,tail_fill ..,?_,?_,?_,?_⟩
  · rw [hits_fill f old coldUnique coldSub.subset,coldSize]
    exact one
  · rw [hits_fill f old (List.nodup_cons.mpr ⟨absent,coldUnique⟩) rightSub,List.length_cons,coldSize]
    simpa only [Nat.add_assoc] using two
  · funext x
    by_cases eq : x = v
    · simp [fill,put,eq,insideR]
    · simp [fill,put,eq]
  · simp [fill,insideR,absent]

private theorem put_preserves {g : Equations} {left right : Assignment} {v : Nat}
    (on : left v = true) (off : right = put left v false)
    (fitL : g.Holds left) (fitR : g.Holds right) (a : Assignment) (ha : g.Holds a) (b : Bool) :
    g.Holds (put a v b) := by
  by_cases same : a v = b
  · have eq : put a v b = a := by funext x; by_cases h : x = v <;> simp [put,h,same]
    exact eq.symm ▸ ha
  · have flip : put a v b = twist a left right := by
      funext x
      by_cases h : x = v
      · subst x
        simp only [put,ite_true,twist,off,on]
        cases hv : a v <;> cases b <;> first | contradiction | rfl
      · simp only [put,h,ite_false,twist,off]
        cases a x <;> cases left x <;> rfl
    exact flip.symm ▸ twist_holds ha fitL fitR

/-- Excluding up to d values of the global failure count leaves a set
whose affine span is the entire assignment space after 2d+1 fresh units. -/
theorem bounded_exclusions_span (d : Nat) (f : CNF Nat) (excluded : Finset Nat)
    (bound : excluded.card ≤ d) (g : Equations)
    (cover : ∀ a : Assignment,hits a (query (padded (2*d+1) f)).2 ∉ excluded → g.Holds a) :
    ∀ a : Assignment,g.Holds a := by
  intro wanted
  let r := 2*d+1
  let old := tail r wanted
  obtain ⟨seed,_,seedTail,_,usable,_,_,_⟩ :=
    pad_flip (f := f) bound old (v := 0) (by omega)
  have fit : g.Holds seed := cover seed usable
  have changeBit (a : Assignment) (ha : g.Holds a) (v : Nat) (inside : v < r) : g.Holds (put a v (wanted v)) := by
    obtain ⟨l,h,_,_,hitL,hitR,off,on⟩ := pad_flip (f := f) bound old inside
    exact put_preserves on off (cover l hitL) (cover h hitR) a ha _
  have finish (todo : List Nat) (valid : todo ⊆ List.range r) (a : Assignment) (on : g.Holds a) :
      ∃ b : Assignment,g.Holds b ∧ ∀ v,b v = if v ∈ todo then wanted v else a v := by
    induction todo generalizing a with
    | nil => exact ⟨a,on,by simp⟩
    | cons x xs ih =>
      have hx : x < r := List.mem_range.mp (valid List.mem_cons_self)
      obtain ⟨b,hb,values⟩ := ih (fun _ h => valid (List.mem_cons_of_mem _ h))
        (put a x (wanted x)) (changeBit a on x hx)
      refine ⟨b,hb,fun v => ?_⟩
      rw [values]
      by_cases h : v ∈ xs
      · simp [h]
      · by_cases eq : v = x <;> simp [put,h,eq]
  obtain ⟨b,hb,reads⟩ := finish (List.range r) (fun _ h => h) seed fit
  have same : b = wanted := by
    funext v
    rw [reads]
    by_cases inside : v < r
    · exact ite_eq_left (List.mem_range.mpr inside)
    · have expand : r+(v-r) = v := by omega
      have read := congrFun seedTail (v-r)
      change seed (r+(v-r)) = old (v-r) at read
      rw [ite_eq_right (fun h => inside (List.mem_range.mp h))]
      simpa only [old,tail,expand] using read
  exact same ▸ hb

theorem padding_fixed (f : CNF Nat) :
    finishBoard (query (padded 5 f)) = [] := by
  let q := query (padded 5 f)
  have stable : Stable q.2 ([] : Equations) := by
    intro k pos a _
    refine bounded_exclusions_span 2 f {k,k+1} ?_ (envelope k q) (fun x safe => ?_) a
    · simp
    · have miss₀ : hits x q.2 ≠ k := by
        intro eq
        exact safe (by simp [q,eq])
      have miss₁ : hits x q.2 ≠ k+1 := by
        intro eq
        exact safe (by simp [q,eq])
      have integer₀ : (hits x q.2 : Int)-(k : Int) ≠ 0 := by omega
      have integer₁ : (hits x q.2 : Int)-(k : Int)-1 ≠ 0 := by omega
      apply envelope_contains
      rw [table_value]
      have base : q.1.Holds x := by simp [q,query,AffineSystem.Holds]
      simpa only [indicator,base,ite_true,one_mul] using mul_ne_zero integer₀ integer₁
  have fixed : advance (AffineCoverBranchHull.plan q) [] = [] :=
    (advance_fixed_iff _ _).mpr stable
  change finishBoard q = []
  rw [finishBoard_eq]
  change (advance (AffineCoverBranchHull.plan q))^[_] [] = []
  exact Function.iterate_fixed fixed _

theorem padding_run_eq (f : CNF Nat) :
    run (query (padded 5 f)) = solveReduced (query (padded 5 f)) := by
  unfold run
  rw [padding_fixed]
  rfl

#print axioms padding_run_eq
#print axioms query_sat
#print axioms padded_sat
#print axioms hits_fill
#print axioms bounded_exclusions_span
#print axioms padding_fixed

end CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure.Padding
