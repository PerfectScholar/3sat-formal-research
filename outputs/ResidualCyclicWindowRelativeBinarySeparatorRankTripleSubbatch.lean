import ResidualCyclicWindowRelativeBinarySeparatorRankTripleBatchNative

/-! Search three-port tables for a maximum exactly compilable subbatch. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleSubbatch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open BinaryTorsoPath.Mixed (orElse_sound)
open TernaryMixedRelation (Point Table points points_complete)
open TripleBatch (Group Ports Request Assembly cell joined build erased)

set_option maxRecDepth 15000
set_option maxHeartbeats 3400000

/-- The search space depends only on the three shared bits. -/
def tables : List Table := points.sublists

theorem table_count : tables.length = 256 := by decide +kernel

def fits (t : Table) (g : Group) : Bool :=
  t.all fun b => g.2.1.contains b && !(g.2.2.contains b)

def compatible (gs : List Group) (t : Table) : List Group := gs.filter (fits t)

def candidate (p : Ports) (gs : List Group) (t : Table) : Option Assembly :=
  build p (compatible gs t)

def score (out : Option Assembly) : Nat := out.elim 0 (fun a => (erased a.1).length)

def prefer (a b : Option Assembly) : Option Assembly :=
  if score a < score b || a.isNone then b else a

def best (p : Ports) (gs : List Group) : Option Assembly :=
  tables.foldl (fun old t => prefer old (candidate p gs t)) none

private theorem accepts_iff {gs : List Group} {b : Point} :
    cell gs b = some true ↔ ∀ g ∈ gs,g.2.1.contains b = true ∧ g.2.2.contains b = false := by
  constructor
  · intro hit
    unfold cell at hit
    by_cases bad : gs.any (fun g => g.2.2.contains b) = true
    · rw [ite_eq_left bad] at hit
      contradiction
    · rw [ite_eq_right bad] at hit
      by_cases good : gs.all (fun g => g.2.1.contains b) = true
      · intro g hg
        refine ⟨List.all_eq_true.mp good g hg,Bool.eq_false_iff.mpr ?_⟩
        exact fun rejected => bad (List.any_eq_true.mpr ⟨g,hg,rejected⟩)
      · rw [ite_eq_right good] at hit
        contradiction
  · intro fit
    have bad : ¬ gs.any (fun g => g.2.2.contains b) = true := by
      intro h
      obtain ⟨g,used,yes⟩ := List.any_eq_true.mp h
      exact Bool.false_ne_true ((fit g used).2.symm.trans yes)
    have good : gs.all (fun g => g.2.1.contains b) = true :=
      List.all_eq_true.mpr fun g used => (fit g used).1
    unfold cell
    rw [ite_eq_right bad,ite_eq_left good]

private theorem rejects_iff {gs : List Group} {b : Point} :
    cell gs b = some false ↔ ∃ g ∈ gs,g.2.2.contains b = true := by
  rw [← List.any_eq_true]
  unfold cell
  by_cases hit : gs.any (fun g => g.2.2.contains b) = true
  · rw [ite_eq_left hit]
    exact ⟨fun _ => hit,fun _ => rfl⟩
  · rw [ite_eq_right hit]
    constructor
    · split <;> intro eq <;> contradiction
    · exact fun h => (hit h).elim

private theorem admitted_filter (gs : List Group) :
    TripleBatch.Encoding.admitted (joined gs) = points.filter (fun b => cell gs b == some true) := by
  simp [TripleBatch.Encoding.admitted,joined,List.filter_map,Function.comp_def]

private theorem admitted_iff (gs : List Group) (b : Point) :
    (TripleBatch.Encoding.admitted (joined gs)).contains b = true ↔ cell gs b = some true :=
  TripleBatch.cells_lookup (cell gs) b true

private theorem fits_iff {t : Table} {g : Group} :
    fits t g = true ↔ ∀ b ∈ t,g.2.1.contains b = true ∧ g.2.2.contains b = false := by
  simp [fits,List.all_eq_true,Bool.and_eq_true]

/-- All regions compatible with an achievable table refine the same exact table. -/
theorem compatible_complete {gs chosen : List Group} (sub : chosen.Sublist gs)
    (full : TripleBatch.Encoding.complete (joined chosen) = true) :
    let t := TripleBatch.Encoding.admitted (joined chosen)
    chosen.Sublist (compatible gs t) ∧ joined (compatible gs t) = joined chosen := by
  let t := TripleBatch.Encoding.admitted (joined chosen)
  have retains : chosen.Sublist (compatible gs t) := by
    apply List.sublist_filter_iff.mpr
    refine ⟨chosen,sub,(List.filter_eq_self.mpr ?_).symm⟩
    intro g used
    exact fits_iff.mpr fun b yes => (accepts_iff.mp ((admitted_iff chosen b).mp
      (List.contains_iff_mem.mpr yes))) g used
  refine ⟨retains,?_⟩
  unfold joined
  apply List.map_congr_left
  intro b _
  apply congrArg (Prod.mk b)
  have seen : (b,cell chosen b) ∈ joined chosen := List.mem_map_of_mem (points_complete b)
  have known := List.all_eq_true.mp full _ seen
  obtain ⟨value,hit⟩ := Option.isSome_iff_exists.mp known
  change cell chosen b = some value at hit
  rw [hit]
  cases value with
  | false =>
    obtain ⟨g,used,no⟩ := rejects_iff.mp hit
    exact rejects_iff.mpr ⟨g,retains.subset used,no⟩
  | true =>
    have inTable : b ∈ t := List.contains_iff_mem.mp ((admitted_iff chosen b).mpr hit)
    exact accepts_iff.mpr fun g used => fits_iff.mp (List.mem_filter.mp used).2 b inTable

private theorem erased_mono {a b : List Group} (sub : a.Sublist b) :
    (erased a).length ≤ (erased b).length := ((sub.map Prod.fst).flatten).length_le

private theorem prefer_source (a b : Option Assembly) : prefer a b = a ∨ prefer a b = b := by
  unfold prefer
  split <;> simp

private theorem prefer_left (a b : Option Assembly) : score a ≤ score (prefer a b) := by
  unfold prefer
  split
  · rename_i take
    rcases Bool.or_eq_true_iff.mp take with bigger | empty
    · exact Nat.le_of_lt (of_decide_eq_true bigger)
    · cases h : a with
      | none => exact Nat.zero_le _
      | some x => simp [h] at empty
  · exact le_rfl

private theorem prefer_right (a b : Option Assembly) : score b ≤ score (prefer a b) := by
  unfold prefer
  split
  · exact le_rfl
  · rename_i keep
    exact Nat.le_of_not_gt (fun h => keep (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true h))))

private theorem fold_source (f : Table → Option Assembly) (xs : List Table) (seed : Option Assembly) :
    xs.foldl (fun out t => prefer out (f t)) seed = seed ∨
      ∃ t ∈ xs,xs.foldl (fun out t => prefer out (f t)) seed = f t := by
  induction xs generalizing seed with
  | nil => exact .inl rfl
  | cons t rest ih =>
    rw [List.foldl_cons]
    rcases ih (prefer seed (f t)) with same | ⟨u,seen,got⟩
    · rcases prefer_source seed (f t) with start | candidate
      · exact .inl (same.trans start)
      · exact .inr ⟨t,List.mem_cons_self,same.trans candidate⟩
    · exact .inr ⟨u,List.mem_cons_of_mem _ seen,got⟩

private theorem fold_score (f : Table → Option Assembly) (xs : List Table) (seed : Option Assembly) :
    score seed ≤ score (xs.foldl (fun out t => prefer out (f t)) seed) ∧
      ∀ t ∈ xs,score (f t) ≤ score (xs.foldl (fun out t => prefer out (f t)) seed) := by
  induction xs generalizing seed with
  | nil => simp
  | cons t rest ih =>
    rw [List.foldl_cons]
    have more := ih (prefer seed (f t))
    refine ⟨(prefer_left seed (f t)).trans more.1,?_⟩
    intro u used
    rcases List.mem_cons.mp used with same | fromTail
    · subst u
      exact (prefer_right seed (f t)).trans more.1
    · exact more.2 u fromTail

theorem best_data {p : Ports} {gs : List Group} {out : Assembly} (h : best p gs = some out) :
    out.1.Sublist gs ∧ out.1 ≠ [] ∧ TripleBatch.Encoding.complete (joined out.1) = true ∧
      TripleBatch.Encoding.compile p (TripleBatch.Encoding.admitted (joined out.1)) = some out.2 := by
  rcases fold_source (candidate p gs) tables none with absent | ⟨t,_,atTable⟩
  · unfold best at h
    rw [absent] at h
    contradiction
  · have hit : candidate p gs t = some out := atTable.symm.trans h
    obtain ⟨nonempty,full,summary,compiled,rfl⟩ := TripleBatch.build_data hit
    exact ⟨List.filter_sublist,nonempty,full,compiled⟩

private theorem candidate_covers {p : Ports} {gs chosen : List Group} {summary : State}
    (sub : chosen.Sublist gs) (found : build p chosen = some (chosen,summary)) :
    let t := TripleBatch.Encoding.admitted (joined chosen)
    t ∈ tables ∧ chosen.Sublist (compatible gs t) ∧
      candidate p gs t = some (compatible gs t,summary) := by
  obtain ⟨nonempty,full,src,encoded,same⟩ := TripleBatch.build_data found
  have eq : src = summary := congrArg Prod.snd same.symm
  subst src
  let t := TripleBatch.Encoding.admitted (joined chosen)
  have used : t ∈ tables := by
    change TripleBatch.Encoding.admitted (joined chosen) ∈ points.sublists
    rw [admitted_filter]
    exact List.mem_sublists.mpr List.filter_sublist
  obtain ⟨more,equal⟩ := compatible_complete sub full
  change joined (compatible gs t) = joined chosen at equal
  have notEmpty : compatible gs t ≠ [] := fun eq => nonempty (List.sublist_nil.mp (eq ▸ more))
  refine ⟨used,more,?_⟩
  change build p (compatible gs t) = some (compatible gs t,summary)
  rw [build,ite_eq_right (fun h => notEmpty (List.isEmpty_iff.mp h)),equal,ite_eq_left full,encoded]
  rfl

theorem best_dominates {p : Ports} {gs chosen : List Group} {summary : State}
    (sub : chosen.Sublist gs) (found : build p chosen = some (chosen,summary)) :
    (erased chosen).length ≤ score (best p gs) := by
  obtain ⟨used,more,success⟩ := candidate_covers sub found
  let t := TripleBatch.Encoding.admitted (joined chosen)
  have limit := (fold_score (candidate p gs) tables none).2 t used
  change score (candidate p gs t) ≤ score (best p gs) at limit
  change candidate p gs t = some (compatible gs t,summary) at success
  rw [success] at limit
  exact (erased_mono more).trans limit

theorem best_exists_iff (p : Ports) (gs : List Group) :
    (best p gs).isSome = true ↔ ∃ chosen,chosen.Sublist gs ∧ ∃ summary,build p chosen = some (chosen,summary) := by
  constructor
  · intro hit
    obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨sub,nonempty,full,encoded⟩ := best_data h
    refine ⟨out.1,sub,out.2,?_⟩
    rw [build,ite_eq_right (fun h => nonempty (List.isEmpty_iff.mp h)),ite_eq_left full,encoded]
    cases out
    rfl
  · rintro ⟨chosen,sub,summary,found⟩
    let t := TripleBatch.Encoding.admitted (joined chosen)
    obtain ⟨used,_,success⟩ := candidate_covers sub found
    change candidate p gs t = some (compatible gs t,summary) at success
    have persists {a b : Option Assembly} :
        a.isSome = true ∨ b.isSome = true → (prefer a b).isSome = true := by
      cases a <;> cases b <;> simp [prefer,score]
      split <;> rfl
    have strong (xs : List Table) (cur : Option Assembly) :
        (cur.isSome = true ∨ ∃ x ∈ xs,(candidate p gs x).isSome = true) →
          (xs.foldl (fun old x => prefer old (candidate p gs x)) cur).isSome = true := by
      intro good
      induction xs generalizing cur with
      | nil => simpa using good
      | cons x rest ih =>
        rw [List.foldl_cons]
        apply ih
        rcases good with initial | ⟨v,hv,live⟩
        · exact .inl (persists (.inl initial))
        · rcases List.mem_cons.mp hv with rfl | tail
          · exact .inl (persists (.inr live))
          · exact .inr ⟨v,tail,live⟩
    exact strong tables none (.inr ⟨t,used,by simp [success]⟩)

def fromReports (p : Ports) (gs : List Group) : Option Assembly :=
  (build p gs).orElse (fun _ => build p (gs.filter TripleBatch.completeGroup))

private theorem best_sat {cap : Nat} {q : Request} {out : Assembly}
    (found : best q.2 (TripleBatch.reports cap q) = some out) :
    Satisfiable (TripleBatch.replace q.1 out) ↔ Satisfiable q.1 := by
  obtain ⟨sub,_,full,encoded⟩ := best_data found
  have good : TripleBatch.Valid q out.1 := fun g used => TripleBatch.reports_valid cap q g (sub.subset used)
  have meaning := TripleBatch.replace_exact good full encoded
  exact ⟨fun ⟨a,holds⟩ => let ⟨b,yes,_⟩ := (meaning a).mp holds; ⟨b,yes⟩,
    fun ⟨a,holds⟩ => ⟨a,(meaning a).mpr ⟨a,holds,fun _ _ => rfl⟩⟩⟩

private theorem best_width {cap : Nat} {q : Request} {out : Assembly} (small : Small q.1.2)
    (found : best q.2 (TripleBatch.reports cap q) = some out) : Small (TripleBatch.replace q.1 out).2 := by
  have shape := (TripleBatch.Encoding.compile_shape (best_data found).2.2.2).2.2
  intro r hr
  rcases List.mem_append.mp hr with new | old
  · exact (shape r new).1
  · exact small r (TwoTerminal.mem_outside.mp old).1

def solveAssembly (cap : Nat) (s : State) (out : Option Assembly) : Option Bool :=
  out.bind fun a => JointSaturation.solveFixed cap (TripleBatch.replace s a)

def tryPorts (cap : Nat) (q : Request) : Option Bool :=
  let gs := TripleBatch.reports cap q
  (solveAssembly cap q.1 (fromReports q.2 gs)).orElse
    (fun _ => solveAssembly cap q.1 (best q.2 gs))

theorem tryPorts_exact {cap : Nat} {q : Request} {b : Bool} (small : Small q.1.2)
    (out : tryPorts cap q = some b) : b = true ↔ Satisfiable q.1 := by
  change (TripleBatch.tryPorts cap q).orElse
    (fun _ => solveAssembly cap q.1 (best q.2 (TripleBatch.reports cap q))) = some b at out
  apply orElse_sound (fun _ => TripleBatch.tryPorts_exact small) _ out
  intro a yes
  obtain ⟨batch,chosen,decided⟩ := Option.bind_eq_some_iff.mp yes
  exact (JointSaturation.solveFixed_exact (best_width small chosen) decided).trans (best_sat chosen)

theorem tryPorts_retains {cap : Nat} {q : Request} {b : Bool} (old : TripleBatch.tryPorts cap q = some b) :
    tryPorts cap q = some b := by
  change (TripleBatch.tryPorts cap q).orElse
    (fun _ => solveAssembly cap q.1 (best q.2 (TripleBatch.reports cap q))) = some b
  rw [old]
  rfl

def tryTriples (cap : Nat) (s : State) : Option Bool :=
  (TripleBatch.Geometry.candidates (candidates s)).findSome? fun p => tryPorts cap (s,p)

theorem tryTriples_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : tryTriples cap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨p,_,hit⟩ := List.exists_of_findSome?_eq_some out
  exact tryPorts_exact (q := (s,p)) small hit

theorem tryTriples_retains {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (old : TripleBatch.tryTriples cap s = some b) : tryTriples cap s = some b := by
  cases out : tryTriples cap s with
  | none =>
    obtain ⟨p,hit,prior⟩ := List.exists_of_findSome?_eq_some old
    have answer := tryPorts_retains (q := (s,p)) prior
    have absent := List.findSome?_eq_none_iff.mp out p hit
    rw [answer] at absent
    contradiction
  | some a =>
    have agreement : a = b := Bool.eq_iff_iff.mpr
      ((tryTriples_exact small out).trans (TripleBatch.tryTriples_exact small old).symm)
    exact congrArg some agreement

#print axioms table_count
#print axioms compatible_complete
#print axioms best_dominates
#print axioms best_exists_iff
#print axioms tryTriples_exact
#print axioms tryTriples_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleSubbatch
