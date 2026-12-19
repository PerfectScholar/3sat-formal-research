import ResidualChoiceFrontierTablesNative
import ResidualCofactorBlockNative

/-! Project private components to one shared interface before combining their constraints. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.BlockSummary

open Cslib.Logic.PL
open PhaseJoin.Cofactor

abbrev Query := Network × List Nat

def skeletonRow (t : Table) : Clause Nat := t.1.map fun v => (v,true)
def skeleton (ts : Network) : CNF Nat := ts.map skeletonRow
def hidden (q : Query) : List Nat := (names q.1).filter fun v => !q.2.contains v
def shape (q : Query) : Trim.Query := (skeleton q.1,hidden q)

def hits (b : List Nat) (t : Table) : Bool := t.1.any b.contains
def header (q : Query) : Network := q.1.filter fun t => !hits (hidden q) t
def localRows (q : Query) (b : List Nat) : Network := q.1.filter (hits b)
def blocks (cap : Nat) (q : Query) : List (List Nat) := Blocks.blocks cap (shape q)
def ready (cap : Nat) (q : Query) : Bool := Blocks.ready cap (shape q)

theorem mem_hidden {q : Query} {v : Nat} : v ∈ hidden q ↔ v ∈ names q.1 ∧ v ∉ q.2 := by
  simp [hidden]

theorem hits_iff {b : List Nat} {t : Table} : hits b t = true ↔ ∃ v ∈ t.1,v ∈ b := by
  simp [hits,List.any_eq_true]

private theorem header_scope {q : Query} {t : Table} (used : t ∈ header q) : t.1 ⊆ q.2 := by
  have ⟨ht,off⟩ := List.mem_filter.mp used
  intro v hv
  by_contra privateName
  have inside := mem_hidden.mpr ⟨mem_names.mpr ⟨t,ht,hv⟩,privateName⟩
  have on := hits_iff.mpr ⟨v,hv,inside⟩
  simp [on] at off

private theorem local_scope {q : Query} {b : List Nat} (closed : Blocks.Closed (shape q) b)
    {t : Table} (used : t ∈ localRows q b) : t.1 ⊆ q.2 ++ b := by
  have ⟨ht,on⟩ := List.mem_filter.mp used
  obtain ⟨u,hu,seen⟩ := hits_iff.mp on
  have near : skeletonRow t ∈ TwoTerminal.localRows (shape q).1 b := TwoTerminal.mem_local.mpr
    ⟨List.mem_map_of_mem ht,⟨(u,true),List.mem_map_of_mem hu,seen⟩⟩
  intro v hv
  apply List.mem_append.mpr
  by_cases shared : v ∈ q.2
  · exact Or.inl shared
  · have privateName : v ∈ hidden q := mem_hidden.mpr ⟨mem_names.mpr ⟨t,ht,hv⟩,shared⟩
    exact Or.inr (closed _ near (v,true) (List.mem_map_of_mem hv) privateName)

private theorem hides_disjoint {cap : Nat} {q : Query} {b : List Nat} (used : b ∈ blocks cap q) :
    ∀ v ∈ b,v ∉ q.2 := by
  intro v hv
  exact (mem_hidden.mp (Blocks.mem_active.mp (Blocks.block_scope used hv)).2).2

private theorem block_for {cap : Nat} {q : Query} {v : Nat} (h : v ∈ hidden q) :
    ∃ b ∈ blocks cap q,v ∈ b := by
  obtain ⟨t,ht,hv⟩ := mem_names.mp (mem_hidden.mp h).1
  have used : (v,true) ∈ skeletonRow t := List.mem_map_of_mem hv
  have present : v ∈ (shape q).1.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨skeletonRow t,List.mem_map_of_mem ht,true,used⟩)
  exact Blocks.block_cover (Blocks.mem_active.mpr ⟨present,h⟩)

def agrees (ns : List Nat) (a b : Assignment) : Prop := ∀ v ∈ ns,a v = b v

def check (ts : Network) (ns : List Nat) (w : Word) : Bool :=
  ts.all fun t => eval t (read ns w)

theorem check_iff {ts : Network} {ns : List Nat} {w : Word} :
    check ts ns w = true ↔ Holds ts (read ns w) := by
  simp [check,Holds,List.all_eq_true]

def profile (cap : Nat) (visible : List Nat) (b : List Nat) (ts : Network) : Table :=
  let ns := (visible ++ b).dedup
  let accepted := (samples cap ns).filter (check ts ns)
  (visible,(accepted.map fun w => visible.map (read ns w)).dedup)

theorem profile_exact {cap : Nat} {visible b : List Nat} {ts : Network}
    (fit : (visible++b).dedup.length ≤ cap) (within : ∀ t ∈ ts,t.1 ⊆ visible ++ b)
    (a : Assignment) :
    eval (profile cap visible b ts) a = true ↔ ∃ x, agrees visible x a ∧ Holds ts x := by
  let ns := (visible ++ b).dedup
  constructor
  · intro found
    obtain ⟨w,used,eq⟩ := List.mem_map.mp (List.mem_dedup.mp (List.contains_iff_mem.mp found))
    exact ⟨read ns w,List.map_inj_left.mp eq,check_iff.mp (List.mem_filter.mp used).2⟩
  · rintro ⟨x,same,valid⟩
    let w := ns.map x
    have on : check ts ns w = true := check_iff.mpr (fun t ht =>
      (eval_congr (fun v hv => read_map (List.mem_dedup.mpr (within t ht hv)))).trans (valid t ht))
    have eq : visible.map (read ns w) = visible.map a :=
      List.map_congr_left (fun v hv => (read_map (List.mem_dedup.mpr (List.mem_append_left _ hv))).trans (same v hv))
    exact List.contains_iff_mem.mpr (List.mem_dedup.mpr (List.mem_map.mpr ⟨w,
      List.mem_filter.mpr ⟨samples_include fit x,on⟩,eq⟩))

def profiles (sharedCap localCap : Nat) (q : Query) : Network :=
  (blocks localCap q).map fun b => profile (sharedCap+localCap) q.2 b (localRows q b)

def constraints (sharedCap localCap : Nat) (q : Query) : Network :=
  header q ++ profiles sharedCap localCap q

private theorem profile_fit {sharedCap localCap : Nat} {q : Query} {b : List Nat}
    (size : q.2.length ≤ sharedCap) (valid : ready localCap q = true)
    (hb : b ∈ blocks localCap q) : (q.2++b).dedup.length ≤ sharedCap+localCap := by
  have bound := (Blocks.ready_block valid hb).1
  exact (List.dedup_sublist _).length_le.trans (by simpa using Nat.add_le_add size bound)

theorem constraints_exact {sharedCap localCap : Nat} {q : Query}
    (size : q.2.length ≤ sharedCap) (valid : ready localCap q = true) (a : Assignment) :
    Holds (constraints sharedCap localCap q) a ↔ ∃ x, agrees q.2 x a ∧ Holds q.1 x := by
  classical
  constructor
  · intro checked
    let bs := blocks localCap q
    have realize (b : List Nat) (hb : b ∈ bs) :
        ∃ x, agrees q.2 x a ∧ Holds (localRows q b) x := by
      have listed : profile (sharedCap+localCap) q.2 b (localRows q b) ∈ constraints sharedCap localCap q :=
        List.mem_append_right _ (List.mem_map_of_mem hb)
      exact (profile_exact (profile_fit size valid hb) (fun _ h => local_scope (Blocks.ready_block valid hb).2 h) a).mp
        (checked _ listed)
    let patch (b : {b : List Nat // b ∈ bs}) : Assignment := Classical.choose (realize b.val b.property)
    let model (v : Nat) : Value :=
      if h : ∃ b : {b : List Nat // b ∈ bs},v ∈ b.val then patch (Classical.choose h) v else a v
    have onShared : agrees q.2 model a := by
      intro v hv
      have no : ¬∃ b : {b : List Nat // b ∈ bs},v ∈ b.val := by
        rintro ⟨b,hb⟩
        exact hides_disjoint b.property v hb hv
      simp only [model,dite_eq_right no]
    have onBlock (b : List Nat) (hb : b ∈ bs) (v : Nat) (hv : v ∈ b) : model v = patch ⟨b,hb⟩ v := by
      have hit : ∃ part : {b : List Nat // b ∈ bs},v ∈ part.val := ⟨⟨b,hb⟩,hv⟩
      have same : Classical.choose hit = (⟨b,hb⟩ : {b : List Nat // b ∈ bs}) :=
        Subtype.ext (Blocks.overlap_equal valid (Classical.choose hit).property hb (Classical.choose_spec hit) hv)
      simp only [model,dite_eq_left hit,same]
    refine ⟨model,onShared,?_⟩
    intro t ht
    cases crossing : hits (hidden q) t with
    | false =>
      have h : t ∈ header q := List.mem_filter.mpr ⟨ht,by simp [crossing]⟩
      exact (eval_congr (fun v hv => onShared v (header_scope h hv))).trans
        (checked t (List.mem_append_left _ h))
    | true =>
      obtain ⟨v,hv,privateName⟩ := hits_iff.mp crossing
      obtain ⟨b,hb,inBlock⟩ := block_for (cap := localCap) privateName
      have inRows : t ∈ localRows q b := List.mem_filter.mpr ⟨ht,hits_iff.mpr ⟨v,hv,inBlock⟩⟩
      have localModel := Classical.choose_spec (realize b hb)
      have compatible (w : Nat) (hw : w ∈ t.1) : model w = patch ⟨b,hb⟩ w := by
        rcases List.mem_append.mp (local_scope (Blocks.ready_block valid hb).2 inRows hw) with shared | privateName
        · exact (onShared w shared).trans (localModel.1 w shared).symm
        · exact onBlock b hb w privateName
      exact (eval_congr compatible).trans (localModel.2 t inRows)
  · rintro ⟨x,same,validAll⟩ t ht
    rcases List.mem_append.mp ht with outside | inside
    · exact (eval_congr (fun v hv => (same v (header_scope outside hv)).symm)).trans (validAll t (List.mem_filter.mp outside).1)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp inside
      exact (profile_exact (profile_fit size valid hb) (fun _ h => local_scope (Blocks.ready_block valid hb).2 h) a).mpr
        ⟨x,same,fun r hr => validAll r (List.mem_filter.mp hr).1⟩

def summary (sharedCap localCap : Nat) (q : Query) : Table :=
  (q.2,(samples sharedCap q.2).filter (check (constraints sharedCap localCap q) q.2))

private theorem constraints_scope {sharedCap localCap : Nat} {q : Query} {t : Table}
    (hit : t ∈ constraints sharedCap localCap q) : t.1 ⊆ q.2 := by
  rcases List.mem_append.mp hit with left | right
  · exact header_scope left
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp right
    exact fun _ h => h

theorem summary_exact {sharedCap localCap : Nat} {q : Query}
    (size : q.2.length ≤ sharedCap) (valid : ready localCap q = true) (a : Assignment) :
    eval (summary sharedCap localCap q) a = true ↔ ∃ x, agrees q.2 x a ∧ Holds q.1 x := by
  have equivalent : Holds (constraints sharedCap localCap q) (read q.2 (q.2.map a)) ↔
      Holds (constraints sharedCap localCap q) a := by
    constructor <;> intro h t ht
    · exact (eval_congr (fun _ hv => (read_map (constraints_scope ht hv)).symm)).trans (h t ht)
    · exact (eval_congr (fun _ hv => read_map (constraints_scope ht hv))).trans (h t ht)
  change ((samples sharedCap q.2).filter (check (constraints sharedCap localCap q) q.2)).contains
    (q.2.map a) = true ↔ _
  rw [List.contains_iff_mem,List.mem_filter]
  exact ((and_iff_right (samples_include size a)).trans (check_iff.trans equivalent)).trans
    (constraints_exact size valid a)

def guarded (sharedCap localCap : Nat) (q : Query) : Bool :=
  decide (q.2.length ≤ sharedCap) && ready localCap q

def compile (sharedCap localCap : Nat) (q : Query) : Option Table :=
  if guarded sharedCap localCap q then some (summary sharedCap localCap q) else none

theorem compile_exact {sharedCap localCap : Nat} {q : Query} {t : Table}
    (picked : compile sharedCap localCap q = some t) (a : Assignment) :
    eval t a = true ↔ ∃ x, agrees q.2 x a ∧ Holds q.1 x := by
  unfold compile at picked
  split at picked
  · rename_i passes
    cases picked
    have bounds := Bool.and_eq_true_iff.mp passes
    exact summary_exact (of_decide_eq_true bounds.1) bounds.2 a
  · contradiction

def choices (sharedCap : Nat) (ts : Network) : List (List Nat) :=
  ConsequenceClosure.shortWords (names ts) sharedCap

def findSummary (sharedCap localCap : Nat) (ts : Network) : Option Table :=
  ((choices sharedCap ts).find? (fun b => guarded sharedCap localCap (ts,b))).bind
    (fun b => compile sharedCap localCap (ts,b))

theorem findSummary_iff {sharedCap localCap : Nat} {ts : Network} :
    (∃ t, findSummary sharedCap localCap ts = some t) ↔
      ∃ b : List Nat,b ⊆ names ts ∧ b.length ≤ sharedCap ∧ ready localCap (ts,b) = true := by
  constructor
  · rintro ⟨t,hit⟩
    obtain ⟨b,found,_⟩ := Option.bind_eq_some_iff.mp hit
    have ⟨small,sub⟩ := ConsequenceClosure.mem_shortWords.mp (List.mem_of_find?_eq_some found)
    have check : guarded sharedCap localCap (ts,b) = true :=
      List.find?_some (p := fun b => guarded sharedCap localCap (ts,b)) found
    exact ⟨b,sub,small,(Bool.and_eq_true_iff.mp check).2⟩
  · rintro ⟨b,sub,small,good⟩
    have listed : b ∈ choices sharedCap ts := ConsequenceClosure.mem_shortWords.mpr ⟨small,sub⟩
    have yes : guarded sharedCap localCap (ts,b) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true small,good⟩
    cases found : (choices sharedCap ts).find? (fun c => guarded sharedCap localCap (ts,c)) with
    | none => exact ((List.find?_eq_none.mp found) b listed yes).elim
    | some c =>
      have ok : guarded sharedCap localCap (ts,c) = true :=
        List.find?_some (p := fun c => guarded sharedCap localCap (ts,c)) found
      exact ⟨summary sharedCap localCap (ts,c),by simp [findSummary,found,compile,ok]⟩

def decideBlocks (sharedCap localCap : Nat) (ts : Network) : Option Bool :=
  (findSummary sharedCap localCap ts).map (fun t => !t.2.isEmpty)

theorem decideBlocks_total {sharedCap localCap : Nat} {ts : Network} :
    (∃ v, decideBlocks sharedCap localCap ts = some v) ↔
      ∃ b : List Nat,b ⊆ names ts ∧ b.length ≤ sharedCap ∧ ready localCap (ts,b) = true := by
  rw [← findSummary_iff (sharedCap := sharedCap) (localCap := localCap) (ts := ts)]
  constructor
  · rintro ⟨v,found⟩
    obtain ⟨t,compiled,_⟩ := Option.map_eq_some_iff.mp found
    exact ⟨t,compiled⟩
  · rintro ⟨t,compiled⟩
    exact ⟨!t.2.isEmpty,by simp [decideBlocks,compiled]⟩

theorem summary_rows_bound (sharedCap localCap : Nat) (q : Query) :
    (summary sharedCap localCap q).2.length < 3^(sharedCap+1) := by
  have count (k : Nat) : (ConsequenceClosure.shortWords palette k).length < 3^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [ConsequenceClosure.length_shortWords_succ,pow_succ]
      change 1+3*(ConsequenceClosure.shortWords palette k).length < 3^(k+1)*3
      omega
  have short : (summary sharedCap localCap q).2.length ≤ (samples sharedCap q.2).length := List.length_filter_le ..
  exact (short.trans (List.length_filter_le ..)).trans_lt (count sharedCap)

theorem decideBlocks_exact {sharedCap localCap : Nat} {ts : Network} {verdict : Bool}
    (hit : decideBlocks sharedCap localCap ts = some verdict) : verdict = true ↔ Sat ts := by
  obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨b,_,compiled⟩ := Option.bind_eq_some_iff.mp found
  have shape : t = summary sharedCap localCap (ts,b) ∧ guarded sharedCap localCap (ts,b) = true := by
    unfold compile at compiled
    split at compiled
    · exact ⟨(Option.some.inj compiled).symm,by assumption⟩
    · contradiction
  constructor
  · intro nonempty
    have present : t.2.isEmpty = false := by simpa using nonempty
    obtain ⟨w,used⟩ := List.isEmpty_eq_false_iff_exists_mem.mp present
    have accepted := check_iff.mp (List.mem_filter.mp (shape.1 ▸ used)).2
    have bounds := Bool.and_eq_true_iff.mp shape.2
    obtain ⟨x,_,valid⟩ := (constraints_exact (of_decide_eq_true bounds.1) bounds.2 (read b w)).mp accepted
    exact ⟨x,valid⟩
  · rintro ⟨a,valid⟩
    have yes : t.1.map a ∈ t.2 := List.contains_iff_mem.mp ((compile_exact compiled a).mpr ⟨a,fun _ _ => rfl,valid⟩)
    simpa using (List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,yes⟩ : t.2.isEmpty = false)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.BlockSummary
