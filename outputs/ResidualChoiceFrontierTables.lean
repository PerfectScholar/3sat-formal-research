import ResidualChoiceTernaryTableRun

/-! Join overlapping finite tables while retaining only the names still used by later factors. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables

open Cslib.Logic.PL
open ConsequenceClosure (shortWords mem_shortWords)

abbrev Value := Option Bool
abbrev Word := List Value
abbrev Table := List Nat × List Word
abbrev Network := List Table
abbrev Assignment := Nat → Value
abbrev Step := Table × Table × List Nat

def palette : Word := [none,some false,some true]

def eval (t : Table) (a : Assignment) : Bool := t.2.contains (t.1.map a)
def Holds (ts : Network) (a : Assignment) : Prop := ∀ t ∈ ts,eval t a = true
def Sat (ts : Network) : Prop := ∃ a : Assignment,Holds ts a

def names (ts : Network) : List Nat := (ts.flatMap Prod.fst).dedup

theorem mem_names {ts : Network} {v : Nat} : v ∈ names ts ↔ ∃ t ∈ ts,v ∈ t.1 := by
  simp [names,List.mem_flatMap]

theorem eval_congr {t : Table} {a b : Assignment} (same : ∀ v ∈ t.1,a v = b v) :
    eval t a = eval t b := by
  unfold eval
  rw [List.map_congr_left same]

def scope (p : Step) : List Nat := (p.1.1 ++ p.2.1.1).dedup
def kept (p : Step) : List Nat := (scope p).filter p.2.2.contains

theorem mem_scope {p : Step} {v : Nat} : v ∈ scope p ↔ v ∈ p.1.1 ∨ v ∈ p.2.1.1 := by
  simp [scope]

theorem mem_kept {p : Step} {v : Nat} : v ∈ kept p ↔ v ∈ scope p ∧ v ∈ p.2.2 := by
  simp [kept]

def read (ns : List Nat) (w : Word) (v : Nat) : Value :=
  ((ns.zipIdx).find? (fun p => p.1 == v)).elim none (fun p => w.getD p.2 none)

theorem read_map {ns : List Nat} {a : Assignment} {v : Nat} (used : v ∈ ns) :
    read ns (ns.map a) v = a v := by
  unfold read
  cases hit : ns.zipIdx.find? (fun p => p.1 == v) with
  | none =>
    obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp used
    have live : (v,i) ∈ ns.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr loc
    exact ((List.find?_eq_none.mp hit) (v,i) live (by simp)).elim
  | some entry =>
    obtain ⟨x,i⟩ := entry
    have passed : (x == v) = true := List.find?_some (p := fun p : Nat × Nat => p.1 == v) hit
    have name : x = v := beq_iff_eq.mp passed
    have loc := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
    simp [List.getD,List.getElem?_map,loc,name]

def samples (cap : Nat) (ns : List Nat) : List Word :=
  (shortWords palette cap).filter fun w => w.length == ns.length

theorem samples_include {cap : Nat} {ns : List Nat} (fits : ns.length ≤ cap) (a : Assignment) :
    ns.map a ∈ samples cap ns := by
  apply List.mem_filter.mpr
  refine ⟨mem_shortWords.mpr ⟨by simpa using fits,?_⟩,by simp⟩
  intro x hx
  cases x with
  | none => simp [palette]
  | some bit => cases bit <;> simp [palette]

def accepted (p : Step) (w : Word) : Bool :=
  eval p.1 (read (scope p) w) && eval p.2.1 (read (scope p) w)

def reduce (cap : Nat) (p : Step) : Table :=
  (kept p,(((samples (cap+3) (scope p)).filter (accepted p)).map
    (fun w => (kept p).map (read (scope p) w))).dedup)

def permits (cap : Nat) (p : Step) : Bool :=
  decide ((scope p).length ≤ cap+3) && decide ((kept p).length ≤ cap)

def step (cap : Nat) (p : Step) : Option Table :=
  if permits cap p then some (reduce cap p) else none

private theorem eval_reduce_from {cap : Nat} {p : Step} (fits : (scope p).length ≤ cap+3)
    {a : Assignment} (left : eval p.1 a = true) (right : eval p.2.1 a = true) :
    eval (reduce cap p) a = true := by
  have first : eval p.1 (read (scope p) ((scope p).map a)) = true :=
    (eval_congr (t := p.1) (fun _ hv => read_map (mem_scope.mpr (Or.inl hv)))).trans left
  have next : eval p.2.1 (read (scope p) ((scope p).map a)) = true :=
    (eval_congr (t := p.2.1) (fun _ hv => read_map (mem_scope.mpr (Or.inr hv)))).trans right
  apply List.contains_iff_mem.mpr
  apply List.mem_dedup.mpr
  refine List.mem_map.mpr ⟨(scope p).map a,List.mem_filter.mpr
    ⟨samples_include fits a,Bool.and_eq_true_iff.mpr ⟨first,next⟩⟩,?_⟩
  exact List.map_congr_left fun v hv => read_map (mem_kept.mp hv).1

private theorem eval_reduce_to {cap : Nat} {p : Step} {a : Assignment}
    (found : eval (reduce cap p) a = true) :
    ∃ w : Word, accepted p w = true ∧ ∀ v ∈ kept p, read (scope p) w v = a v := by
  obtain ⟨w,listed,same⟩ := List.mem_map.mp (List.mem_dedup.mp (List.contains_iff_mem.mp found))
  exact ⟨w,(List.mem_filter.mp listed).2,(List.map_inj_left.mp same)⟩

theorem step_sat {cap : Nat} {a b next : Table} {rest : Network}
    (found : step cap (a,b,names rest) = some next) : Sat (a :: b :: rest) ↔ Sat (next :: rest) := by
  let p : Step := (a,b,names rest)
  change step cap p = some next at found
  have budget : permits cap p = true := by
    by_contra no
    simp only [step,ite_eq_right no] at found
    contradiction
  have same : reduce cap p = next := Option.some.inj (by simpa only [step,budget,ite_true] using found)
  have fits : (scope p).length ≤ cap+3 := of_decide_eq_true (Bool.and_eq_true_iff.mp budget).1
  constructor
  · rintro ⟨w,all⟩
    refine ⟨w,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · rw [← same]
      exact eval_reduce_from fits (all a List.mem_cons_self) (all b (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact all t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail))
  · rintro ⟨w,all⟩
    have table := all next List.mem_cons_self
    rw [← same] at table
    obtain ⟨bits,signed,shared⟩ := eval_reduce_to table
    let x (v : Nat) := if (scope p).contains v then read (scope p) bits v else w v
    have atScope {v : Nat} (seen : v ∈ scope p) : x v = read (scope p) bits v := by
      simp [x,seen]
    have saved (t : Table) (ht : t ∈ rest) : eval t x = true := by
      have agree (v : Nat) (hv : v ∈ t.1) : x v = w v := by
        by_cases here : v ∈ scope p
        · exact (atScope here).trans (shared v (mem_kept.mpr ⟨here,mem_names.mpr ⟨t,ht,hv⟩⟩))
        · simp [x,here]
      exact (eval_congr agree).trans (all t (List.mem_cons_of_mem _ ht))
    refine ⟨x,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · exact (eval_congr (fun _ hv => atScope (mem_scope.mpr (Or.inl hv)))).trans (Bool.and_eq_true_iff.mp signed).1
    · rcases List.mem_cons.mp tail with rfl | later
      · exact (eval_congr (fun _ hv => atScope (mem_scope.mpr (Or.inr hv)))).trans (Bool.and_eq_true_iff.mp signed).2
      · exact saved t later

theorem reduce_scope {cap : Nat} {p : Step} : (reduce cap p).1 ⊆ p.2.2 :=
  fun _ h => (mem_kept.mp h).2

theorem reduce_words {cap : Nat} {p : Step} (fits : (kept p).length ≤ cap) :
    (reduce cap p).2 ⊆ shortWords palette cap := by
  intro w hw
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hw)
  apply mem_shortWords.mpr
  refine ⟨by simpa using fits,?_⟩
  intro x hx
  cases x with
  | none => simp [palette]
  | some bit => cases bit <;> simp [palette]

theorem reduce_row_count {cap : Nat} {p : Step} (fits : (kept p).length ≤ cap) :
    (reduce cap p).2.length ≤ (shortWords palette cap).length :=
  (List.nodup_dedup _).length_le_of_subset (reduce_words fits)

def annotations (ts : Network) : List (Table × List Nat) :=
  ts.zipIdx.map fun p => (p.1,names (ts.drop (p.2+1)))

theorem annotations_cons (t : Table) (ts : Network) :
    annotations (t::ts) = (t,names ts) :: annotations ts := by
  simp [annotations,List.zipIdx_cons,List.zipIdx_succ,List.map_map,Function.comp_def]

def advance (cap : Nat) (soFar : Option Table) (later : Table × List Nat) : Option Table :=
  soFar.bind fun t => step cap (t,later)

def collect (cap : Nat) (t : Table) (ts : Network) : Option Table :=
  (annotations ts).foldl (advance cap) (some t)

private theorem advances_none (cap : Nat) (xs : List (Table × List Nat)) :
    xs.foldl (advance cap) none = none := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => exact ih

theorem collect_cons (cap : Nat) (front t : Table) (ts : Network) :
    collect cap front (t :: ts) =
      (step cap (front,t,names ts)).bind fun s => collect cap s ts := by
  unfold collect
  rw [annotations_cons,List.foldl_cons]
  cases h : step cap (front,t,names ts) <;> simp [advance,h,advances_none]

theorem collect_sat {cap : Nat} {ts : Network} {front out : Table}
    (found : collect cap front ts = some out) : Sat (front :: ts) ↔ Sat [out] := by
  induction ts generalizing front with
  | nil =>
    have eq : front = out := Option.some.inj found
    rw [eq]
  | cons t ts ih =>
    rw [collect_cons] at found
    cases once : step cap (front,t,names ts) with
    | none => simp [once] at found
    | some next =>
      have rest : collect cap next ts = some out := by simpa [once] using found
      exact (step_sat once).trans (ih rest)

theorem collect_closed {cap : Nat} {ts : Network} {front out : Table}
    (found : collect cap front ts = some out) (starting : front.1 ⊆ names ts) : out.1 = [] := by
  induction ts generalizing front with
  | nil =>
    have eq : front = out := Option.some.inj found
    exact eq ▸ List.eq_nil_of_subset_nil starting
  | cons t ts ih =>
    rw [collect_cons] at found
    cases once : step cap (front,t,names ts) with
    | none => simp [once] at found
    | some next =>
      have shape : reduce cap (front,t,names ts) = next := by unfold step at once; split at once <;> simp_all
      have rest : collect cap next ts = some out := by simpa [once] using found
      exact ih rest (shape ▸ reduce_scope)

def unit : Table := ([],[[]])

def decideTables (cap : Nat) (ts : Network) : Option Bool :=
  (collect cap unit ts).map (fun t => eval t (fun _ => none))

theorem decideTables_exact {cap : Nat} {ts : Network} {b : Bool} (out : decideTables cap ts = some b) :
    b = true ↔ Sat ts := by
  obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp out
  have closed := collect_closed found (List.nil_subset _)
  have same (w : Assignment) : eval t w = eval t (fun _ => none) :=
    eval_congr (fun _ hv => (List.not_mem_nil (closed ▸ hv)).elim)
  have sat : Sat [t] ↔ eval t (fun _ => none) = true := by
    constructor
    · rintro ⟨a,all⟩
      exact (same a).symm.trans (all _ List.mem_cons_self)
    · exact fun good => ⟨fun _ => none,fun s hs => (List.mem_singleton.mp hs).symm ▸ good⟩
  have source : Sat (unit :: ts) ↔ Sat ts := by
    constructor
    · exact fun ⟨a,all⟩ => ⟨a,fun s hs => all s (List.mem_cons_of_mem _ hs)⟩
    · rintro ⟨a,all⟩
      refine ⟨a,fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · rfl
      · exact all s hs
  exact sat.symm.trans ((collect_sat found).symm.trans source)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables
