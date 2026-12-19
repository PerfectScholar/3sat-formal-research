import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverPairNative

/-! Realize a positive CNF and a binary consistency formula by the
short consequences of a binary background and one disjunction. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Realization

open Cslib.Logic.PL Cslib.Complexity
open Shortening (Lit Binary)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 1400000

abbrev Input := CNF Nat × CNF Nat
abbrev Assignment := Nat → Bool
abbrev Entry := List Nat × Nat

def coord (x : Nat) : Nat := 3*x
def trigger (k : Nat) : Nat := 3*k+1
def flag (i k : Nat) : Nat := 3*Nat.pair i k+2

def pool (p : Input) : List Nat := (p.1 ++ p.2).distinctVars

def sample (zs : List Nat) (x : Nat) : Bool := !zs.contains x

def seeds (p : Input) : List (List Nat) :=
  (PairProjectionSupport.lists 6 (pool p)).filter (fun zs => p.1.eval (sample zs))

def stages (p : Input) : Nat := 4*(seeds p).length

def entries (p : Input) : List Entry :=
  (seeds p).zipIdx.flatMap fun e => (List.range 4).map fun c => (e.1,4*e.2+c)

theorem mem_entries {p : Input} {e : Entry} :
    e ∈ entries p ↔ ∃ j c : Nat, (seeds p)[j]? = some e.1 ∧ c < 4 ∧ e.2 = 4*j+c := by
  constructor
  · intro used
    obtain ⟨s,hs,block⟩ := List.mem_flatMap.mp used
    obtain ⟨c,hc,shape⟩ := List.mem_map.mp block
    rcases e with ⟨mask,k⟩
    simp only [Prod.mk.injEq] at shape
    exact ⟨s.2,c,by rw [← shape.1]; exact List.mem_zipIdx_iff_getElem?.mp hs,
      List.mem_range.mp hc,shape.2.symm⟩
  · rintro ⟨j,c,seed,small,where_⟩
    exact List.mem_flatMap.mpr ⟨(e.1,j),List.mem_zipIdx_iff_getElem?.mpr seed,
      List.mem_map.mpr ⟨c,List.mem_range.mpr small,Prod.ext rfl where_.symm⟩⟩

theorem entry_stage {p : Input} {e : Entry} (used : e ∈ entries p) : e.2 < stages p := by
  obtain ⟨j,c,hit,small,number⟩ := mem_entries.mp used
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  unfold stages
  omega

theorem entry_seed {p : Input} {e : Entry} (used : e ∈ entries p) : e.1 ∈ seeds p := by
  obtain ⟨_,_,h,_,_⟩ := mem_entries.mp used
  exact List.mem_of_getElem? h

theorem entry_unique {p : Input} {e e' : Entry} (left : e ∈ entries p) (right : e' ∈ entries p)
    (same : e.2 = e'.2) : e = e' := by
  obtain ⟨j,c,hj,hc,ej⟩ := mem_entries.mp left
  obtain ⟨j',c',hj',hc',ej'⟩ := mem_entries.mp right
  have equal : j = j' := by omega
  subst j'
  exact Prod.ext (Option.some.inj (hj.symm.trans hj')) same

def linkAt (p : Input) (i : Nat) : Clause Nat := (p.2[i]?).getD []

def flags (p : Input) : List (Nat × Nat) :=
  (List.range p.2.length).flatMap fun i => (List.range (stages p+1)).map fun k => (i,k)

theorem mem_flags {p : Input} {i k : Nat} :
    (i,k) ∈ flags p ↔ i < p.2.length ∧ k ≤ stages p := by
  simp [flags,List.mem_flatMap,List.mem_map]

def names (p : Input) : List Nat :=
  ((pool p).map coord ++ (List.range (stages p)).map trigger) ++
    (flags p).map fun q => flag q.1 q.2

theorem coord_in_pool {p : Input} {d : Clause Nat} {l : Lit} (row : d ∈ p.1 ++ p.2)
    (used : l ∈ d) : l.1 ∈ pool p :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨d,row,l.2,used⟩)

theorem linkAt_mem {p : Input} {i : Nat} (hi : i < p.2.length) : linkAt p i ∈ p.2 := by
  simp [linkAt,hi]

theorem coord_in_names {p : Input} {u : Nat} (used : u ∈ pool p) : coord u ∈ names p :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem used))

theorem trigger_in_names {p : Input} {k : Nat} (used : k < stages p) : trigger k ∈ names p :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr used)))

theorem flag_in_names {p : Input} {i k : Nat} (hi : i < p.2.length) (hk : k ≤ stages p) : flag i k ∈ names p :=
  List.mem_append_right _ (List.mem_map_of_mem (mem_flags.mpr ⟨hi,hk⟩))

theorem names_cases {p : Input} {v : Nat} (used : v ∈ names p) :
    (∃ x ∈ pool p,v = coord x) ∨ (∃ k < stages p,v = trigger k) ∨
      (∃ i < p.2.length, ∃ k ≤ stages p,v = flag i k) := by
  rcases List.mem_append.mp used with left | right
  · rcases List.mem_append.mp left with occurrence | active
    · obtain ⟨x,hx,shape⟩ := List.mem_map.mp occurrence
      exact .inl ⟨x,hx,shape.symm⟩
    · obtain ⟨k,hk,shape⟩ := List.mem_map.mp active
      exact .inr (.inl ⟨k,List.mem_range.mp hk,shape.symm⟩)
  · obtain ⟨⟨i,k⟩,hk,shape⟩ := List.mem_map.mp right
    exact .inr (.inr ⟨i,(mem_flags.mp hk).1,k,(mem_flags.mp hk).2,shape.symm⟩)

def prefixValue (p : Input) (a : Assignment) (j i k : Nat) : Bool :=
  decide (j < k) && !(linkAt p i).eval a

def state (p : Input) (a : Assignment) (active : Option Nat) (v : Nat) : Bool :=
  if v%3 = 0 then a (v/3)
  else if v%3 = 1 then active == some (v/3)
  else match active with
    | none => false
    | some j => let q := Nat.unpair (v/3); prefixValue p a j q.1 q.2

theorem state_coord (p : Input) (a : Assignment) (active : Option Nat) (x : Nat) :
    state p a active (coord x) = a x := by
  have rem : coord x % 3 = 0 := by unfold coord; omega
  have quo : coord x / 3 = x := by unfold coord; omega
  simp [state,rem,quo]

theorem state_trigger (p : Input) (a : Assignment) (active : Option Nat) (k : Nat) :
    state p a active (trigger k) = (active == some k) := by
  have rem : trigger k % 3 = 1 := by unfold trigger; omega
  have quo : trigger k / 3 = k := by unfold trigger; omega
  simp [state,rem,quo]

theorem state_flag (p : Input) (a : Assignment) (active : Option Nat) (i k : Nat) :
    state p a active (flag i k) = (match active with | none => false | some j => prefixValue p a j i k) := by
  have rem : flag i k % 3 = 2 := by unfold flag; omega
  have quo : flag i k / 3 = Nat.pair i k := by unfold flag; omega
  cases active <;> simp [state,rem,quo,Nat.unpair_pair]

def payload (p : Input) (e : Entry) : Clause Nat :=
  ((pool p).map fun u => (coord u,sample e.1 u)) ++
    (flags p).map fun q => (flag q.1 q.2,prefixValue p (sample e.1) e.2 q.1 q.2)

def taut (v : Nat) : Clause Nat := [(v,false),(v,true)]

def background (p : Input) : CNF Nat :=
  (names p).map taut ++ (entries p).flatMap fun e => (payload p e).map fun l => [(trigger e.2,false),l]

def wide (p : Input) : Clause Nat := (entries p).map fun e => (trigger e.2,true)

theorem payload_shape {p : Input} {e : Entry} {l : Lit} (used : l ∈ payload p e) :
    (∃ u ∈ pool p,l = (coord u,sample e.1 u)) ∨
      (∃ i < p.2.length, ∃ k ≤ stages p,l = (flag i k,prefixValue p (sample e.1) e.2 i k)) := by
  rcases List.mem_append.mp used with left | right
  · obtain ⟨u,hu,shape⟩ := List.mem_map.mp left
    exact .inl ⟨u,hu,shape.symm⟩
  · obtain ⟨⟨i,k⟩,hu,shape⟩ := List.mem_map.mp right
    exact .inr ⟨i,(mem_flags.mp hu).1,k,(mem_flags.mp hu).2,shape.symm⟩

theorem background_thin (p : Input) : Binary (background p) := by
  intro r used
  rcases List.mem_append.mp used with tauts | blocks
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp tauts
    exact le_rfl
  · obtain ⟨e,_,inside⟩ := List.mem_flatMap.mp blocks
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp inside
    exact le_rfl

theorem names_exact {p : Input} {v : Nat} :
    v ∈ (background p ++ [wide p]).distinctVars ↔ v ∈ names p := by
  constructor
  · intro used
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
    rcases List.mem_append.mp hr with left | right
    · rcases List.mem_append.mp left with tauts | blocks
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp tauts
        rcases List.mem_cons.mp hb with first | rest
        · have key : v = u := congrArg Prod.fst first
          simpa only [key] using hu
        · have key : v = u := congrArg Prod.fst (List.mem_singleton.mp rest)
          simpa only [key] using hu
      · obtain ⟨e,he,part⟩ := List.mem_flatMap.mp blocks
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp part
        rcases List.mem_cons.mp hb with same | good
        · have key : v = trigger e.2 := congrArg Prod.fst same
          rw [key]
          exact trigger_in_names (entry_stage he)
        · have key : v = l.1 := congrArg Prod.fst (List.mem_singleton.mp good)
          rw [key]
          rcases payload_shape hl with ⟨u,hu,eq⟩ | ⟨i,hi,k,hk,eq⟩
          · rw [eq]; exact coord_in_names hu
          · rw [eq]; exact flag_in_names hi hk
    · obtain rfl := List.mem_singleton.mp right
      obtain ⟨e,he,eq⟩ := List.mem_map.mp hb
      have key : v = trigger e.2 := congrArg Prod.fst eq.symm
      rw [key]
      exact trigger_in_names (entry_stage he)
  · intro used
    apply CNF.mem_distinctVars.mpr
    exact CNF.mem_vars.mpr ⟨taut v,List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem used)),
      false,List.mem_cons_self⟩

theorem state_background (p : Input) (a : Assignment) (active : Option Entry)
    (valid : ∀ e ∈ active, e ∈ entries p ∧ a = sample e.1) :
    (background p).eval (state p a (active.map Prod.snd)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with tauts | blocks
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp tauts
    cases h : state p a (Option.map Prod.snd active) v
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),by simp [taut],h⟩
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),by simp [taut],h⟩
  · obtain ⟨e,he,part⟩ := List.mem_flatMap.mp blocks
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp part
    let current := active.map Prod.snd
    by_cases on : current = some e.2
    · have chosen : active = some e := by
        cases h : active with
        | none => simp [current,h] at on
        | some e' =>
          have idx : e'.2 = e.2 := by simpa [current,h] using on
          have membership : e' ∈ active := by simp [h]
          rw [entry_unique (valid e' membership).1 he idx]
      have same := (valid e (by simp [chosen])).2
      apply (Clause.eval_eq_true_iff ..).mpr
      refine ⟨l,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
      change state p a current l.1 = l.2
      rcases payload_shape hl with ⟨u,_,rfl⟩ | ⟨i,_,k,_,rfl⟩
      · rw [state_coord,same]
      · rw [state_flag,on,same]
    · apply (Clause.eval_eq_true_iff ..).mpr
      refine ⟨(trigger e.2,false),List.mem_cons_self,?_⟩
      change state p a current (trigger e.2) = false
      rw [state_trigger,beq_eq_false_iff_ne.mpr on]

theorem inactive_background (p : Input) (a : Assignment) : (background p).eval (state p a none) = true :=
  state_background p a none (by simp)

theorem active_model {p : Input} {e : Entry} (used : e ∈ entries p) :
    (background p ++ [wide p]).eval (state p (sample e.1) (some e.2)) = true := by
  rw [CNF.eval_append,Bool.and_eq_true]
  constructor
  · apply state_background p _ (some e)
    intro t ht
    have eq : e = t := by simpa using ht
    subst t
    exact ⟨used,rfl⟩
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(trigger e.2,true),List.mem_map_of_mem used,by simp [state_trigger]⟩

theorem selected {p : Input} {a : Assignment} (base : (background p).eval a = true)
    (active : (wide p).eval a = true) :
    ∃ e ∈ entries p, a (trigger e.2) = true ∧ ∀ l ∈ payload p e, a l.1 = l.2 := by
  obtain ⟨t,ht,on⟩ := (Clause.eval_eq_true_iff ..).mp active
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  refine ⟨e,he,on,fun l hl => ?_⟩
  have clause : [(trigger e.2,false),l] ∈ background p :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,List.mem_map_of_mem hl⟩)
  have good := (CNF.eval_eq_true_iff ..).mp base _ clause
  obtain ⟨q,hq,truth⟩ := (Clause.eval_eq_true_iff ..).mp good
  rcases List.mem_cons.mp hq with first | second
  · subst q; simp [on] at truth
  · obtain rfl := List.mem_singleton.mp second
    exact truth

theorem selected_coord {p : Input} {a : Assignment} {e : Entry} (values : ∀ l ∈ payload p e,a l.1 = l.2)
    {u : Nat} (used : u ∈ pool p) : a (coord u) = sample e.1 u :=
  values _ (List.mem_append_left _ (List.mem_map_of_mem used))

theorem selected_flag {p : Input} {a : Assignment} {e : Entry} (values : ∀ l ∈ payload p e,a l.1 = l.2)
    {i k : Nat} (hi : i < p.2.length) (hk : k ≤ stages p) :
    a (flag i k) = prefixValue p (sample e.1) e.2 i k :=
  values _ (List.mem_append_right _ (List.mem_map_of_mem (mem_flags.mpr ⟨hi,hk⟩)))

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Realization
