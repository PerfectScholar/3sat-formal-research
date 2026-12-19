import ResidualFourCubeSeparatorNative

/-! Discover bounded recursive separator plans before materializing any binary tables. -/
namespace CanonicalResidual.FourCube.RecursiveSeparator

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits)
open Unate (Phases)
open Guarded (Query)
open _root_.CanonicalResidual.FourCube.Separator (restricted)

abbrev Entry (A : Type) := List Nat × A
abbrev Packet (A : Type) := Bool × List (Option (Entry A))
abbrev Cut (A : Type) := Nat × Packet A × Packet A
abbrev Node (L A : Type) := Option L × Option (Cut A)

def Skeleton : Nat → Type
  | 0 => Phases
  | k+1 => Node Phases (Skeleton k)

def Program : Nat → Type
  | 0 => ComponentFrames.Table
  | k+1 => Node ComponentFrames.Table (Program k)

def collect {A : Type} (next : Phases → Option A) (input : ComponentFrames.Input) : Packet A :=
  (ComponentFrames.noEmpty (ComponentFrames.frame input.1),
    input.2.map (fun p => (next p).map (fun x => (Unate.names p,x))))

def complete {A : Type} (p : Packet A) : Bool := p.2.all Option.isSome

def cuts {A : Type} (next : Phases → Option A) (p : Phases) : List (Cut A) :=
  (Separator.candidates p).map (fun t => (t.1,collect next t.2.1,collect next t.2.2))

def good {A : Type} (p : Cut A) : Bool := complete p.2.1 && complete p.2.2

def findCut {A : Type} (next : Phases → Option A) (p : Phases) : Option (Cut A) :=
  (cuts next p).find? good

def discover : (k : Nat) → Phases → Option (Skeleton k)
  | 0,p => if PackedCover.room (ComponentFrames.localInput p) then some p else none
  | k+1,p =>
    if PackedCover.room (ComponentFrames.localInput p) then some (some p,none)
    else (findCut (discover k) p).map (fun cut => (none,some cut))

def mapPacket {A B : Type} (f : A → B) (p : Packet A) : Packet B :=
  (p.1,p.2.map (fun z => z.map (fun t => (t.1,f t.2))))

def mapCut {A B : Type} (f : A → B) (p : Cut A) : Cut B :=
  (p.1,mapPacket f p.2.1,mapPacket f p.2.2)

def materialize : (k : Nat) → Skeleton k → Program k
  | 0,p => ComponentFrames.table p
  | k+1,p => (p.1.map ComponentFrames.table,p.2.map (mapCut (materialize k)))

def checkPacket {A : Type} (check : A → Clause Nat → Bool) (p : Packet A) (pins : Clause Nat) : Bool :=
  p.1 && (ComponentFrames.consistent pins &&
    p.2.all (fun t => t.elim false (fun u => check u.2 (ComponentFrames.clip u.1 pins))))

def checkCut {A : Type} (check : A → Clause Nat → Bool) (cut : Cut A) (pins : Clause Nat) : Bool :=
  checkPacket check cut.2.1 ((cut.1,false)::pins) || checkPacket check cut.2.2 ((cut.1,true)::pins)

def evaluate : (k : Nat) → Program k → Clause Nat → Bool
  | 0,p,pins => ComponentFrames.localCheck p pins
  | k+1,p,pins =>
    match p.1 with
    | some table => ComponentFrames.localCheck table pins
    | none => p.2.elim false (fun cut => checkCut (evaluate k) cut pins)

theorem complete_iff {A : Type} {next : Phases → Option A} {input : ComponentFrames.Input} :
    complete (collect next input) = true ↔ ∀ p ∈ input.2,∃ t,next p = some t := by
  simp only [complete,collect,List.all_eq_true,List.forall_mem_map]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  cases e : next p <;> simp

theorem cut_selected {A : Type} {next : Phases → Option A} {p : Phases} {cut : Cut A}
    (found : findCut next p = some cut) :
    ∃ v ∈ (Component.union p).distinctVars,
      cut = (v,collect next (Separator.after p v false),collect next (Separator.after p v true)) ∧ good cut = true := by
  have admissible : good cut = true := List.find?_some (p := good) found
  have used : cut ∈ cuts next p := List.mem_of_find?_eq_some found
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact ⟨v,hv,rfl,admissible⟩

theorem find_exists {A : Type} {next : Phases → Option A} {p : Phases} {v : Nat}
    (live : v ∈ (Component.union p).distinctVars)
    (lo : complete (collect next (Separator.after p v false)) = true)
    (hi : complete (collect next (Separator.after p v true)) = true) :
    ∃ c,findCut next p = some c := by
  cases e : findCut next p with
  | some c => exact ⟨c,rfl⟩
  | none =>
    have used : (v,collect next (Separator.after p v false),collect next (Separator.after p v true))
        ∈ cuts next p := List.mem_map_of_mem (List.mem_map_of_mem live)
    exact ((List.find?_eq_none.mp e) _ used (Bool.and_eq_true_iff.mpr ⟨lo,hi⟩)).elim

theorem discovered_of_cut {k : Nat} {p : Phases} {v : Nat}
    (live : v ∈ (Component.union p).distinctVars)
    (lo : complete (collect (discover k) (Separator.after p v false)) = true)
    (hi : complete (collect (discover k) (Separator.after p v true)) = true) :
    ∃ a,discover (k+1) p = some a := by
  obtain ⟨cut,hit⟩ := find_exists live lo hi
  by_cases room : PackedCover.room (ComponentFrames.localInput p) = true
  · exact ⟨(some p,none),by simp [discover,room]⟩
  · exact ⟨(none,some cut),by simp [discover,room,hit]; rfl⟩

theorem discovered_direct {k : Nat} {p : Phases} (room : PackedCover.room (ComponentFrames.localInput p) = true) :
    ∃ a,discover k p = some a := by
  cases k
  · exact ⟨p,by simp [discover,room]⟩
  · exact ⟨(some p,none),by simp [discover,room]⟩

private theorem clipped_live (names : List Nat) (pins : Clause Nat) :
    ∀ l ∈ ComponentFrames.clip names pins,l.1 ∈ names := by
  intro l used
  exact List.contains_iff_mem.mp (List.mem_filter.mp used).2

private theorem clip_self {names : List Nat} {pins : Clause Nat} (live : ∀ l ∈ pins,l.1 ∈ names) :
    ComponentFrames.clip names pins = pins :=
  List.filter_eq_self.mpr (fun l hl => List.contains_iff_mem.mpr (live l hl))

theorem checkPacket_exact {A B : Type} {next : Phases → Option A} {material : A → B}
    {check : B → Clause Nat → Bool} {q : Query}
    (ready : complete (collect next (q,ComponentFrames.parts q)) = true)
    (locality : ∀ p ∈ ComponentFrames.parts q,∀ a,
      next p = some a → ∀ pins,(∀ l ∈ pins,l.1 ∈ Unate.names p) →
      (check (material a) pins = true ↔
        ∃ x : Nat → Bool,p.1.eval x = true ∧ p.2.eval x = true ∧ Fits x pins))
    (pins : Clause Nat) :
    checkPacket check (mapPacket material (collect next (q,ComponentFrames.parts q))) pins = true ↔
      ∃ a : Nat → Bool,q.1.eval a = true ∧ q.2.1.eval a = true ∧ Fits a pins := by
  rw [← ComponentFrames.feasibility_of_parts q pins]
  simp only [checkPacket,mapPacket,collect,Bool.and_eq_true_iff,ComponentFrames.consistent_exact,
    List.all_eq_true,List.forall_mem_map]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun p => imp_congr_right fun listed => ?_))
  obtain ⟨a,hit⟩ := complete_iff.mp ready p listed
  rw [hit]
  simpa only [Option.map_some,Option.elim_some] using
    locality p listed a hit (ComponentFrames.clip (Unate.names p) pins) (clipped_live _ _)

theorem separator_cut_exact {q : Phases} {v : Nat} {b : Bool} {pins : Clause Nat} :
    (∃ a : Nat → Bool,(restricted q v b).1.eval a = true ∧
      (restricted q v b).2.1.eval a = true ∧ Fits a ((v,b)::pins)) ↔
    ∃ a : Nat → Bool,q.1.eval a = true ∧ q.2.eval a = true ∧ Fits a pins ∧ a v = b := by
  constructor
  · rintro ⟨a,low,high,fit⟩
    have eq : a v = b := fit (v,b) List.mem_cons_self
    change (q.1.restrict v b).eval a = true at low
    change (q.2.restrict v b).eval a = true at high
    rw [CNF.eval_restrict_of_eq eq] at low high
    exact ⟨a,low,high,fun l h => fit l (List.mem_cons_of_mem _ h),eq⟩
  · rintro ⟨a,base,wide,fit,agrees⟩
    refine ⟨a,?_,?_,?_⟩
    · change (q.1.restrict v b).eval a = true
      rw [CNF.eval_restrict_of_eq agrees]
      exact base
    · change (q.2.restrict v b).eval a = true
      rw [CNF.eval_restrict_of_eq agrees]
      exact wide
    · intro l h
      rcases List.mem_cons.mp h with rfl | later
      · exact agrees
      · exact fit l later

private theorem restricted_thin {p : Phases} (short : Context.Binary p.1) (v : Nat) (b : Bool) :
    Context.Binary (restricted p v b).1 := by
  intro r hr
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (List.length_filter_le _ _).trans (short s hs)

private theorem restricted_wide {p : Phases} (short : ∀ r ∈ p.2,r.length ≤ 3) (v : Nat) (b : Bool) :
    ∀ r ∈ (restricted p v b).2.1,r.length ≤ 3 := by
  intro r hr
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (List.length_filter_le _ _).trans (short s hs)

private theorem leaf_exact {p : Phases}
    (thin : Context.Binary p.1) (wide : ∀ r ∈ p.2,r.length ≤ 3) (nz : ∀ r ∈ p.2,r ≠ [])
    (room : PackedCover.room (ComponentFrames.localInput p) = true)
    {pins : Clause Nat} (live : ∀ l ∈ pins,l.1 ∈ Unate.names p) :
    ComponentFrames.localCheck (ComponentFrames.table p) pins = true ↔
      ∃ a : Nat → Bool,p.1.eval a = true ∧ p.2.eval a = true ∧ Fits a pins := by
  have shape := PackedCover.shape_of_transversal (q := ComponentFrames.localQuery p) thin wide nz
  rw [ComponentFrames.local_exact shape room,clip_self live]

theorem evaluate_exact {k : Nat} {p : Phases} {tree : Skeleton k} (hit : discover k p = some tree)
    (thin : Context.Binary p.1) (wide : ∀ r ∈ p.2,r.length ≤ 3) (nz : ∀ r ∈ p.2,r ≠ [])
    {pins : Clause Nat} (live : ∀ l ∈ pins,l.1 ∈ Unate.names p) :
    evaluate k (materialize k tree) pins = true ↔
      ∃ a : Nat → Bool,p.1.eval a = true ∧ p.2.eval a = true ∧ Fits a pins := by
  induction k generalizing p pins with
  | zero =>
    unfold discover at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      exact leaf_exact thin wide nz ‹_› live
    · contradiction
  | succ k ih =>
    unfold discover at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      exact leaf_exact thin wide nz ‹_› live
    · obtain ⟨selected,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨v,_,rfl,good⟩ := cut_selected found
      obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp good
      have side (b : Bool) (c : complete (collect (discover k) (Separator.after p v b)) = true) :
          checkPacket (evaluate k) (mapPacket (materialize k) (collect (discover k) (Separator.after p v b)))
              ((v,b)::pins) = true ↔
            ∃ a : Nat → Bool,p.1.eval a = true ∧ p.2.eval a = true ∧ Fits a pins ∧ a v = b := by
        apply Iff.trans (checkPacket_exact c ?_ _ ) separator_cut_exact
        intro u hu t hit fixed inScope
        obtain ⟨s,_,rfl⟩ := List.mem_map.mp hu
        apply ih hit
        · intro r hr
          exact restricted_thin thin v b r (TwoTerminal.mem_local.mp hr).1
        · intro r hr
          exact restricted_wide wide v b r (TwoTerminal.mem_local.mp hr).1
        · intro r hr eq
          obtain ⟨_,l,used,_⟩ := TwoTerminal.mem_local.mp hr
          exact List.not_mem_nil (eq ▸ used)
        · exact inScope
      change (checkPacket _ _ ((v,false)::pins) || checkPacket _ _ ((v,true)::pins)) = true ↔ _
      simp only [mapCut,Bool.or_eq_true]
      rw [side false lo,side true hi]
      constructor
      · rintro (⟨a,h,g,f,_⟩ | ⟨a,h,g,f,_⟩) <;> exact ⟨a,h,g,f⟩
      · rintro ⟨a,h,g,f⟩
        cases e : a v
        · exact Or.inl ⟨a,h,g,f,e⟩
        · exact Or.inr ⟨a,h,g,f,e⟩

end CanonicalResidual.FourCube.RecursiveSeparator
