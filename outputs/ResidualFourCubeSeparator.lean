import ResidualFourCubeComponentNative

/-! Split an oversized exterior component on one selected name, before building its tables. -/
namespace CanonicalResidual.FourCube.Separator

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits)
open Unate (Phases)
open Guarded (Query)

abbrev Trial := Nat × ComponentFrames.Input × ComponentFrames.Input
abbrev Split := Nat × ComponentFrames.Board × ComponentFrames.Board
abbrev Method := Option ComponentFrames.Table × Option Split
abbrev Piece := List Nat × Method
abbrev Plans := List (Option Piece)

def restricted (p : Phases) (v : Nat) (b : Bool) : Query :=
  (p.1.restrict v b,p.2.restrict v b,([],[],[],[]))

def after (p : Phases) (v : Nat) (b : Bool) : ComponentFrames.Input :=
  let q := restricted p v b
  (q,ComponentFrames.parts q)

def trial (p : Phases) (v : Nat) : Trial := (v,after p v false,after p v true)

def admissible (t : Trial) : Bool := ComponentFrames.ready t.2.1 && ComponentFrames.ready t.2.2

def candidates (p : Phases) : List Trial := (Component.union p).distinctVars.map (trial p)

def choose (p : Phases) : Option Trial := (candidates p).find? admissible

def form (p : ComponentFrames.Input) : ComponentFrames.Board := ComponentFrames.board (ComponentFrames.frame p.1,p.2)

def plan (p : Phases) : Option Piece :=
  if PackedCover.room (ComponentFrames.localInput p) then some (Unate.names p,some (ComponentFrames.table p),none)
  else (choose p).map fun t => (Unate.names p,none,some (t.1,form t.2.1,form t.2.2))

def trySplit (s : Split) (pins : Clause Nat) : Bool :=
  ComponentFrames.allows (s.2.1,(s.1,false)::pins) || ComponentFrames.allows (s.2.2,(s.1,true)::pins)

def testPiece (p : Piece) (pins : Clause Nat) : Bool :=
  match p.2.1 with
  | some table => ComponentFrames.localCheck table pins
  | none => p.2.2.elim false (fun s => trySplit s (ComponentFrames.clip p.1 pins))

theorem cut_exact (p : Phases) (v : Nat) (b : Bool) (ok : ComponentFrames.ready (after p v b) = true)
    (pins : Clause Nat) :
    ComponentFrames.allows (form (after p v b),(v,b)::pins) = true ↔
      ∃ a : Nat → Bool,p.1.eval a = true ∧ p.2.eval a = true ∧ Fits a pins ∧ a v = b := by
  change ComponentFrames.allows (ComponentFrames.board (ComponentFrames.frame (restricted p v b),ComponentFrames.parts (restricted p v b)),(v,b)::pins) = true ↔ _
  rw [ComponentFrames.allows_exact _ _ (ComponentFrames.ready_local ok)]
  constructor
  · rintro ⟨a,base,wide,has⟩
    have eq : a v = b := has (v,b) List.mem_cons_self
    have rest : Fits a pins := fun l hl => has l (List.mem_cons_of_mem _ hl)
    have first : (p.1.restrict v b).eval a = true := base
    have second : (p.2.restrict v b).eval a = true := wide
    rw [CNF.eval_restrict_of_eq eq] at first second
    exact ⟨a,first,second,rest,eq⟩
  · rintro ⟨a,base,wide,fit,eq⟩
    refine ⟨a,?_,?_,?_⟩
    · change (p.1.restrict v b).eval a = true
      rw [CNF.eval_restrict_of_eq eq]
      exact base
    · change (p.2.restrict v b).eval a = true
      rw [CNF.eval_restrict_of_eq eq]
      exact wide
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | more
      · exact eq
      · exact fit l more

theorem trySplit_exact (p : Phases) (v : Nat) (ok : admissible (trial p v) = true) (pins : Clause Nat) :
    trySplit (v,form (after p v false),form (after p v true)) pins = true ↔
      ∃ a : Nat → Bool,p.1.eval a = true ∧ p.2.eval a = true ∧ Fits a pins := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp ok
  simp only [trySplit,Bool.or_eq_true,cut_exact p v false lo,cut_exact p v true hi]
  constructor
  · rintro (⟨a,base,wide,fit,_⟩ | ⟨a,base,wide,fit,_⟩) <;> exact ⟨a,base,wide,fit⟩
  · rintro ⟨a,base,wide,fit⟩
    cases e : a v
    · exact Or.inl ⟨a,base,wide,fit,e⟩
    · exact Or.inr ⟨a,base,wide,fit,e⟩

theorem plan_exact {p : Phases} (sh : PackedCover.shape (ComponentFrames.localInput p) = true)
    {t : Piece} (hit : plan p = some t) (pins : Clause Nat) :
    testPiece t pins = true ↔
      ∃ a : Nat → Bool,p.1.eval a = true ∧ p.2.eval a = true ∧ Fits a (ComponentFrames.clip (Unate.names p) pins) := by
  unfold plan at hit
  split at hit
  · rename_i room
    cases Option.some.inj hit
    exact ComponentFrames.local_exact sh room pins
  · obtain ⟨chosen,picked,eq⟩ := Option.map_eq_some_iff.mp hit
    subst t
    have pass : admissible chosen = true := List.find?_some (p := admissible) picked
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some picked)
    exact trySplit_exact p v pass _

theorem shape_of_piece {q : Query} (thin : Context.Binary q.1) (wide : ∀ r ∈ q.2.1,r.length ≤ 3)
    {p : Phases} (member : p ∈ ComponentFrames.parts q) : PackedCover.shape (ComponentFrames.localInput p) = true := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp member
  apply PackedCover.shape_of_transversal
  · intro r hr
    exact thin r (TwoTerminal.mem_local.mp hr).1
  · intro r hr
    exact wide r (TwoTerminal.mem_local.mp hr).1
  · intro r hr bad
    obtain ⟨_,l,hl,_⟩ := TwoTerminal.mem_local.mp hr
    exact List.not_mem_nil (bad ▸ hl)

def plans (q : Query) : Plans := (ComponentFrames.parts q).map plan

def test (q : Query × Plans) : Bool :=
  Context.widthCheck q.1.1 &&
    (q.1.2.1.all (fun r => decide (r.length ≤ 3)) && q.2.all Option.isSome)

def allows (valid : Bool) (p : Plans) (pins : Clause Nat) : Bool :=
  valid && (ComponentFrames.consistent pins && p.all (fun u => u.elim false (fun a => testPiece a pins)))

theorem allows_exact {q : Query} (ok : test (q,plans q) = true) (pins : Clause Nat) :
    allows (ComponentFrames.noEmpty (ComponentFrames.frame q)) (plans q) pins = true ↔
      ∃ a : Nat → Bool,q.1.eval a = true ∧ q.2.1.eval a = true ∧ Fits a pins := by
  have thin := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨wide,known⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  have width : ∀ r ∈ q.2.1,r.length ≤ 3 := fun r hr => of_decide_eq_true (List.all_eq_true.mp wide r hr)
  rw [← ComponentFrames.feasibility_of_parts q pins]
  simp only [allows,Bool.and_eq_true_iff,ComponentFrames.consistent_exact,plans,List.all_eq_true,List.forall_mem_map] at *
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun u => imp_congr_right fun hu => ?_))
  have returned := known u hu
  cases e : plan u with
  | none => simp [e] at returned
  | some t => exact plan_exact (shape_of_piece thin width hu) e pins

end CanonicalResidual.FourCube.Separator
