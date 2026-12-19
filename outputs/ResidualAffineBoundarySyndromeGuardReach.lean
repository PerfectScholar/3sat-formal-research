import ResidualAffineBoundarySyndromeChartFusionBridge
import ResidualScopeGuardImplicationTableNative

/-! Keep a guarded network as reachability. Extract one exact boundary clause when every path can be represented by its mandatory guards. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 1400000

abbrev Edge := Nat × Nat
abbrev Graph := List Edge
abbrev Wire := Option (Literal Nat) × Edge

def Arc (g : Graph) (u v : Nat) : Prop := (u,v) ∈ g

def ReachEnd (g : Graph) : Prop := Relation.ReflTransGen (Arc g) 0 1

def Respects (g : Graph) (a : Assignment) : Prop := ∀ e ∈ g, a e.1 = true → a e.2 = true

theorem reachable_reads {g : Graph} {a : Assignment} (rules : Respects g a) {u v : Nat}
    (walk : Relation.ReflTransGen (Arc g) u v) (start : a u = true) : a v = true := by
  induction walk with
  | refl => exact start
  | tail _ edge ih => exact rules _ edge ih

theorem reach_iff_no_model (g : Graph) : ReachEnd g ↔
    ¬ ∃ a : Assignment, a 0 = true ∧ a 1 = false ∧ Respects g a := by
  constructor
  · rintro walk ⟨a,start,stop,rules⟩
    exact Bool.noConfusion ((reachable_reads rules walk start).symm.trans stop)
  · intro no
    by_contra missing
    classical
    let y (v : Nat) := if Relation.ReflTransGen (Arc g) 0 v then true else false
    refine no ⟨y,by simp [y,Relation.ReflTransGen.refl],by simp [y,show ¬ Relation.ReflTransGen (Arc g) 0 1 from missing],?_⟩
    intro e member pay
    have used : Relation.ReflTransGen (Arc g) 0 e.1 := by simpa [y] using pay
    have next := used.tail (show Arc g e.1 e.2 from member)
    simp [y,next]

def edgeRow (e : Edge) : Clause Nat := [(e.1,false),(e.2,true)]

theorem edgeRow_exact (e : Edge) (a : Assignment) :
    (edgeRow e).eval a = true ↔ (a e.1 = true → a e.2 = true) := by
  cases hx : a e.1 <;> cases hy : a e.2 <;> simp [edgeRow,Clause.eval_cons,Literal.eval,hx,hy]

def frame (g : Graph) : CNF Nat := [(0,true)] :: [(1,false)] :: g.map edgeRow

theorem frame_width (g : Graph) : ∀ c ∈ frame g, c.length ≤ 2 := by
  simp [frame,edgeRow]
  rintro _ x y _ rfl
  simp

theorem frame_exact (g : Graph) (a : Assignment) : (frame g).eval a = true ↔
    a 0 = true ∧ a 1 = false ∧ Respects g a := by
  simp only [CNF.eval_eq_true_iff,frame,List.forall_mem_cons,List.forall_mem_map,edgeRow_exact,Respects]
  simp [Clause.eval_cons,Literal.eval]

def clash (g : Graph) : Bool := (GuardImplicationTable.build (frame g)).1

theorem clash_exact (g : Graph) : clash g = true ↔ ReachEnd g := by
  unfold clash GuardImplicationTable.build
  rw [GuardImplicationTable.conflict_exact (frame_width g),reach_iff_no_model]
  unfold Cslib.Logic.PL.CNF.Satisfiable
  simp only [frame_exact]

theorem reach_mono {g h : Graph} (sub : g ⊆ h) (walk : ReachEnd g) : ReachEnd h := by
  have follow {v : Nat} (path : Relation.ReflTransGen (Arc g) 0 v) : Relation.ReflTransGen (Arc h) 0 v := by
    induction path with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail (sub edge)
  exact follow walk

def on (flag : Literal Nat → Bool) (l : Option (Literal Nat)) : Bool := l.elim true flag

def active (ws : List Wire) (flag : Literal Nat → Bool) : Graph :=
  (ws.filter fun w => on flag w.1).map Prod.snd

def full (ws : List Wire) : Graph := ws.map Prod.snd

def without (ws : List Wire) (l : Literal Nat) : Graph :=
  (ws.filter fun w => !(w.1 == some l)).map Prod.snd

def bySet (ws : List Wire) (cs : Clause Nat) : Graph := active ws cs.contains

def guards (ws : List Wire) : Clause Nat := (ws.flatMap fun w => w.1.toList).dedup

def mandatory (ws : List Wire) : Clause Nat := (guards ws).filter fun l => !clash (without ws l)

def summary (ws : List Wire) : Option (CNF Nat) :=
  if clash (full ws) then
    let cs := mandatory ws
    if clash (bySet ws cs) then some [cs] else none
  else some []

theorem active_mem {ws : List Wire} {flag : Literal Nat → Bool} {e : Edge} :
    e ∈ active ws flag ↔ ∃ w ∈ ws, on flag w.1 = true ∧ w.2 = e := by
  simp only [active,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨w,⟨mem,yes⟩,rfl⟩
    exact ⟨w,mem,yes,rfl⟩
  · rintro ⟨w,mem,yes,rfl⟩
    exact ⟨w,⟨mem,yes⟩,rfl⟩

theorem active_subset_full (ws : List Wire) (flag : Literal Nat → Bool) : active ws flag ⊆ full ws := by
  intro e he
  obtain ⟨w,mem,_,rfl⟩ := active_mem.mp he
  exact List.mem_map_of_mem mem

theorem active_mono (ws : List Wire) {left right : Literal Nat → Bool}
    (weaken : ∀ l, left l = true → right l = true) : active ws left ⊆ active ws right := by
  intro e he
  obtain ⟨w,mem,yes,rfl⟩ := active_mem.mp he
  refine active_mem.mpr ⟨w,mem,?_,rfl⟩
  cases hw : w.1 with
  | none => rfl
  | some l => exact weaken l (by simpa [on,hw] using yes)

theorem off_subset_without (ws : List Wire) (flag : Literal Nat → Bool) {l : Literal Nat}
    (off : flag l = false) : active ws flag ⊆ without ws l := by
  intro e he
  obtain ⟨w,mem,enabled,rfl⟩ := active_mem.mp he
  refine List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩
  apply Bool.eq_true_of_not_eq_false
  intro bad
  have equal : w.1 = some l := by simpa using bad
  have yes : flag l = true := by simpa [on,equal] using enabled
  rw [off] at yes
  contradiction

theorem without_active (ws : List Wire) (l : Literal Nat) :
    without ws l = active ws (fun k => !(k == l)) := by
  simp only [without,active]
  congr 1
  apply List.filter_congr
  intro w _
  cases w.1 <;> simp [on]

theorem mandatory_mem {ws : List Wire} {l : Literal Nat} :
    l ∈ mandatory ws ↔ l ∈ guards ws ∧ ¬ ReachEnd (without ws l) := by
  simp only [mandatory,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr_right fun _ => not_congr (clash_exact _)

theorem mandatory_exact {ws : List Wire} (reaches : ReachEnd (bySet ws (mandatory ws))) (flag : Literal Nat → Bool) :
    ReachEnd (active ws flag) ↔ ∀ l ∈ mandatory ws, flag l = true := by
  constructor
  · intro route l mem
    by_contra no
    exact (mandatory_mem.mp mem).2 (reach_mono (off_subset_without ws flag (Bool.eq_false_iff.mpr no)) route)
  · intro all
    exact reach_mono (active_mono ws fun l used => all l (List.contains_iff_mem.mp used)) reaches

theorem summary_shape {ws : List Wire} {g : CNF Nat} (found : summary ws = some g) : g.length ≤ 1 := by
  unfold summary at found
  split at found
  · dsimp only at found
    split at found
    · cases found; simp
    · contradiction
  · cases found; simp

theorem summary_exact {ws : List Wire} {g : CNF Nat} (found : summary ws = some g) (a : Assignment) :
    g.eval a = true ↔ ¬ ReachEnd (active ws fun l => !l.eval a) := by
  unfold summary at found
  split at found
  · dsimp only at found
    split at found
    · rename_i _ yes
      obtain rfl := Option.some.inj found
      have law := mandatory_exact ((clash_exact _).mp yes) (fun l => !l.eval a)
      rw [law]
      simp only [CNF.eval_eq_true_iff,List.forall_mem_singleton,Clause.eval_eq_true_iff,
        Bool.not_eq_true',Bool.eq_false_iff,not_forall,not_not,Literal.eval_eq_true_iff]
      exact ⟨fun ⟨l,hm,yes⟩ => ⟨l,hm,yes⟩,fun ⟨l,hm,yes⟩ => ⟨l,hm,yes⟩⟩
    · contradiction
  · rename_i no
    obtain rfl := Option.some.inj found
    exact ⟨fun _ route => no ((clash_exact _).mpr (reach_mono (active_subset_full ..) route)),fun _ => rfl⟩

theorem summary_complete {ws : List Wire} {cs : Clause Nat} (present : cs ⊆ guards ws)
    (exact : ∀ flag : Literal Nat → Bool, ReachEnd (active ws flag) ↔ ∀ l ∈ cs, flag l = true) :
    summary ws = some [mandatory ws] := by
  have fullPath := reach_mono (active_subset_full ws (fun _ => true))
    ((exact (fun _ => true)).mpr (fun _ _ => rfl))
  have need : cs ⊆ mandatory ws := by
    intro l hl
    apply mandatory_mem.mpr
    refine ⟨present hl,?_⟩
    rw [without_active,exact]
    intro no
    simpa using no l hl
  have yes : ReachEnd (bySet ws (mandatory ws)) :=
    (exact _).mpr (fun l hl => List.contains_iff_mem.mpr (need hl))
  simp only [summary,ite_eq_left ((clash_exact _).mpr fullPath),ite_eq_left ((clash_exact _).mpr yes)]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
