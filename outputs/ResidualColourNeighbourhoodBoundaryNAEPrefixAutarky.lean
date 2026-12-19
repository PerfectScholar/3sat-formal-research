import ResidualColourNeighbourhoodBoundaryNAEEdgeLocal
import ResidualTwoTerminalNative

namespace CanonicalResidual.NAE.LowOccurrence.PrefixAutarky

open Cslib.Logic.PL Cslib.Complexity
open RetainedBoundary (Boundary merge)
open TwoTerminal (touches localRows outsideRows)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def pairRows (f : Formula) : Formula := f.map (List.take 2)

def grow (f : Formula) (h : List Nat) : List Nat :=
  let forced := (pairRows (localRows f h)).vars
  f.distinctVars.filter (fun x => h.contains x || forced.contains x)

def seedScope (f : Formula) (v : Nat) : List Nat := (grow f)^[f.distinctVars.length] [v]

def scopes (f : Formula) : List (List Nat) := (f.distinctVars.map (seedScope f)).dedup

def pairTest (h : List Nat) (r : Row) : Formula :=
  match r with
  | l :: k :: _ =>
    if h.contains l.1 && h.contains k.1 then [[l,k],[opposite l,opposite k]] else [[]]
  | _ => [[]]

def test (f : Formula) (h : List Nat) : Formula := (localRows f h).flatMap (pairTest h)

def accepts (f : Formula) (h : List Nat) : Bool := TwoSAT.solve (test f h)

def accepted (f : Formula) : List (List Nat) := (scopes f).filter (accepts f)

def mask (f : Formula) : List Nat := (accepted f).flatten

def reduce (f : Formula) : Formula := TwoTerminal.outsideRows f (mask f)

def Neutral (f : Formula) (h : List Nat) : Prop :=
  ∃ b : Nat → Bool, ∀ a, (localRows f h).evalNAE (merge h a b) = true

theorem touches_iff {h : List Nat} {r : Row} :
    touches h r = true ↔ ∃ l ∈ r, l.1 ∈ h := by
  simp [touches,List.any_eq_true]

private theorem name_off {h : List Nat} {r : Row} {l : Lit} (off : touches h r ≠ true)
    (used : l ∈ r) : l.1 ∉ h := fun inside => off (touches_iff.mpr ⟨l,used,inside⟩)

private theorem opposite_value (b : Nat → Bool) (l : Lit) :
    (opposite l).eval b = l.eval (fun x => !(b x)) := by
  obtain ⟨x,s⟩ := l
  cases s <;> cases bit : b x <;> simp [opposite,Literal.eval,bit]

theorem pair_test_exact (h : List Nat) (b : Nat → Bool) (r : Row) :
    (pairTest h r).eval b = true ↔
      ∃ l k t, r = l :: k :: t ∧ l.1 ∈ h ∧ k.1 ∈ h ∧ Mix b [l,k] := by
  rcases r with _ | ⟨l,_ | ⟨k,t⟩⟩
  · simp [pairTest,CNF.eval_cons,Clause.eval_nil]
  · simp [pairTest,CNF.eval_cons,Clause.eval_nil]
  · simp only [pairTest,List.cons.injEq,Bool.and_eq_true,List.contains_iff_mem]
    by_cases used : l.1 ∈ h ∧ k.1 ∈ h
    · simp [used,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
        opposite_value,Mix]
    · simp [used,CNF.eval_cons,Clause.eval_nil]
      exact fun hl hk _ => used ⟨hl,hk⟩

theorem binary_test (f : Formula) (h : List Nat) : ∀ r ∈ test f h, r.length ≤ 2 := by
  intro r used
  obtain ⟨q,_,src⟩ := List.mem_flatMap.mp used
  rcases q with _ | ⟨l,_ | ⟨k,t⟩⟩
  · obtain rfl := List.mem_singleton.mp src
    decide
  · obtain rfl := List.mem_singleton.mp src
    decide
  · simp only [pairTest] at src
    split at src
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at src
      rcases src with rfl | rfl <;> exact Nat.le_refl 2
    · obtain rfl := List.mem_singleton.mp src
      decide

theorem mix_congr {a b : Nat → Bool} {r : Row}
    (agrees : ∀ l ∈ r, a l.1 = b l.1) : Mix a r ↔ Mix b r := by
  have neg : r.eval (fun x => !(a x)) = r.eval (fun x => !(b x)) :=
    Clause.eval_congr (fun l hl => congrArg Bool.not (agrees l hl))
  rw [Mix,Mix,Clause.eval_congr agrees,neg]

private theorem mix_grows {a : Nat → Bool} {r s : Row} (sub : r ⊆ s) (mix : Mix a r) : Mix a s := by
  have promote (b : Nat → Bool) (good : r.eval b = true) : s.eval b = true := by
    obtain ⟨l,used,sign⟩ := (Clause.eval_eq_true_iff ..).mp good
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub used,sign⟩
  exact ⟨promote a mix.1,promote (fun x => !(a x)) mix.2⟩

theorem accepts_neutral {f : Formula} {h : List Nat} (pass : accepts f h = true) : Neutral f h := by
  obtain ⟨model,good⟩ := (PhaseEnvelopes.twoSAT_correct (binary_test f h)).mp pass
  have tests := (CNF.eval_flatMap_eq_true_iff ..).mp good
  refine ⟨model,fun a => (models_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨l,k,t,rfl,left,right,mix⟩ := (pair_test_exact h model r).mp (tests r used)
  have agrees : ∀ p ∈ [l,k], merge h a model p.1 = model p.1 := by
    intro p live
    rcases (by simpa using live : p = l ∨ p = k) with rfl | rfl <;> simp [merge,left,right]
  apply mix_grows (s := l :: k :: t) _ ((mix_congr agrees).mpr mix)
  intro p live
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using List.mem_append_left t live

theorem empty_neutral (f : Formula) : Neutral f [] := by
  refine ⟨fun _ => false,fun a => (models_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨_,l,_,absurd⟩ := TwoTerminal.mem_local.mp used
  exact (List.not_mem_nil absurd).elim

theorem neutral_append {f : Formula} {h k : List Nat} (left : Neutral f h) (right : Neutral f k) :
    Neutral f (h ++ k) := by
  obtain ⟨p,hp⟩ := left
  obtain ⟨q,hq⟩ := right
  have merged (a : Nat → Bool) : merge (h ++ k) a (merge h q p) = merge h (merge k a q) p := by
    funext x
    by_cases ih : x ∈ h <;> by_cases ik : x ∈ k <;> simp [merge,ih,ik]
  refine ⟨merge h q p,fun a => (models_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨src,touch⟩ := List.mem_filter.mp used
  rw [merged]
  by_cases first : touches h r = true
  · exact (models_iff ..).mp (hp (merge k a q)) r (List.mem_filter.mpr ⟨src,first⟩)
  · obtain ⟨l,hl,inside⟩ := touches_iff.mp touch
    have second := touches_iff.mpr ⟨l,hl,(List.mem_append.mp inside).resolve_left (name_off first hl)⟩
    have agrees (v : Lit) (live : v ∈ r) : merge h (merge k a q) p v.1 = merge k a q v.1 := by
      simp [merge,name_off first live]
    exact (mix_congr agrees).mpr ((models_iff ..).mp (hq a) r (List.mem_filter.mpr ⟨src,second⟩))

private theorem neutral_flatten {f : Formula} (groups : List (List Nat)) (all : ∀ h ∈ groups, Neutral f h) :
    Neutral f groups.flatten := by
  induction groups with
  | nil => exact empty_neutral f
  | cons h rest ih =>
    exact neutral_append (all _ List.mem_cons_self) (ih (fun b used => all b (List.mem_cons_of_mem _ used)))

theorem mask_neutral (f : Formula) : Neutral f (mask f) :=
  neutral_flatten (accepted f) (fun _ used => accepts_neutral (List.mem_filter.mp used).2)

theorem erase_projects {f : Formula} {h : List Nat} (neutral : Neutral f h) (a : Nat → Bool) :
    (TwoTerminal.outsideRows f h).evalNAE a = true ↔ Boundary f h a := by
  constructor
  · intro outer
    obtain ⟨b,inner⟩ := neutral
    refine ⟨merge h a b,(models_iff ..).mpr ?_,fun x off => by simp [merge,off]⟩
    intro r used
    by_cases hit : touches h r = true
    · exact (models_iff ..).mp (inner a) r (List.mem_filter.mpr ⟨used,hit⟩)
    · have e := (models_iff ..).mp outer r (TwoTerminal.mem_outside.mpr ⟨used,fun _ live => name_off hit live⟩)
      exact (mix_congr (fun l live => by simp [merge,name_off hit live])).mpr e
  · rintro ⟨b,valid,agrees⟩
    refine (models_iff ..).mpr ?_
    intro r used
    obtain ⟨src,no⟩ := TwoTerminal.mem_outside.mp used
    exact (mix_congr (fun l live => agrees _ (no l live))).mp ((models_iff ..).mp valid r src)

theorem reduce_projects (f : Formula) (a : Nat → Bool) :
    (reduce f).evalNAE a = true ↔ Boundary f (mask f) a := erase_projects (mask_neutral f) a

theorem reduce_sat (f : Formula) : (reduce f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,yes,_⟩ := (reduce_projects f a).mp good
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(reduce_projects f a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem reduce_sublist (f : Formula) : (reduce f).Sublist f := List.filter_sublist

#print axioms pair_test_exact
#print axioms neutral_append
#print axioms reduce_projects
#print axioms reduce_sat

end CanonicalResidual.NAE.LowOccurrence.PrefixAutarky
