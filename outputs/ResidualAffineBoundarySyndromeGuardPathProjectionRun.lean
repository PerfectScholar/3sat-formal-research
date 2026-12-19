import ResidualAffineBoundarySyndromeGuardPathProjection

namespace CanonicalResidual.PhaseJoin.GuardPathProjection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (holds_agree)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable cons_holds)
open AffineClauseLearning (pin)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire ReachEnd active Agree valid decoded decode_exact)

set_option maxHeartbeats 1500000

def collect (cap : Nat) : Nat → List Wire → CNF Nat → Option (CNF Nat)
  | 0, ws, known => if (search cap ws known).isNone then some known else none
  | n+1, ws, known =>
    match search cap ws known with
    | none => some known
    | some bag => collect cap n ws (minimize ws bag :: known)

def summarize (cap : Nat) (ws : List Wire) : Option (CNF Nat) := collect cap cap ws []

theorem collect_exact {cap fuel : Nat} {ws : List Wire} {known f : CNF Nat}
    (size : known.length + fuel ≤ cap) (live : ∀ r ∈ known, Fires ws r)
    (found : collect cap fuel ws known = some f) : f.length ≤ cap ∧ Covers ws f := by
  induction fuel generalizing known with
  | zero =>
    cases h : search cap ws known with
    | none =>
      have same : known = f := by simpa [collect,h] using found
      subst f
      exact ⟨by simpa using size,search_none (by simpa using size) h live⟩
    | some _ => simp [collect,h] at found
  | succ n ih =>
    cases h : search cap ws known with
    | none =>
      have same : known = f := by simpa [collect,h] using found
      subst f
      have few : known.length ≤ cap := by omega
      exact ⟨few,search_none few h live⟩
    | some bag =>
      have size' : (minimize ws bag :: known).length + n ≤ cap := by simp; omega
      have live' : ∀ r ∈ minimize ws bag :: known, Fires ws r := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | rest
        · exact minimize_fires (search_some h).1
        · exact live r rest
      exact ih size' live' (by simpa [collect,h] using found)

theorem summarize_exact {cap : Nat} {ws : List Wire} {f : CNF Nat}
    (found : summarize cap ws = some f) : f.length ≤ cap ∧ Covers ws f :=
  collect_exact (by simp) (by simp) found

private theorem shift_cover {ws : List Wire} {known todo : CNF Nat} {bag c : Clause Nat}
    (meaning : Covers ws (known ++ todo)) (live : Fires ws bag)
    (back : bag ⊆ c) :
    Covers ws ((bag :: known) ++ todo.erase c) := by
  intro flag
  constructor
  · intro reach
    obtain ⟨row,hr,rowOn⟩ := (meaning flag).mp reach
    rcases List.mem_append.mp hr with old | pending
    · exact ⟨row,List.mem_append_left _ (List.mem_cons_of_mem _ old),rowOn⟩
    · by_cases same : row = c
      · subst row
        exact ⟨bag,List.mem_append_left _ List.mem_cons_self,fun l hl => rowOn l (back hl)⟩
      · exact ⟨row,List.mem_append_right _ ((List.mem_erase_of_ne same).mpr pending),rowOn⟩
  · rintro ⟨row,hr,rowOn⟩
    apply fires_leads _ rowOn
    rcases List.mem_append.mp hr with old | pending
    · rcases List.mem_cons.mp old with rfl | prior
      · exact live
      · exact cover_fires meaning (List.mem_append_left _ prior)
    · exact cover_fires meaning (List.mem_append_right _ (List.mem_of_mem_erase pending))

theorem collect_complete {cap fuel : Nat} {ws : List Wire} {known todo : CNF Nat}
    (size : known.length + fuel ≤ cap) (few : todo.length ≤ fuel)
    (cover : Covers ws (known ++ todo)) : (collect cap fuel ws known).isSome = true := by
  induction fuel generalizing known todo with
  | zero =>
    have empty : todo = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero few)
    subst todo
    cases h : search cap ws known with
    | none => simp [collect,h]
    | some bag =>
      obtain ⟨route,misses⟩ := search_some h
      obtain ⟨r,hr,all⟩ := (cover bag.contains).mp route
      simp only [List.append_nil] at hr
      exact (misses r hr (fun l hl => List.contains_iff_mem.mp (all l hl))).elim
  | succ n ih =>
    cases h : search cap ws known with
    | none => simp [collect,h]
    | some bag =>
      obtain ⟨live,misses⟩ := search_some h
      let r := minimize ws bag
      have rLive : Fires ws r := minimize_fires live
      obtain ⟨c,hc,on⟩ := (cover r.contains).mp rLive
      have sub : c ⊆ r := fun l hl => List.contains_iff_mem.mp (on l hl)
      have back : r ⊆ c := minimize_least sub (cover_fires cover hc)
      have pending : c ∈ todo := by
        rcases List.mem_append.mp hc with prior | next
        · exact (misses c prior (fun _ hm => minimize_subset ws bag (sub hm))).elim
        · exact next
      have size' : (r :: known).length + n ≤ cap := by simp; omega
      have few' : (todo.erase c).length ≤ n := by rw [List.length_erase_of_mem pending]; omega
      have out := ih size' few' (shift_cover cover rLive back)
      simpa [collect,h,r] using out

theorem summarize_complete {cap : Nat} {ws : List Wire} {f : CNF Nat}
    (few : f.length ≤ cap) (meaning : Covers ws f) : (summarize cap ws).isSome = true :=
  collect_complete (by simp) few (by simpa using meaning)

theorem cover_eval {ws : List Wire} {f : CNF Nat} (meaning : Covers ws f) (a : Assignment) :
    f.eval a = true ↔ ¬ ReachEnd (active ws fun l => !l.eval a) := by
  rw [meaning]
  simp only [CNF.eval_eq_true_iff,Clause.eval_eq_true_iff,Enables,not_exists,not_and,
    not_forall,Bool.not_eq_true',Bool.eq_false_iff,not_not,Literal.eval_eq_true_iff]
  constructor <;> intro all r hr <;> obtain ⟨l,hl,on⟩ := all r hr <;> exact ⟨l,hl,on⟩

def project (cap : Nat) (ns : List Nat) (f : CNF Nat) : Option (CNF Nat) :=
  if valid ns f then summarize cap (decoded ns f) else none

theorem project_exact {cap : Nat} {ns : List Nat} {f g : CNF Nat}
    (found : project cap ns f = some g) (a : Assignment) :
    g.length ≤ cap ∧ (g.eval a = true ↔ ∃ b : Assignment, Agree ns a b ∧ f.eval b = true) := by
  unfold project at found
  split at found
  · rename_i ok
    obtain ⟨few,meaning⟩ := summarize_exact found
    exact ⟨few,(cover_eval meaning a).trans (decode_exact ok a)⟩
  · contradiction

def solveProjected : Nat → Equations → CNF Nat → Bool
  | 0, F, f => if f.isEmpty then XORSAT.solve F else false
  | n+1, F, f => if f.isEmpty then XORSAT.solve F
    else (f.headD []).any fun l => solveProjected n (pin l :: F) f.tail

theorem solveProjected_exact {cap : Nat} {F : Equations} {f : CNF Nat} (few : f.length ≤ cap) :
    solveProjected cap F f = true ↔ Satisfiable (F,f) := by
  induction cap generalizing F f with
  | zero =>
    have empty : f = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero few)
    subst f
    simp [solveProjected,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,Satisfiable,CNF.eval_nil]
  | succ n ih =>
    cases f with
    | nil => simp [solveProjected,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,Satisfiable,CNF.eval_nil]
    | cons r rs =>
      have rest : rs.length ≤ n := by simpa using few
      simp only [solveProjected,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,
        List.tail_cons,List.any_eq_true,ih rest]
      constructor
      · rintro ⟨l,hl,a,frame,passed⟩
        obtain ⟨lit,affine⟩ := (cons_holds l a).mp frame
        have ok := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,lit⟩
        exact ⟨a,affine,by simp [CNF.eval_cons,ok,passed]⟩
      · rintro ⟨a,affine,passed⟩
        rw [CNF.eval_cons,Bool.and_eq_true] at passed
        obtain ⟨l,hl,lit⟩ := (Clause.eval_eq_true_iff ..).mp passed.1
        exact ⟨l,hl,a,(cons_holds l a).mpr ⟨lit,affine⟩,passed.2⟩

def visible (F : Equations) (extra : List Nat) : List Nat := extra ++ XORSAT.labels F

abbrev State := Equations × CNF Nat

def solveAt (cap : Nat) (q : State) (extra : List Nat) : Option Bool :=
  (project cap (visible q.1 extra) q.2).map (solveProjected cap q.1)

theorem solveAt_exact {cap : Nat} {q : State} {extra : List Nat} {b : Bool}
    (found : solveAt cap q extra = some b) : b = true ↔ Satisfiable q := by
  unfold solveAt at found
  cases h : project cap (visible q.1 extra) q.2 with
  | none => simp [h] at found
  | some f =>
    have got : solveProjected cap q.1 f = b := by simpa [h] using found
    have few := (project_exact h (fun _ => false)).1
    rw [← got,solveProjected_exact few]
    constructor
    · rintro ⟨a,frame,model⟩
      obtain ⟨v,agree,passed⟩ := (project_exact h a).2.mp model
      have preserved : q.1.Holds a ↔ q.1.Holds v := by
        apply holds_agree (ns := visible q.1 extra)
        · intro e he l hl
          exact List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,he,hl⟩)
        · exact agree
      exact ⟨v,preserved.mp frame,passed⟩
    · rintro ⟨a,frame,passed⟩
      exact ⟨a,frame,(project_exact h a).2.mpr ⟨a,fun _ _ => rfl,passed⟩⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection
