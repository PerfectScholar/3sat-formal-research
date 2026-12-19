import ResidualScopeInterface
import ResidualHornPairSaturationNative

/-! Learn output identities from the intersection of the two masks on
the shared interface, without combining the clauses of the scopes. -/
namespace CanonicalResidual.ScopeInterface

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (group)

def possible (p q : Port) (a b : Bool) : Bool := overlap (mask p a) (mask q b)

theorem possible_exact {f : CNF Nat} {r s : Clause Nat} {p q : Port}
    (hp : Describes f r p) (hq : Describes f s q) (same : p.1.1 = q.1.1) (apart : p.1.2 ≠ q.1.2)
    (x y : Bool) : possible p q x y = true ↔
      ∃ a : Nat → Bool, (group f r).eval a = true ∧ (group f s).eval a = true ∧
        a p.1.2 = x ∧ a q.1.2 = y := by
  let desired : Nat → Bool := fun v => if v = p.1.2 then x else y
  let block := [(r,p),(s,q)]
  have info : ∀ e ∈ block, Describes f e.1 e.2 ∧ e.2.1.1 = p.1.1 := by
    intro e he
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact ⟨hp,rfl⟩
    · exact ⟨hq,same.symm⟩
  have px : desired p.1.2 = x := by simp [desired]
  have qy : desired q.1.2 = y := by simp [desired,Ne.symm apart]
  refine (overlap_exact.trans ?_).trans ((common_exact f block p.1.1 desired info).trans ?_)
  · simp only [block,List.map_cons,List.map_nil,common,List.mem_filter,in_phases,true_and,
      List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,uses,px,qy,List.contains_iff_mem]
  · simp [block,px,qy,and_assoc,and_left_comm,and_comm]

theorem failure_support_four (ps : List Port) (a : Nat → Bool) (failure : common ps a = []) :
    ∃ rejected : List Port, rejected ⊆ ps ∧ rejected.length = 4 ∧ common rejected a = [] := by
  classical
  have chooseFor (s : Phase) : ∃ p ∈ ps, uses a p s = false := by
    have no : (ps.all (fun p => uses a p s)) = false := by
      apply Bool.eq_false_iff.mpr
      intro passed
      have yes : s ∈ common ps a := List.mem_filter.mpr ⟨in_phases _,passed⟩
      simp [failure] at yes
    obtain ⟨p,used,miss⟩ := List.all_eq_false.mp no
    exact ⟨p,used,Bool.eq_false_iff.mpr miss⟩
  let rejected := phases.map (fun s => Classical.choose (chooseFor s))
  refine ⟨rejected,?_,rfl,?_⟩
  · intro p pp
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp pp
    exact (Classical.choose_spec (chooseFor s)).1
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro s passed
    have all := (List.mem_filter.mp passed).2
    have picked : Classical.choose (chooseFor s) ∈ rejected :=
      List.mem_map_of_mem (in_phases s)
    have both := List.all_eq_true.mp all _ picked
    have miss := (Classical.choose_spec (chooseFor s)).2
    exact Bool.false_ne_true (miss.symm.trans both)

def certified (p q : Port) (flip : Bool) : Bool :=
  if flip then !(possible p q false false) && !(possible p q true true)
  else !(possible p q false true) && !(possible p q true false)

theorem certified_exact {f : CNF Nat} {r s : Clause Nat} {p q : Port}
    (hp : Describes f r p) (hq : Describes f s q) (same : p.1.1 = q.1.1) (apart : p.1.2 ≠ q.1.2)
    (flip : Bool) : certified p q flip = true ↔
      ∀ a : Nat → Bool, (group f r).eval a = true → (group f s).eval a = true →
        (a p.1.2 ^^ a q.1.2) = flip := by
  have spec (x y : Bool) :
      possible p q x y = false ↔ ¬ ∃ a : Nat → Bool,
        (group f r).eval a = true ∧ (group f s).eval a = true ∧ a p.1.2 = x ∧ a q.1.2 = y :=
    Bool.eq_false_iff.trans (not_congr (possible_exact hp hq same apart x y))
  cases flip <;> simp only [certified,Bool.false_eq_true,ite_true,ite_false,Bool.and_eq_true,
    Bool.not_eq_true',spec]
  · constructor
    · intro deny a first second
      cases x : a p.1.2 <;> cases y : a q.1.2 <;> try rfl
      · exact (deny.1 ⟨a,first,second,x,y⟩).elim
      · exact (deny.2 ⟨a,first,second,x,y⟩).elim
    · intro prove
      constructor <;> rintro ⟨a,first,second,x,y⟩ <;> have valid := prove a first second <;>
        simp [x,y] at valid
  · constructor
    · intro deny a first second
      cases x : a p.1.2 <;> cases y : a q.1.2 <;> try rfl
      · exact (deny.1 ⟨a,first,second,x,y⟩).elim
      · exact (deny.2 ⟨a,first,second,x,y⟩).elim
    · intro prove
      constructor <;> rintro ⟨a,first,second,x,y⟩ <;> have valid := prove a first second <;>
        simp [x,y] at valid

def identify (p q : Port) : Option ParityReach.Edge :=
  if p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 then
    if certified p q false then some (p.1.2,q.1.2,false)
    else if certified p q true then some (p.1.2,q.1.2,true) else none
  else none

theorem identify_checked {p q : Port} {e : ParityReach.Edge} (found : identify p q = some e) :
    p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 ∧ e.1 = p.1.2 ∧ e.2.1 = q.1.2 ∧ certified p q e.2.2 = true := by
  unfold identify at found
  split at found
  · rename_i same
    split at found
    · rename_i check
      obtain rfl := (Option.some.inj found).symm
      exact ⟨same.1,same.2,rfl,rfl,check⟩
    · split at found
      · rename_i check
        obtain rfl := (Option.some.inj found).symm
        exact ⟨same.1,same.2,rfl,rfl,check⟩
      · simp at found
  · simp at found

def collect (ps : List Port) : List ParityReach.Edge :=
  (ps.flatMap (fun p => ps.filterMap (identify p))).dedup

def edges (f : CNF Nat) : List ParityReach.Edge := collect (reports f)

theorem edges_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    {e : ParityReach.Edge} (used : e ∈ edges f) : (a e.1 ^^ a e.2.1) = e.2.2 := by
  obtain ⟨p,hp,attempts⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨q,hq,hit⟩ := List.mem_filterMap.mp attempts
  obtain ⟨key,less,left,right,yes⟩ := identify_checked hit
  obtain ⟨r,first⟩ := reports_exact hp
  obtain ⟨s,second⟩ := reports_exact hq
  have keep (c : Clause Nat) : (group f c).eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun row hr => (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mp hr).1)
  rw [left,right]
  exact (certified_exact first second key (Nat.ne_of_lt less) e.2.2).mp yes a (keep r) (keep s)

theorem edges_live {f : CNF Nat} {e : ParityReach.Edge} (used : e ∈ edges f) :
    e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars ∧ e.1 < e.2.1 := by
  obtain ⟨p,hp,attempts⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨q,hq,hit⟩ := List.mem_filterMap.mp attempts
  obtain ⟨_,less,left,right,_⟩ := identify_checked hit
  have live {p : Port} (h : p ∈ reports f) : p.1.2 ∈ f.vars := by
    obtain ⟨r,desc⟩ := reports_exact h
    have there := (desc.visible _).mpr (Or.inr (Or.inr rfl))
    obtain ⟨l,used,names⟩ := List.mem_map.mp there
    exact CNF.mem_vars.mpr ⟨r,desc.belongs,l.2,names ▸ used⟩
  rw [left,right]
  exact ⟨live hp,live hq,less⟩

def merged (f : CNF Nat) : CNF Nat :=
  let known := edges f
  if known.isEmpty then f else HornPair.clean (HornPair.quotientWith f known)

theorem merged_sat (f : CNF Nat) : (merged f).Satisfiable ↔ f.Satisfiable := by
  unfold merged
  dsimp only
  split
  · rfl
  · refine (exists_congr (fun a => by rw [HornPair.clean_eval])).trans ?_
    exact HornPair.quotientWith_sat (fun _ ha _ hit => edges_sound ha hit)

theorem merged_strict {f : CNF Nat} (found : edges f ≠ []) : (merged f).numVars < f.numVars := by
  have shown : (edges f).isEmpty = false := by cases h : edges f <;> simp_all
  simp only [merged,shown,Bool.false_eq_true,ite_false]
  have ⟨e,used⟩ := List.exists_mem_of_ne_nil _ found
  have ⟨one,two,less⟩ := edges_live used
  have size := HornPair.quotientWith_strict used one two (Nat.ne_of_lt less)
  have sub : (HornPair.clean (HornPair.quotientWith f (edges f))).vars.toFinset ⊆
      (HornPair.quotientWith f (edges f)).vars.toFinset :=
    fun _ h => List.mem_toFinset.mpr (HornPair.clean_names _ (List.mem_toFinset.mp h))
  have count := Finset.card_le_card sub
  rw [← CNF.numVars] at count
  exact count.trans_lt size

def run (f : CNF Nat) : Option Bool :=
  (SameScopeTrim.run f).orElse (fun _ => SameScopeTrim.run (merged f))

theorem run_exact {f : CNF Nat} {out : Bool} (answer : run f = some out) :
    out = true ↔ f.Satisfiable := by
  cases old : SameScopeTrim.run f with
  | none =>
    have hit : SameScopeTrim.run (merged f) = some out := by simpa [run,old] using answer
    exact (SameScopeTrim.run_exact hit).trans (merged_sat f)
  | some _ => exact SameScopeTrim.run_exact (old.trans (by simpa [run,old] using answer))

theorem run_retains {f : CNF Nat} {out : Bool} (answer : SameScopeTrim.run f = some out) :
    run f = some out := by simp [run,answer]

end CanonicalResidual.ScopeInterface
