import ResidualInputResolutionCharacterization
import ResidualAffineLadder

/-! Input-resolution depth can be exactly the remaining number of variables, or fail at all depths. -/
namespace CanonicalResidual.BoundedInputResolution

open Cslib.Logic.PL Finset

theorem learn_support {f : CNF Nat} {k : Nat} {r : Clause Nat} (used : r ∈ learn f k) :
    ∃ s : CNF Nat, s ⊆ f ∧ s.length ≤ k+1 ∧ ∀ a, s.eval a = true → r.eval a = true := by
  induction k generalizing r with
  | zero =>
    exact ⟨[r],fun _ h => (List.mem_singleton.mp h).symm ▸ used,le_rfl,
      fun a h => (CNF.eval_eq_true_iff a _).mp h r List.mem_cons_self⟩
  | succ k ih =>
    rcases List.mem_append.mp used with prior | new
    · obtain ⟨s,ss,fit,model⟩ := ih prior
      exact ⟨s,ss,fit.trans (Nat.le_succ _),model⟩
    · obtain ⟨p,hp,outer⟩ := List.mem_flatMap.mp new
      obtain ⟨q,hq,inner⟩ := List.mem_flatMap.mp outer
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp inner
      obtain ⟨s,sub,fit,model⟩ := ih hq
      refine ⟨p::s,fun _ hr => (List.mem_cons.mp hr).elim (fun equal => equal.symm ▸ hp) (fun old => sub old),
        Nat.succ_le_succ fit,fun a h => ?_⟩
      have both := Bool.and_eq_true_iff.mp ((CNF.eval_cons a p s).symm ▸ h)
      exact join_sound p q l a both.1 (model a both.2)

def implication (i : Nat) : Clause Nat := [(i,false),(i+1,true)]

def implicationPath (n : Nat) : CNF Nat := [(0,true)] :: ((List.range n).map implication ++ [[(n,false)]])

theorem path_width (n : Nat) : ∀ r ∈ implicationPath n, r.length ≤ 2 := by
  intro r h
  rcases List.mem_cons.mp h with rfl | tail
  · simp
  rcases List.mem_append.mp tail with links | last
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp links
    simp [implication]
  · obtain rfl := List.mem_singleton.mp last
    simp

theorem path_numVars (n : Nat) : (implicationPath n).numVars = n+1 := by
  have names : (implicationPath n).vars.toFinset = Finset.range (n+1) := by
    ext v
    rw [List.mem_toFinset,Finset.mem_range]
    constructor
    · intro hv
      obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
      rcases List.mem_cons.mp hr with rfl | tail
      · have atStart : v=0 := (Prod.mk.inj (List.mem_singleton.mp hl)).1
        omega
      rcases List.mem_append.mp tail with link | last
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp link
        have iv : i<n := List.mem_range.mp hi
        have side : v=i ∨ v=i+1 := by
          have hit : (v,b)=(i,false) ∨ (v,b)=(i+1,true) := by
            simpa only [implication,List.mem_cons,List.not_mem_nil,or_false] using hl
          exact hit.imp (fun eq => (Prod.mk.inj eq).1) (fun eq => (Prod.mk.inj eq).1)
        omega
      · obtain rfl := List.mem_singleton.mp last
        have atEnd : v=n := (Prod.mk.inj (List.mem_singleton.mp hl)).1
        omega
    · intro hv
      by_cases eq : v=n
      · subst v
        exact CNF.mem_vars.mpr ⟨[(n,false)],by simp [implicationPath],false,List.mem_cons_self⟩
      · have h : v<n := by omega
        have used : implication v ∈ implicationPath n := List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr h)))
        exact CNF.mem_vars.mpr ⟨implication v,used,false,List.mem_cons_self⟩
  rw [CNF.numVars,names,Finset.card_range]

private theorem implication_injective : Function.Injective implication := by
  intro i j equal
  have same := congrArg (fun (r : Clause Nat) => (r.headD (0,false)).1) equal
  exact same

private theorem path_nodup (n : Nat) : (implicationPath n).Nodup := by
  have not_unit (r : Clause Nat) (len : r.length = 1) : r ∉ (List.range n).map implication := by
    intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [implication] at len
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_append.mpr ⟨(List.nodup_range).map implication_injective,List.nodup_singleton _,?_⟩⟩
  · intro h
    rcases List.mem_append.mp h with link | last
    · exact not_unit _ rfl link
    · have bad := List.mem_singleton.mp last
      simp at bad
  · intro r live s hit eq
    obtain rfl := List.mem_singleton.mp hit
    exact not_unit _ rfl (eq ▸ live)

private def cut (t : Nat) (v : Nat) : Bool := decide (v < t)

private theorem cut_first (t : Nat) : Clause.eval (cut t) [(0,true)] = true ↔ 0<t := by
  simp [cut,Clause.eval_cons,Literal.eval]

private theorem cut_last (n t : Nat) : Clause.eval (cut t) [(n,false)] = true ↔ t≤n := by
  simp [cut,Clause.eval_cons,Literal.eval]

private theorem cut_implication (i t : Nat) : (implication i).eval (cut t) = true ↔ (i+1) ≠ t := by
  simp only [implication,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false,Bool.or_eq_true,
    beq_iff_eq,cut,decide_eq_false_iff_not,decide_eq_true_eq]
  omega

theorem path_missing_sat {n : Nat} {s : CNF Nat} (sub : s ⊆ implicationPath n)
    {missing : Clause Nat} (before : missing ∈ implicationPath n) (off : missing ∉ s) : s.Satisfiable := by
  have controls (t : Nat) (left : t = 0 → [(0,true)] ∉ s) (right : n<t → [(n,false)] ∉ s)
      (step : ∀ i<n, i+1=t → implication i ∉ s) : s.Satisfiable := by
    refine ⟨cut t,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    rcases List.mem_cons.mp (sub hr) with rfl | h
    · exact (cut_first t).mpr (Nat.pos_of_ne_zero (fun eq => left eq hr))
    rcases List.mem_append.mp h with middle | last
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp middle
      exact (cut_implication i t).mpr (fun eq => step i (List.mem_range.mp hi) eq hr)
    · obtain rfl := List.mem_singleton.mp last
      exact (cut_last n t).mpr (Nat.le_of_not_gt (fun large => right large hr))
  rcases List.mem_cons.mp before with rfl | h
  · exact controls 0 (fun _ => off) (fun h => (Nat.not_lt_zero _ h).elim)
      (fun i _ eq => (Nat.succ_ne_zero i eq).elim)
  rcases List.mem_append.mp h with link | last
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp link
    exact controls (i+1) (fun eq => (Nat.succ_ne_zero i eq).elim)
      (fun bad => (Nat.not_lt_of_ge (List.mem_range.mp hi) bad).elim)
      (fun j _ eq => by
        have same : j=i := by omega
        exact same.symm ▸ off)
  · obtain rfl := List.mem_singleton.mp last
    exact controls (n+1) (fun eq => (Nat.succ_ne_zero n eq).elim) (fun _ => off) (by omega)

private theorem path_emits_units (n : Nat) (i : Nat) (within : i≤n) :
    [(i,true)] ∈ learn (implicationPath n) i := by
  induction i with
  | zero => exact List.mem_cons_self
  | succ i ih =>
    have edge : implication i ∈ implicationPath n := by
      apply List.mem_cons_of_mem
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
    have want : join (implication i) [(i,true)] (i,false) = [(i+1,true)] := by
      simp [join,without,opposite,implication]
    rw [← want]
    exact learn_resolve edge (ih (by omega)) List.mem_cons_self List.mem_cons_self

theorem implication_path_threshold (n k : Nat) : [] ∈ learn (implicationPath n) k ↔ n+1≤k := by
  constructor
  · intro found
    obtain ⟨s,sub,bound,forces⟩ := learn_support found
    have no : ¬s.Satisfiable := fun ⟨a,model⟩ => by simpa using forces a model
    have necessary : implicationPath n ⊆ s := by
      intro r hr
      by_contra absent
      exact no (path_missing_sat sub hr absent)
    have count : (implicationPath n).length ≤ s.length := by
      rw [← List.toFinset_card_of_nodup (path_nodup n)]
      exact (Finset.card_le_card (fun _ hr => List.mem_toFinset.mpr (necessary (List.mem_toFinset.mp hr)))).trans
        (List.toFinset_card_le s)
    have len : (implicationPath n).length = n+2 := by simp [implicationPath, Nat.add_assoc]
    omega
  · intro enough
    have sink : [(n,false)] ∈ implicationPath n := by simp [implicationPath]
    have hit := learn_resolve (l := (n,false)) sink (path_emits_units n n le_rfl) List.mem_cons_self List.mem_cons_self
    have proof : [] ∈ learn (implicationPath n) (n+1) := by simpa [join,without,opposite] using hit
    exact learn_le _ enough proof

theorem implication_path_sharp (n k : Nat) :
    [] ∈ learn (implicationPath n) k ↔ (implicationPath n).numVars ≤ k := by
  rw [path_numVars,implication_path_threshold]

theorem odd_ladder_separation : ¬ Probe.oddLadder.Satisfiable ∧
    (∀ k, [] ∉ learn Probe.oddLadder k) ∧ AffineCertificate.reject Probe.oddLadder = true := by
  refine ⟨Probe.oddLadder_unsat,fun k proof => ?_,AffineCertificate.ladder_reject⟩
  have found := (empty_learn_iff _).mp ⟨k,proof⟩
  have stopped : Probe.scan 0 (normalizeRows Probe.oddLadder) = false := by decide +kernel
  rw [stopped] at found
  contradiction

private def hiddenUnit : CNF Nat :=
  [[(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
   [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

private theorem hiddenUnit_eval (a : Nat → Bool) : hiddenUnit.eval a = true ↔ a 0 = true := by
  cases p : a 0 <;> cases q : a 1 <;> cases r : a 2 <;>
    simp [hiddenUnit,CNF.eval_cons,Clause.eval_cons,Literal.eval,p,q,r]

theorem hidden_unit_separation : hiddenUnit.Satisfiable ∧
    (∀ a, hiddenUnit.eval a = true → a 0 = true) ∧ check hiddenUnit [(0,true)] = false ∧
    ∀ k s, s ∈ learn hiddenUnit k → ¬ s ⊆ [(0,true)] := by
  have misses : check hiddenUnit [(0,true)] = false := by decide +kernel
  refine ⟨⟨fun _ => true,(hiddenUnit_eval _).mpr rfl⟩,fun a => (hiddenUnit_eval a).mp,misses,?_⟩
  intro k s used sub
  have found := check_of_learned used sub
  rw [misses] at found
  contradiction

end CanonicalResidual.BoundedInputResolution
