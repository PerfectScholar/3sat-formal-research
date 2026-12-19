import ResidualScopeGuardOrderProfiles

/-! The two families have identical unsigned supports and different exact projections. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardOrder

open Cslib.Logic.PL
open GuardComponents (Query)

def key (p : Index) : Nat := 4*p.2 + if p.1 then 2 else 0

def scope (n : Nat) : List Nat := (indices n).map key

def guarded (twist : Bool) (n : Nat) (p : Index) : Clause Nat :=
  (key p,true) :: edge twist p.1 n p.2

def encode (twist : Bool) (n : Nat) : CNF Nat := (indices n).map (guarded twist n)

def query (twist : Bool) (n : Nat) : Query := (encode twist n,scope n)

def summary (twist : Bool) (n : Nat) : CNF Nat :=
  if twist then [(scope n).map (·,true)] else []

theorem key_injective : Function.Injective key := by
  rintro ⟨s,i⟩ ⟨t,j⟩ eq
  cases s <;> cases t <;> simp [key] at eq ⊢ <;> omega

theorem scope_length (n : Nat) : (scope n).length = 2*(n+2) := by
  simp [scope,indices_length]

theorem encode_length (twist : Bool) (n : Nat) : (encode twist n).length = 2*(n+2) := by
  simp [encode,indices_length]

private theorem key_even (p : Index) : key p % 2 = 0 := by
  obtain ⟨s,i⟩ := p
  cases s <;> simp [key] <;> omega

private theorem port_odd (twist side : Bool) (n i : Nat) : (port twist side n i).1 % 2 = 1 := by
  simp only [port]
  split
  · rfl
  split
  · rfl
  cases side <;> simp [wire] <;> omega

private theorem port_off (twist side : Bool) (n i : Nat) :
    (port twist side n i).1 ∉ scope n := by
  intro used
  obtain ⟨p,_,eq⟩ := List.mem_map.mp used
  have even := key_even p
  rw [eq,port_odd] at even
  contradiction

theorem guarded_split {n : Nat} {p : Index} (used : p ∈ indices n) (twist : Bool) :
    inner (scope n) (guarded twist n p) = [(key p,true)] ∧
      outer (scope n) (guarded twist n p) = edge twist p.1 n p.2 := by
  have live : key p ∈ scope n := List.mem_map_of_mem used
  have u := port_off twist p.1 n p.2
  have v := port_off twist p.1 n (p.2+1)
  simp [guarded,edge,SemanticMinorityGuards.flip,inner,outer,live,u,v]

theorem width_shape (twist : Bool) (n : Nat) :
    ∀ r ∈ encode twist n, r.length = 3 ∧ (inner (scope n) r).length = 1 ∧
      (outer (scope n) r).length = 2 := by
  intro r found
  obtain ⟨p,used,rfl⟩ := List.mem_map.mp found
  obtain ⟨inside,outside⟩ := guarded_split used twist
  exact ⟨rfl,congrArg List.length inside,congrArg List.length outside⟩

private theorem same_port_name (twist side : Bool) (n i : Nat) :
    (port twist side n i).1 = (port false side n i).1 := by
  by_cases a : i = 0 <;> by_cases b : i = n+2 <;> simp [port,a,b]

theorem same_unsigned (n : Nat) :
    (encode true n).map (List.map Prod.fst) = (encode false n).map (List.map Prod.fst) := by
  simp only [encode,List.map_map]
  apply List.map_congr_left
  intro p _
  simp [guarded,edge,SemanticMinorityGuards.flip,same_port_name]

private theorem shared_edge {n i : Nat} (inside : i < n+2) (twist side : Bool)
    {l : Literal Nat} (used : l ∈ edge twist side n i) :
    ∃ j, j < n+2 ∧ j ≠ i ∧ ∃ r ∈ edge twist side n j, r.1 = l.1 := by
  simp only [edge,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · by_cases first : i = 0
    · subst i
      refine ⟨n+1,by omega,by omega,port twist side n (n+1+1),by simp [edge],?_⟩
      have last : n+1+1 = n+2 := by omega
      simp [SemanticMinorityGuards.flip,port,last]
    · have prev : i-1+1 = i := by omega
      exact ⟨i-1,by omega,by omega,port twist side n i,
        by simp [edge,prev],rfl⟩
  · by_cases last : i+1 = n+2
    · refine ⟨0,by omega,by omega,SemanticMinorityGuards.flip (port twist side n 0),by simp [edge],?_⟩
      simp [SemanticMinorityGuards.flip,port,last]
    · exact ⟨i+1,by omega,by omega,SemanticMinorityGuards.flip (port twist side n (i+1)),
        by simp [edge],rfl⟩

theorem shared_boundary (twist : Bool) (n : Nat) {p : Index} (used : p ∈ indices n)
    {l : Literal Nat} (lit : l ∈ edge twist p.1 n p.2) :
    l.1 ∈ GuardPrivate.boundary (GuardComponents.splitRows (query twist n)) [(key p,true)] := by
  obtain ⟨j,size,off,r,seen,same⟩ := shared_edge (indices_mem.mp used) twist p.1 lit
  let q : Index := (p.1,j)
  have other : q ∈ indices n := (indices_mem (p := q)).mpr size
  have different : q ≠ p := fun eq => off (congrArg Prod.snd eq)
  have keysDiff : [(key q,true)] ≠ ([(key p,true)] : Clause Nat) := by
    intro eq
    exact different (key_injective (congrArg Prod.fst (List.singleton_inj.mp eq)))
  have inBlock (a : Index) (ha : a ∈ indices n) :
      ([(key a,true)],edge twist a.1 n a.2) ∈ GuardComponents.splitRows (query twist n) := by
    obtain ⟨inside,outside⟩ := guarded_split ha twist
    exact List.mem_map.mpr ⟨guarded twist n a,List.mem_map_of_mem ha,by rw [show (query twist n).2 = scope n from rfl,inside,outside]⟩
  apply GuardPrivate.boundary_mem.mpr
  constructor
  · exact CNF.mem_vars.mpr ⟨_,GuardUnits.group_spec.mpr ⟨_,inBlock p used,rfl,rfl⟩,l.2,by simpa using lit⟩
  · apply CNF.mem_vars.mpr
    refine ⟨edge twist q.1 n q.2,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨inBlock q other,by simp [keysDiff]⟩,rfl⟩,r.2,?_⟩
    have eq : (l.1,r.2) = r := Prod.ext same.symm rfl
    exact eq.symm ▸ seen

private def active (n : Nat) (x : Nat → Bool) : List Index :=
  (indices n).filter fun p => !(x (key p))

private theorem missing_active (n : Nat) (x : Nat → Bool) :
    (¬ indices n ⊆ active n x) ↔ ∃ p ∈ indices n, x (key p) = true := by
  classical
  constructor
  · intro missing
    by_contra! no
    apply missing
    intro p hp
    exact List.mem_filter.mpr ⟨hp,by simp [Bool.eq_false_of_not_eq_true (no p hp)]⟩
  · rintro ⟨p,hp,yes⟩ cover
    have off := (List.mem_filter.mp (cover hp)).2
    simp [yes] at off

private theorem encoded_eval (twist : Bool) (n : Nat) (x a : Nat → Bool) :
    (encode twist n).eval (blend (scope n) x a) = true ↔
      (guards twist n (active n x)).eval a = true := by
  unfold encode guards
  rw [CNF.eval_map_eq_true_iff,CNF.eval_map_eq_true_iff]
  have localEval (p : Index) (used : p ∈ indices n) :
      (guarded twist n p).eval (blend (scope n) x a) =
        (x (key p) || (edge twist p.1 n p.2).eval a) := by
    obtain ⟨inside,out⟩ := guarded_split used twist
    rw [eval_blend,inside,out]
    simp [Clause.eval_cons,Literal.eval]
  constructor
  · intro good p chosen
    obtain ⟨used,off⟩ := List.mem_filter.mp chosen
    have h := good p used
    rw [localEval p used] at h
    simp [show x (key p) = false by simpa using off] at h
    exact h
  · intro good p used
    rw [localEval p used]
    cases bit : x (key p)
    · have chosen : p ∈ active n x := List.mem_filter.mpr ⟨used,by simp [bit]⟩
      simpa using good p chosen
    · simp

theorem projection_characterization (twist : Bool) (n : Nat) (x : Nat → Bool) :
    (∃ a, (encode twist n).eval (blend (scope n) x a) = true) ↔
      twist = false ∨ ∃ p ∈ indices n, x (key p) = true := by
  simp only [encoded_eval]
  exact (guards_sat (List.filter_sublist.subset : active n x ⊆ indices n) twist).trans
    (or_congr Iff.rfl (missing_active n x))

theorem summary_exact (twist : Bool) (n : Nat) (x : Nat → Bool) :
    (summary twist n).eval x = true ↔ ∃ a, (encode twist n).eval (blend (scope n) x a) = true := by
  rw [projection_characterization]
  cases twist
  · simp [summary]
  · rw [show summary true n = [(scope n).map (·,true)] from rfl]
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.true_eq_false,false_or,Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,used,yes⟩
      obtain ⟨v,live,rfl⟩ := List.mem_map.mp used
      obtain ⟨p,known,rfl⟩ := List.mem_map.mp live
      exact ⟨p,known,yes⟩
    · rintro ⟨p,known,yes⟩
      exact ⟨(key p,true),List.mem_map_of_mem (List.mem_map_of_mem known),yes⟩

theorem decoder_impossible {n k : Nat} (cap : k < 2*(n+2)) :
    ¬ ∃ predict : (List Index → Bool) → (List Index → List Index → Bool) → Bool,
      ∀ twist : Bool, predict (feasibleTable twist n k) (entailmentTable twist n) = true ↔
        ∃ a, (encode twist n).eval (blend (scope n) (fun _ => false) a) = true := by
  rintro ⟨predict,correct⟩
  have possible := (projection_characterization false n (fun _ => false)).mpr (Or.inl rfl)
  have yes := (correct false).mpr possible
  rw [← same_feasible_table cap,← same_entailment_table n] at yes
  have impossible := (projection_characterization true n (fun _ => false)).mp ((correct true).mp yes)
  simp at impossible

theorem necessary_width (n : Nat) (f : CNF Nat)
    (exactOn : ∀ x, f.eval x = true ↔ ∃ a, (encode true n).eval (blend (scope n) x a) = true) :
    ∃ r ∈ f, 2*(n+2) ≤ (r : Clause Nat).length := by
  let zero : Nat → Bool := fun _ => false
  have fail : f.eval zero = false := Bool.eq_false_of_not_eq_true (fun yes => by
    have no := (projection_characterization true n zero).mp ((exactOn zero).mp yes)
    simp [zero] at no)
  obtain ⟨r,used,blocked⟩ := false_clause fail
  have positives : ∀ l ∈ r, (l : Literal Nat).2 = true := by
    intro l seen
    rcases l with ⟨v,s⟩
    cases s
    · have yes : r.eval zero = true := (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),seen,rfl⟩
      rw [blocked] at yes
      contradiction
    · rfl
  have subset : (scope n).map (·,true) ⊆ r := by
    intro l known
    obtain ⟨v,seen,rfl⟩ := List.mem_map.mp known
    obtain ⟨p,live,eq⟩ := List.mem_map.mp seen
    let x (w : Nat) := decide (w = v)
    have yes := (projection_characterization true n x).mpr (Or.inr ⟨p,live,by simp [x,eq]⟩)
    have row := (CNF.eval_eq_true_iff ..).mp ((exactOn x).mpr yes) r used
    obtain ⟨z,found,hit⟩ := (Clause.eval_eq_true_iff ..).mp row
    have sign := positives z found
    have name : z.1 = v := by simpa [x,sign] using hit
    have same : z = (v,true) := Prod.ext name sign
    exact same ▸ found
  have keys := (indices_nodup n).map key_injective
  have literals := keys.map (fun _ _ h => congrArg Prod.fst h : Function.Injective (·,true))
  have size := literals.length_le_of_subset subset
  exact ⟨r,used,by simpa [indices_length] using size⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardOrder
