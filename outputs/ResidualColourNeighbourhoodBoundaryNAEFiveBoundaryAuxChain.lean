import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryAuxLower

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

section Chain

variable {V : Type}

private def splits (l m yes no bit : Bool) : Prop :=
  ((l || m || bit) = true ∧ (!l || !m || !bit) = true) ∧
    ((!bit || yes) = true ∧ (bit || no) = true)

private theorem split_truth (l m yes no : Bool) (tail : (yes || no) = true) :
    ((l || m || yes) = true ∧ (!l || !m || no) = true) ↔ ∃ bit, splits l m yes no bit := by
  cases l <;> cases m <;> cases yes <;> cases no <;> simp_all [splits]

private theorem either_tail (a : V → Bool) {tail : Clause V} (nonempty : tail ≠ []) :
    (tail.eval a || tail.eval (fun x => !a x)) = true := by
  cases tail with
  | nil => contradiction
  | cons l tail =>
    rw [Clause.eval_cons,Clause.eval_cons,Literal.eval_complement]
    cases l.eval a <;> simp

private theorem split_assignment [DecidableEq V] (a : V → Bool) (l m : Literal V)
    {tail : Clause V} (nonempty : tail ≠ []) {u : V} (off : u ∉ (l :: m :: tail).map Prod.fst) :
    rowMix a (l :: m :: tail) ↔
      ∃ b : V → Bool, (∀ x, x ≠ u → b x = a x) ∧
        rowMix b [l,m,(u,true)] ∧ rowMix b ((u,false) :: tail) := by
  have name (k : Literal V) (used : k ∈ l :: m :: tail) : k.1 ≠ u := fun eq =>
    off (eq ▸ List.mem_map_of_mem (f := Prod.fst) used)
  have frontL : l.1 ≠ u := name l (List.mem_cons_self)
  have frontM : m.1 ≠ u := name m (List.mem_cons_of_mem _ List.mem_cons_self)
  have run (bit : Bool) :
      (rowMix (Function.update a u bit) [l,m,(u,true)] ∧
        rowMix (Function.update a u bit) ((u,false) :: tail)) ↔
          splits (l.eval a) (m.eval a) (tail.eval a) (tail.eval (fun x => !a x)) bit := by
    have keep : tail.eval (Function.update a u bit) = tail.eval a :=
      Clause.eval_congr (fun k hk => Function.update_of_ne (name k (by simp [hk])) ..)
    have keepNeg : tail.eval (fun x => !(Function.update a u bit x)) = tail.eval (fun x => !a x) :=
      Clause.eval_congr (fun k hk => congrArg Bool.not (Function.update_of_ne (name k (by simp [hk])) ..))
    obtain ⟨l,ls⟩ := l
    obtain ⟨m,ms⟩ := m
    simp [rowMix,splits,Clause.eval_cons,Literal.eval,Function.update_of_ne frontL,
      Function.update_of_ne frontM,keep,keepNeg,Bool.or_assoc,Bool.eq_not]
  have base : rowMix a (l :: m :: tail) ↔
      ∃ bit, splits (l.eval a) (m.eval a) (tail.eval a) (tail.eval (fun x => !a x)) bit := by
    simpa [rowMix,Clause.eval_cons,Bool.or_assoc] using
      split_truth (l.eval a) (m.eval a) (tail.eval a) (tail.eval (fun x => !a x)) (either_tail a nonempty)
  constructor
  · intro mixed
    obtain ⟨bit,yes⟩ := base.mp mixed
    exact ⟨Function.update a u bit,fun _ different => Function.update_of_ne different _ _,(run bit).mpr yes⟩
  · rintro ⟨b,agree,heads⟩
    have same : Function.update a u (b u) = b := by
      funext x
      by_cases eq : x = u
      · simp [eq]
      · exact (Function.update_of_ne eq _ _).trans (agree x eq).symm
    exact base.mpr ⟨b u,(run _).mp (same.symm ▸ heads)⟩

/-- Split a signed NAE row sequentially, reusing each supplied private name in two neighbors. -/
def chain (r : Clause V) : List V → CNF V
  | [] => [r]
  | u :: us =>
    match r with
    | l :: m :: a :: b :: tail => [l,m,(u,true)] :: chain ((u,false) :: a :: b :: tail) us
    | shorter => [shorter]

theorem chain_projection (r : Clause V) (privateNames : List V)
    (count : privateNames.length + 3 = r.length) (nodup : privateNames.Nodup)
    (away : ∀ x ∈ privateNames, x ∉ r.map Prod.fst) (a : V → Bool) :
    rowMix a r ↔ ∃ b : V → Bool,
      (∀ x ∉ privateNames, b x = a x) ∧ (chain r privateNames).evalNAE b = true := by
  classical
  induction privateNames generalizing r a with
  | nil =>
    constructor
    · intro yes
      exact ⟨a,fun _ _ => rfl,(models_iff ..).mpr (fun _ h => (List.mem_singleton.mp h).symm ▸ yes)⟩
    · rintro ⟨b,off,yes⟩
      have eq : b = a := funext (fun x => off x (by simp))
      rw [eq] at yes
      exact (models_iff ..).mp yes r (by simp [chain])
  | cons u us ih =>
    obtain _ | ⟨l,_ | ⟨m,_ | ⟨k,_ | ⟨q,rest⟩⟩⟩⟩ := r <;>
      try (simp only [List.length_cons,List.length_nil] at count; omega)
    let original : Clause V := l :: m :: k :: q :: rest
    let first : Clause V := [l,m,(u,true)]
    let second : Clause V := (u,false) :: k :: q :: rest
    have fresh : u ∉ original.map Prod.fst := away u List.mem_cons_self
    have disjoint : ∀ x ∈ us, x ∉ second.map Prod.fst := by
      intro x hx
      have notU : x ≠ u := fun eq => (List.nodup_cons.mp nodup).1 (eq ▸ hx)
      have outside := away x (List.mem_cons_of_mem u hx)
      simp [second,notU] at outside ⊢
      exact ⟨outside.2.2.1,outside.2.2.2⟩
    have agreeFirst {b c : V → Bool} (outside : ∀ x ∉ us, b x = c x) :
        rowMix b first ↔ rowMix c first := by
      apply row_congr
      intro x used
      apply outside
      have notL : l.1 ∉ us := fun hx => away _ (List.mem_cons_of_mem _ hx) (by simp)
      have notM : m.1 ∉ us := fun hx => away _ (List.mem_cons_of_mem _ hx) (by simp)
      have notU := (List.nodup_cons.mp nodup).1
      simp [first] at used
      rcases used with eq | eq | eq
      · simpa only [eq] using notL
      · simpa only [eq] using notM
      · simpa only [eq] using notU
    have secondCount : us.length + 3 = second.length := by
      simp [second] at *
      omega
    have split (p : V → Bool) := split_assignment p l m (tail := k :: q :: rest) (by simp) fresh
    have evaluate {b : V → Bool} :
        (chain original (u::us)).evalNAE b = true ↔
          rowMix b first ∧ (chain second us).evalNAE b = true := by
      simp only [chain,original,first,second,models_iff,List.forall_mem_cons]
    constructor
    · intro good
      obtain ⟨b,off,hFirst,hSecond⟩ := (split a).mp good
      obtain ⟨c,cOff,model⟩ := (ih second secondCount (List.nodup_cons.mp nodup).2 disjoint b).mp hSecond
      refine ⟨c,fun x live => ?_,evaluate.mpr ⟨(agreeFirst cOff).mpr hFirst,model⟩⟩
      have notU : x ≠ u := fun eq => live (List.mem_cons.mpr (.inl eq))
      have notUs : x ∉ us := fun hit => live (List.mem_cons_of_mem _ hit)
      exact (cOff x notUs).trans (off x notU)
    · rintro ⟨b,off,model⟩
      obtain ⟨hFirst,hRest⟩ := evaluate.mp model
      have hSecond := (ih second secondCount (List.nodup_cons.mp nodup).2 disjoint b).mpr
        ⟨b,fun _ _ => rfl,hRest⟩
      have all : rowMix b original := (split b).mpr ⟨b,fun _ _ => rfl,hFirst,hSecond⟩
      exact (row_congr (fun l used => off l.1 (fun hit => away _ hit (List.mem_map_of_mem used)))).mp all

theorem chain_size (r : Clause V) (privateNames : List V)
    (count : privateNames.length + 3 = r.length) :
    (chain r privateNames).length = privateNames.length + 1 ∧
      ∀ row ∈ chain r privateNames, row.length = 3 := by
  induction privateNames generalizing r with
  | nil =>
    refine ⟨rfl,fun row listed => ?_⟩
    have eq : row = r := List.mem_singleton.mp listed
    simpa [eq] using count.symm
  | cons u us ih =>
    obtain _ | ⟨l,_ | ⟨m,_ | ⟨k,_ | ⟨q,rest⟩⟩⟩⟩ := r <;>
      try (simp only [List.length_cons,List.length_nil] at count; omega)
    have tail : us.length + 3 = ((u,false) :: k :: q :: rest).length := by
      simp only [List.length_cons] at count ⊢
      omega
    obtain ⟨size,rows⟩ := ih _ tail
    refine ⟨by simp [chain,size],fun row seen => ?_⟩
    rcases List.mem_cons.mp seen with same | seen
    · simp [same]
    · exact rows row seen

end Chain

#print axioms chain_projection
#print axioms chain_size

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
