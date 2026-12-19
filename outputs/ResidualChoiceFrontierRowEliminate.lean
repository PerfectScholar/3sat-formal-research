import ResidualChoiceFrontierRowNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection

def pieces (work carry : Nat) (ts : Network) (v : Nat) : Network :=
  factorize carry (SemanticScope.emit work ts v)

def usable (work : Nat) (ts : Network) (v : Nat) : Bool :=
  let scope := names (SemanticScope.bucket ts v)
  scope.contains v && decide (scope.length ≤ work)

def fitsParts (carry : Nat) (fs : Network) : Bool := fs.all fun t => decide (t.1.length ≤ carry)

def tryFactor (work carry : Nat) (ts : Network) (v : Nat) : Option Network :=
  if usable work ts v then
    let out := pieces work carry ts v
    if fitsParts carry out then some (out ++ SemanticScope.outside ts v) else none
  else none

theorem tryFactor_info {work carry : Nat} {ts out : Network} {v : Nat}
    (hit : tryFactor work carry ts v = some out) :
    v ∈ names (SemanticScope.bucket ts v) ∧ (names (SemanticScope.bucket ts v)).length ≤ work ∧
      (∀ t ∈ pieces work carry ts v,t.1.length ≤ carry) ∧
      out = pieces work carry ts v ++ SemanticScope.outside ts v := by
  change (if usable work ts v then
    if fitsParts carry (pieces work carry ts v) then
      some (pieces work carry ts v ++ SemanticScope.outside ts v) else none
    else none) = some out at hit
  split at hit
  · rename_i before
    split at hit
    · rename_i fits
      have present := Bool.and_eq_true_iff.mp before
      exact ⟨List.contains_iff_mem.mp present.1,of_decide_eq_true present.2,
        fun t ht => of_decide_eq_true (List.all_eq_true.mp fits t ht),(Option.some.inj hit).symm⟩
    · contradiction
  · contradiction

private theorem emit_width {work : Nat} {ts : Network} {v : Nat}
    (fits : (names (SemanticScope.bucket ts v)).length ≤ work) :
    (SemanticScope.emit work ts v).1.length ≤ work := by
  exact (List.length_filter_le ..).trans ((List.length_filter_le ..).trans fits)

private theorem old_rule {work : Nat} {ts : Network} {v : Nat}
    (used : v ∈ names (SemanticScope.bucket ts v))
    (fits : (names (SemanticScope.bucket ts v)).length ≤ work) :
    SemanticScope.tryAt work work ts v = some (SemanticScope.emit work ts v :: SemanticScope.outside ts v) := by
  simp [SemanticScope.tryAt,used,fits,emit_width fits]

theorem factorize_in_context (cap : Nat) (t : Table) (context : Network) :
    Sat (factorize cap t ++ context) ↔ Sat (t::context) := by
  unfold Sat
  apply exists_congr
  intro a
  constructor
  · intro valid x hx
    rcases List.mem_cons.mp hx with rfl | remainder
    · exact (factorize_exact cap x a).mp (fun f hf => valid f (List.mem_append_left _ hf))
    · exact valid x (List.mem_append_right _ remainder)
  · intro valid x hx
    rcases List.mem_append.mp hx with reduced | remainder
    · exact (factorize_exact cap t a).mpr (valid t List.mem_cons_self) x reduced
    · exact valid x (List.mem_cons_of_mem _ remainder)

theorem tryFactor_exact {work carry : Nat} {ts out : Network} {v : Nat}
    (hit : tryFactor work carry ts v = some out) : Sat out ↔ Sat ts := by
  obtain ⟨used,fits,_,rfl⟩ := tryFactor_info hit
  exact (factorize_in_context ..).trans (SemanticScope.tryAt_exact (old_rule used fits))

theorem tryFactor_names {work carry : Nat} {ts out : Network} {v : Nat}
    (hit : tryFactor work carry ts v = some out) :
    names out ⊆ names ts ∧ v ∉ names out ∧ (names out).length < (names ts).length := by
  obtain ⟨used,fits,_,rfl⟩ := tryFactor_info hit
  have old := SemanticScope.tryAt_names (old_rule used fits)
  have sub : names (pieces work carry ts v ++ SemanticScope.outside ts v) ⊆
      names (SemanticScope.emit work ts v :: SemanticScope.outside ts v) := by
    intro x seen
    obtain ⟨t,ht,used⟩ := mem_names.mp seen
    rcases List.mem_append.mp ht with reduced | unchanged
    · exact mem_names.mpr ⟨_,List.mem_cons_self,factorize_scope reduced used⟩
    · exact mem_names.mpr ⟨t,List.mem_cons_of_mem _ unchanged,used⟩
  exact ⟨fun _ h => old.1 (sub h),fun h => old.2.1 (sub h),
    ((List.nodup_dedup _).length_le_of_subset sub).trans_lt old.2.2⟩

theorem pieces_count {work carry : Nat} {ts : Network} {v : Nat}
    (fits : (names (SemanticScope.bucket ts v)).length ≤ work) :
    (pieces work carry ts v).length ≤ work+1 := by
  let t := SemanticScope.emit work ts v
  have width : t.1.length ≤ work := emit_width fits
  have parts : (blocks carry t).length ≤ t.1.length := by
    refine (List.dedup_sublist _).length_le.trans ?_
    rw [List.length_map]
    exact (List.dedup_sublist _).length_le
  change ((blocks carry t).map (project t)).length+1 ≤ _
  rw [List.length_map]
  omega

def selectFactor (work carry : Nat) (ts : Network) : Option Network :=
  (names ts).findSome? (tryFactor work carry ts)

def advanceFactor (work carry : Nat) (ts : Network) : Network := (selectFactor work carry ts).getD ts

theorem advanceFactor_exact (work carry : Nat) (ts : Network) :
    Sat (advanceFactor work carry ts) ↔ Sat ts := by
  cases selected : selectFactor work carry ts with
  | none => simp [advanceFactor,selected]
  | some out =>
    obtain ⟨_,_,found⟩ := List.exists_of_findSome?_eq_some selected
    simpa [advanceFactor,selected] using tryFactor_exact found

theorem advanceFactor_names (work carry : Nat) (ts : Network) :
    names (advanceFactor work carry ts) ⊆ names ts ∧
      (selectFactor work carry ts = none ∨ (names (advanceFactor work carry ts)).length < (names ts).length) := by
  cases selected : selectFactor work carry ts with
  | none => simp [advanceFactor,selected]
  | some out =>
    obtain ⟨_,_,found⟩ := List.exists_of_findSome?_eq_some selected
    have h := tryFactor_names found
    simpa [advanceFactor,selected] using And.intro h.1 h.2.2

def closeFactor (work carry : Nat) (ts : Network) : Network :=
  (advanceFactor work carry)^[(names ts).length] ts

theorem closeFactor_exact (work carry : Nat) (ts : Network) : Sat (closeFactor work carry ts) ↔ Sat ts := by
  have round (n : Nat) : Sat ((advanceFactor work carry)^[n] ts) ↔ Sat ts := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (advanceFactor_exact ..).trans ih
  exact round _

theorem closeFactor_stops (work carry : Nat) (ts : Network) :
    selectFactor work carry (closeFactor work carry ts) = none := by
  have finish (n : Nat) (ts : Network) (room : (names ts).length ≤ n) :
      selectFactor work carry ((advanceFactor work carry)^[n] ts) = none := by
    induction n generalizing ts with
    | zero =>
      have empty : names ts = [] := List.length_eq_zero_iff.mp (by omega)
      simp [selectFactor,empty]
    | succ n ih =>
      rcases (advanceFactor_names work carry ts).2 with still | down
      · have fixed : advanceFactor work carry ts = ts := by simp [advanceFactor,still]
        rw [Function.iterate_fixed fixed,still]
      · rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact finish _ _ le_rfl

def decideFactor (work carry : Nat) (ts : Network) : Option Bool :=
  SemanticScope.decideEliminate work carry (closeFactor work carry ts)

theorem decideFactor_exact {work carry : Nat} {ts : Network} {b : Bool}
    (found : decideFactor work carry ts = some b) : b = true ↔ Sat ts :=
  (SemanticScope.decideEliminate_exact found).trans (closeFactor_exact work carry ts)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection
