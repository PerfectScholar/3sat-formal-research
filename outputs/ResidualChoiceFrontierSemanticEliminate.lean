import ResidualChoiceFrontierSemanticScope

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.SemanticScope

open BlockSummary (agrees profile profile_exact)

def bucket (ts : Network) (v : Nat) : Network := ts.filter fun t => t.1.contains v
def outside (ts : Network) (v : Nat) : Network := ts.filter fun t => !t.1.contains v
def neighbors (ts : Network) (v : Nat) : List Nat :=
  (names (bucket ts v)).filter (· != v)

def visibleTable (work : Nat) (ts : Network) (v : Nat) : Table :=
  profile work (neighbors ts v) [v] (bucket ts v)

def emit (work : Nat) (ts : Network) (v : Nat) : Table :=
  shrink work (visibleTable work ts v)

theorem mem_bucket {ts : Network} {v : Nat} {t : Table} :
    t ∈ bucket ts v ↔ t ∈ ts ∧ v ∈ t.1 := by
  simp [bucket]

theorem mem_outside {ts : Network} {v : Nat} {t : Table} :
    t ∈ outside ts v ↔ t ∈ ts ∧ v ∉ t.1 := by
  simp [outside]

theorem mem_neighbors {ts : Network} {v w : Nat} :
    w ∈ neighbors ts v ↔ w ∈ names (bucket ts v) ∧ w ≠ v := by
  simp [neighbors]

private theorem monotone_names {left right : Network} (sub : left ⊆ right) : names left ⊆ names right := by
  intro v hv
  obtain ⟨t,used,seen⟩ := mem_names.mp hv
  exact mem_names.mpr ⟨t,sub used,seen⟩

private theorem from_bucket {ts : Network} {v : Nat} : names (bucket ts v) ⊆ names ts :=
  monotone_names (fun _ h => (mem_bucket.mp h).1)

theorem emit_scope {work : Nat} {ts : Network} {v : Nat} :
    (emit work ts v).1 ⊆ neighbors ts v := fun _ h => (mem_support.mp h).1

theorem emit_exact {work : Nat} {ts : Network} {v : Nat} (used : v ∈ names (bucket ts v))
    (fits : (names (bucket ts v)).length ≤ work) (a : Assignment) :
    eval (emit work ts v) a = true ↔ ∃ x,agrees (neighbors ts v) x a ∧ Holds (bucket ts v) x := by
  have fitVisible : (neighbors ts v).length ≤ work := (List.length_filter_le ..).trans fits
  have subset : (neighbors ts v ++ [v]).dedup ⊆ names (bucket ts v) := by
    intro w hw
    rcases List.mem_append.mp (List.mem_dedup.mp hw) with other | this
    · exact (mem_neighbors.mp other).1
    · exact (List.mem_singleton.mp this).symm ▸ used
  have span : (neighbors ts v ++ [v]).dedup.length ≤ work :=
    ((List.nodup_dedup _).length_le_of_subset subset).trans fits
  have scope : ∀ t ∈ bucket ts v,t.1 ⊆ neighbors ts v ++ [v] := by
    intro t ht w hw
    by_cases same : w = v
    · exact List.mem_append_right _ (List.mem_singleton.mpr same)
    · exact List.mem_append_left _ (mem_neighbors.mpr ⟨mem_names.mpr ⟨t,ht,hw⟩,same⟩)
  rw [emit,shrink_exact (t := visibleTable work ts v) fitVisible]
  exact profile_exact span scope a

def tryAt (work carry : Nat) (ts : Network) (v : Nat) : Option Network :=
  let scope := names (bucket ts v)
  if scope.contains v && decide (scope.length ≤ work) then
    let t := emit work ts v
    if t.1.length ≤ carry then some (t::outside ts v) else none
  else none

theorem tryAt_info {work carry : Nat} {ts out : Network} {v : Nat}
    (hit : tryAt work carry ts v = some out) :
    v ∈ names (bucket ts v) ∧ (names (bucket ts v)).length ≤ work ∧
      (emit work ts v).1.length ≤ carry ∧ out = emit work ts v :: outside ts v := by
  simp [tryAt] at hit
  exact ⟨hit.1.1,hit.1.2,hit.2.1,hit.2.2.symm⟩

theorem tryAt_exact {work carry : Nat} {ts out : Network} {v : Nat}
    (hit : tryAt work carry ts v = some out) : Sat out ↔ Sat ts := by
  obtain ⟨used,small,_,rfl⟩ := tryAt_info hit
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,same,valid⟩ := (emit_exact used small a).mp (ok _ List.mem_cons_self)
    let patched := overwrite a v (b v)
    refine ⟨patched,?_⟩
    intro t ht
    by_cases appears : v ∈ t.1
    · have included := mem_bucket.mpr ⟨ht,appears⟩
      have agree (u : Nat) (hu : u ∈ t.1) : patched u = b u := by
        by_cases self : u = v
        · subst u
          simp [patched,overwrite]
        · have live : u ∈ neighbors ts v := mem_neighbors.mpr ⟨mem_names.mpr ⟨t,included,hu⟩,self⟩
          simpa [patched,overwrite,self] using (same u live).symm
      exact (eval_congr agree).trans (valid t included)
    · have agree (u : Nat) (hu : u ∈ t.1) : patched u = a u := by
        have ne : u ≠ v := fun eq => appears (eq ▸ hu)
        simp [patched,overwrite,ne]
      exact (eval_congr agree).trans (ok t (List.mem_cons_of_mem _ (mem_outside.mpr ⟨ht,appears⟩)))
  · rintro ⟨a,ok⟩
    refine ⟨a,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | other
    · exact (emit_exact used small a).mpr ⟨a,fun _ _ => rfl,fun t ht => ok t (mem_bucket.mp ht).1⟩
    · exact ok t (mem_outside.mp other).1

theorem tryAt_names {work carry : Nat} {ts out : Network} {v : Nat}
    (hit : tryAt work carry ts v = some out) :
    names out ⊆ names ts ∧ v ∉ names out ∧ (names out).length < (names ts).length := by
  obtain ⟨present,_,_,rfl⟩ := tryAt_info hit
  let result := emit work ts v :: outside ts v
  have kept (w : Nat) (hw : w ∈ names result) : w ∈ names ts ∧ w ≠ v := by
    obtain ⟨t,ht,hv⟩ := mem_names.mp hw
    rcases List.mem_cons.mp ht with rfl | tail
    · have h := mem_neighbors.mp (emit_scope hv)
      exact ⟨from_bucket h.1,h.2⟩
    · have h := mem_outside.mp tail
      exact ⟨mem_names.mpr ⟨t,h.1,hv⟩,fun eq => h.2 (eq ▸ hv)⟩
  have gone : v ∉ names result := fun h => (kept v h).2 rfl
  have sub : v::names result ⊆ names ts := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | later
    · exact from_bucket present
    · exact (kept w later).1
  have shorter := (List.nodup_cons.mpr ⟨gone,List.nodup_dedup _⟩).length_le_of_subset sub
  exact ⟨fun w hw => (kept w hw).1,gone,by simpa using shorter⟩

theorem emit_row_length {work : Nat} {ts : Network} {v : Nat} {w : Word}
    (used : w ∈ (emit work ts v).2) : w.length = (emit work ts v).1.length := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact List.length_map _

theorem emit_rows_bound (work : Nat) (ts : Network) (v : Nat) :
    (emit work ts v).2.length ≤ (ConsequenceClosure.shortWords palette work).length := by
  let t := visibleTable work ts v
  let out := support work t
  let ns := (out ++ t.1).dedup
  let good := (samples work ns).filter (BlockSummary.check [t] ns)
  change ((good.map fun w => out.map (read ns w)).dedup).length ≤ _
  calc
    _ ≤ (good.map fun w => out.map (read ns w)).length := (List.dedup_sublist _).length_le
    _ = good.length := List.length_map _
    _ ≤ (samples work ns).length := List.length_filter_le ..
    _ ≤ _ := List.length_filter_le ..

def select (work carry : Nat) (ts : Network) : Option Network :=
  (names ts).findSome? (tryAt work carry ts)

def advance (work carry : Nat) (ts : Network) : Network := (select work carry ts).getD ts

theorem advance_exact (work carry : Nat) (ts : Network) : Sat (advance work carry ts) ↔ Sat ts := by
  cases selected : select work carry ts with
  | none => simp [advance,selected]
  | some result =>
    obtain ⟨v,_,hit⟩ := List.exists_of_findSome?_eq_some selected
    simpa [advance,selected] using tryAt_exact hit

theorem advance_names (work carry : Nat) (ts : Network) :
    names (advance work carry ts) ⊆ names ts ∧
      (select work carry ts = none ∨ (names (advance work carry ts)).length < (names ts).length) := by
  cases selected : select work carry ts with
  | none => simp [advance,selected]
  | some result =>
    obtain ⟨v,_,hit⟩ := List.exists_of_findSome?_eq_some selected
    have h := tryAt_names hit
    simpa [advance,selected] using And.intro h.1 h.2.2

def close (work carry : Nat) (ts : Network) : Network :=
  (advance work carry)^[(names ts).length] ts

theorem close_exact (work carry : Nat) (ts : Network) : Sat (close work carry ts) ↔ Sat ts := by
  have steps (k : Nat) : Sat ((advance work carry)^[k] ts) ↔ Sat ts := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_exact ..).trans ih
  exact steps _

theorem close_stops (work carry : Nat) (ts : Network) : select work carry (close work carry ts) = none := by
  have finished (n : Nat) (ts : Network) (fuel : (names ts).length ≤ n) :
      select work carry ((advance work carry)^[n] ts) = none := by
    induction n generalizing ts with
    | zero =>
      have empty : names ts = [] := List.length_eq_zero_iff.mp (by omega)
      simp [select,empty]
    | succ n ih =>
      rcases (advance_names work carry ts).2 with still | decreases
      · have fixed : advance work carry ts = ts := by simp [advance,still]
        rw [Function.iterate_fixed fixed,still]
      · rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact finished _ _ le_rfl

def decideEliminate (work carry : Nat) (ts : Network) : Option Bool :=
  let remaining := close work carry ts
  if (names remaining).isEmpty then some (BlockSummary.check remaining [] []) else none

theorem decideEliminate_exact {work carry : Nat} {ts : Network} {b : Bool}
    (hit : decideEliminate work carry ts = some b) : b = true ↔ Sat ts := by
  let residue := close work carry ts
  change (if (names residue).isEmpty then some (BlockSummary.check residue [] []) else none) = some b at hit
  split at hit
  · rename_i endScopes
    cases hit
    have assignments (t : Table) (ht : t ∈ residue) (a : Assignment) : eval t (read [] []) = eval t a :=
      eval_congr (fun v hv => (List.not_mem_nil (List.isEmpty_iff.mp endScopes ▸ mem_names.mpr ⟨t,ht,hv⟩)).elim)
    have closedIFF : Holds residue (read [] []) ↔ Sat residue := by
      constructor
      · exact fun h => ⟨read [] [],h⟩
      · rintro ⟨a,h⟩
        exact fun t ht => (assignments t ht a).trans (h t ht)
    exact (BlockSummary.check_iff.trans closedIFF).trans (close_exact work carry ts)
  · contradiction

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.SemanticScope
