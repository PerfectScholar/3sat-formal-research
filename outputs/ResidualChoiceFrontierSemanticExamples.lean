import ResidualChoiceFrontierSemanticNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.SemanticScope

open BlockSummary (agrees)

theorem universal_pivot {work : Nat} {ts : Network} {v : Nat} {x : Value}
    (used : v ∈ names (bucket ts v)) (fits : (names (bucket ts v)).length ≤ work)
    (common : ∀ t ∈ bucket ts v,∀ a,eval t (overwrite a v x) = true) :
    (emit work ts v).1 = [] := by
  have small : (visibleTable work ts v).1.length ≤ work := (List.length_filter_le ..).trans fits
  have universal (a : Assignment) : eval (emit work ts v) a = true := by
    have same : agrees (neighbors ts v) (overwrite a v x) a := by
      intro w hw
      simp [overwrite,(mem_neighbors.mp hw).2]
    exact (emit_exact used fits a).mpr ⟨overwrite a v x,same,fun t ht => common t ht a⟩
  have valid (a : Assignment) : eval (visibleTable work ts v) a = true :=
    (shrink_exact (t := visibleTable work ts v) small a).symm.trans (universal a)
  have empty : support work (visibleTable work ts v) ⊆ [] :=
    support_necessary (fun a b _ => (valid a).trans (valid b).symm)
  exact List.eq_nil_of_subset_nil empty

/-- The same value discharges each incident factor regardless of its other columns. -/
def SharedDischarge (work : Nat) (x : Value) (ts : Network) : Prop :=
  (∀ v ∈ names ts,(names (bucket ts v)).length ≤ work) ∧
  ∀ t ∈ ts,∀ v ∈ t.1,∀ a,eval t (overwrite a v x) = true

private theorem pivot_exists {ts : Network} {v : Nat} (used : v ∈ names ts) :
    v ∈ names (bucket ts v) := by
  obtain ⟨t,ht,seen⟩ := mem_names.mp used
  exact mem_names.mpr ⟨t,mem_bucket.mpr ⟨ht,seen⟩,seen⟩

private theorem discharged {work : Nat} {x : Value} {ts : Network} {v : Nat}
    (shape : SharedDischarge work x ts) (used : v ∈ names ts) : (emit work ts v).1 = [] :=
  universal_pivot (pivot_exists used) (shape.1 v used) (fun t ht a =>
    shape.2 t (mem_bucket.mp ht).1 v (mem_bucket.mp ht).2 a)

theorem discharge_preserves {work carry : Nat} {x : Value} {ts : Network}
    (shape : SharedDischarge work x ts) : SharedDischarge work x (advance work carry ts) := by
  cases candidate : select work carry ts with
  | none => simpa [advance,candidate] using shape
  | some result =>
    obtain ⟨p,used,hit⟩ := List.exists_of_findSome?_eq_some candidate
    have out : advance work carry ts = emit work ts p :: outside ts p := by
      simpa [advance,candidate] using (tryAt_info hit).2.2.2
    have empty := discharged shape used
    constructor
    · intro v hv
      have before := (advance_names work carry ts).1 hv
      rw [out] at hv ⊢
      have sub : names (bucket (emit work ts p :: outside ts p) v) ⊆ names (bucket ts v) := by
        intro w hw
        obtain ⟨t,ht,atT⟩ := mem_names.mp hw
        obtain ⟨inResult,atV⟩ := mem_bucket.mp ht
        rcases List.mem_cons.mp inResult with rfl | rest
        · exact (List.not_mem_nil (empty ▸ atV)).elim
        · exact mem_names.mpr ⟨t,mem_bucket.mpr ⟨(mem_outside.mp rest).1,atV⟩,atT⟩
      exact ((List.nodup_dedup _).length_le_of_subset sub).trans (shape.1 v before)
    · intro t ht v hv a
      rw [out] at ht
      rcases List.mem_cons.mp ht with rfl | rest
      · exact (List.not_mem_nil (empty ▸ hv)).elim
      · exact shape.2 t (mem_outside.mp rest).1 v hv a

theorem discharge_decides {work carry : Nat} {x : Value} {ts : Network}
    (shape : SharedDischarge work x ts) :
    ∃ b, decideEliminate work carry ts = some b ∧ (b = true ↔ Sat ts) := by
  have iterated (i : Nat) : SharedDischarge work x ((advance work carry)^[i] ts) := by
    induction i with
    | zero => exact shape
    | succ i ih => rw [Function.iterate_succ_apply']; exact discharge_preserves ih
  let remaining := close work carry ts
  have ready : SharedDischarge work x remaining := iterated _
  have stuck : select work carry remaining = none := close_stops ..
  have empty : names remaining = [] := by
    by_contra notEmpty
    obtain ⟨v,used⟩ := List.exists_mem_of_ne_nil (l := names remaining) notEmpty
    have present := pivot_exists used
    have fits := ready.1 v used
    have small := discharged ready used
    have found : tryAt work carry remaining v = some (emit work remaining v :: outside remaining v) := by
      simp [tryAt,present,fits,small]
    have absent := List.findSome?_eq_none_iff.mp stuck v used
    rw [found] at absent
    contradiction
  let verdict := BlockSummary.check remaining [] []
  have hit : decideEliminate work carry ts = some verdict := by
    change (if (names remaining).isEmpty then some verdict else none) = some verdict
    rw [empty]
    rfl
  exact ⟨verdict,hit,decideEliminate_exact hit⟩

namespace Examples

private def loose (x y : Nat) : Table :=
  ([x,y],palette.flatMap fun a => (palette.filter fun b => a.isNone || b.isNone).map fun b => [a,b])

private def tied (x y : Nat) : Table := ([x,y],palette.map fun a => [a,a])

private def triangle (f : Nat → Nat → Table) : Network := [f 0 1,f 1 2,f 2 0]

theorem same_scopes : (triangle loose).map Prod.fst = (triangle tied).map Prod.fst := rfl

theorem loose_needs_two_syntactic_columns :
    ∀ v ∈ names (triangle loose),(visibleTable 3 (triangle loose) v).1.length = 2 := by
  intro v hv
  have options : v = 1 ∨ v = 2 ∨ v = 0 := by
    simpa [names,triangle,loose] using hv
  rcases options with rfl | rfl | rfl <;> decide +kernel

theorem projected_controls :
    (emit 3 (triangle loose) 0).1 = [] ∧
    (emit 3 (triangle tied) 0).1.length = 2 ∧
    decideEliminate 3 1 (triangle loose) = some true ∧
    decideEliminate 3 1 (([],[])::triangle loose) = some false ∧
    decideEliminate 3 1 (triangle tied) = none ∧
    decideEliminate 3 2 (triangle tied) = some true := by
  decide +kernel

private theorem loose_eval (u v : Nat) (a : Assignment) :
    eval (loose u v) a = true ↔ a u = none ∨ a v = none := by
  cases first : a u <;> cases second : a v <;> simp [eval,loose,palette,first,second]

private def nextName (n i : Nat) : Nat := if i+1 = n then 0 else i+1
private def prevName (n v : Nat) : Nat := if v = 0 then n-1 else v-1

private theorem previous_of_next (n i : Nat) : prevName n (nextName n i) = i := by
  by_cases wrap : i+1 = n
  · simp [prevName,nextName,wrap]
    omega
  · simp [prevName,nextName,wrap]

def looseCycle (n : Nat) : Network := (List.range n).map fun i => loose i (nextName n i)

theorem loose_cycle_decided (n : Nat) : decideEliminate 3 0 (looseCycle n) = some true := by
  have uniform : SharedDischarge 3 none (looseCycle n) := by
    constructor
    · intro v _
      have covers : names (bucket (looseCycle n) v) ⊆ [v,nextName n v,prevName n v] := by
        intro u hu
        obtain ⟨t,ht,seen⟩ := mem_names.mp hu
        obtain ⟨source,atPivot⟩ := mem_bucket.mp ht
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp source
        have side : v = i ∨ v = nextName n i := by simpa [loose] using atPivot
        rcases side with rfl | step
        · exact List.mem_append_left [prevName n v] seen
        · have sourceName : prevName n v = i := by rw [step]; exact previous_of_next n i
          simp only [loose,List.mem_cons,List.not_mem_nil,or_false] at seen ⊢
          exact seen.elim (fun x => Or.inr (Or.inr (x.trans sourceName.symm))) (fun x => Or.inl (x.trans step.symm))
      exact (List.nodup_dedup _).length_le_of_subset covers
    · intro t ht v hv a
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      apply (loose_eval ..).mpr
      have side : v = i ∨ v = nextName n i := by simpa [loose] using hv
      rcases side with rfl | rfl
      · exact Or.inl (by simp [overwrite])
      · exact Or.inr (by simp [overwrite])
  have valid : Sat (looseCycle n) := by
    refine ⟨fun _ => none,?_⟩
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact (loose_eval ..).mpr (Or.inl rfl)
  obtain ⟨b,hit,ok⟩ := discharge_decides (carry := 0) uniform
  exact (ok.mpr valid) ▸ hit

end Examples
end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.SemanticScope
