import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsWideInterface
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.BigOperators

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

open SignedSharing (Form Triple Source)

private def hidden (k : Nat) (f : Form) : Names :=
  (Pivot.names f).dedup.filter (fun x => k ≤ x)

private theorem names_count (f : Form) : (Pivot.names f).length = 3*f.length := by
  induction f with
  | nil => rfl
  | cons r tail ih =>
    simp only [Pivot.names,List.flatMap_cons,List.length_append,Pivot.rowNames,List.length_cons,List.length_nil]
    change 3 + (Pivot.names tail).length = 3 * (tail.length + 1)
    rw [ih,Nat.mul_succ,Nat.add_comm]

private theorem hidden_count (k : Nat) (f : Form) : (hidden k f).length ≤ 3*f.length :=
  (List.length_filter_le ..).trans ((List.dedup_sublist _).length_le.trans_eq (names_count f))

private theorem hidden_live {k : Nat} {f : Form} {x : Nat} (known : x ∈ Pivot.names f) (old : k ≤ x) :
    x ∈ hidden k f := List.mem_filter.mpr ⟨List.mem_dedup.mpr known,decide_eq_true old⟩

private def denseName (k : Nat) (f : Form) (x : Nat) : Nat :=
  if x < k then x else k+(hidden k f).idxOf x

private def restoreName (k : Nat) (f : Form) (x : Nat) : Nat :=
  if x < k then x else (hidden k f).getD (x-k) 0

private theorem restore_dense {k : Nat} {f : Form} {x : Nat} (used : x ∈ Pivot.names f) :
    restoreName k f (denseName k f x) = x := by
  by_cases old : x < k
  · simp [denseName,restoreName,old]
  · have live := hidden_live used (Nat.le_of_not_gt old)
    have cap := List.idxOf_lt_length_of_mem live
    have lookup : (hidden k f).getD ((hidden k f).idxOf x) 0 = x := by
      rw [List.getD_eq_getElem _ _ cap,List.getElem_idxOf cap]
    simpa [denseName,restoreName,old,Nat.not_lt.mpr (Nat.le_add_right k ((hidden k f).idxOf x))] using lookup

theorem densely_renamed_exact {k : Nat} (f : Form) (a : Phase k) :
    Interface (f.map (Pivot.rename (denseName k f))) a ↔ Interface f a := by
  have boundary (x : Nat) (hx : x < k) : denseName k f x = x := by simp [denseName,hx]
  constructor
  · rintro ⟨b,model,fixed⟩
    refine ⟨b ∘ denseName k f,fun r hr => model _ (List.mem_map_of_mem hr),?_⟩
    intro x hx
    simpa only [Function.comp_apply,boundary x hx] using fixed x hx
  · rintro ⟨b,model,fixed⟩
    refine ⟨b ∘ restoreName k f,fun t used => ?_,fun x hx => by simpa [restoreName,hx] using fixed x hx⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    change SignedSharing.rowHolds r (b ∘ restoreName k f ∘ denseName k f)
    exact (Ports.row_congr (fun x hx => congrArg b (restore_dense (List.mem_flatMap.mpr ⟨r,hr,hx⟩)))).mpr (model r hr)

private theorem denseName_bound {k : Nat} {f : Form} {x : Nat} (used : x ∈ Pivot.names f) :
    denseName k f x < k+3*f.length := by
  by_cases earlier : x < k
  · simpa [denseName,earlier] using earlier.trans_le (Nat.le_add_right k (3*f.length))
  · have seen := hidden_live used (Nat.le_of_not_gt earlier)
    have place := (List.idxOf_lt_length_of_mem seen).trans_le (hidden_count k f)
    simpa [denseName,earlier] using Nat.add_lt_add_left place k

abbrev RowCode (n : Nat) := Fin n × Fin n × Fin n

abbrev FormulaCode (k r : Nat) := Fin r → RowCode (k+3*r)

def uncode {n : Nat} (t : RowCode n) : Triple := (t.1.val,t.2.1.val,t.2.2.val)

def decode {k r : Nat} (p : FormulaCode k r) : Form := List.ofFn fun j => uncode (p j)

private def asCode {n : Nat} (t : Triple) (bound : ∀ v ∈ Pivot.rowNames t, v < n) : RowCode n :=
  (⟨t.1,bound _ (by simp [Pivot.rowNames])⟩,
    ⟨t.2.1,bound _ (by simp [Pivot.rowNames])⟩,⟨t.2.2,bound _ (by simp [Pivot.rowNames])⟩)

theorem encoding_count (k r : Nat) : Fintype.card (FormulaCode k r) = (k+3*r)^(3*r) := by
  simp only [FormulaCode,RowCode,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
  have cube (n : Nat) : n*(n*n) = n^3 := by ring
  rw [cube, ← Nat.pow_mul]

theorem formula_has_code {k r : Nat} (nonzero : 0 < k) {f : Form} (small : f.length ≤ r) :
    ∃ p : FormulaCode k r, ∀ a : Phase k, Interface (decode p) a ↔ Interface f a := by
  let denseRows := f.map (Pivot.rename (denseName k f))
  let padded : Form := denseRows ++ List.replicate (r-f.length) (0,0,0)
  have exactLen : padded.length = r := by
    dsimp [padded,denseRows]
    simp only [List.length_append,List.length_replicate,List.length_map]
    omega
  have allNames (t : Triple) (used : t ∈ padded) : ∀ x ∈ Pivot.rowNames t, x < k+3*r := by
    intro x hx
    rcases List.mem_append.mp used with inPrefix | padding
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inPrefix
      change x ∈ (Pivot.rowNames s).map (denseName k f) at hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact (denseName_bound (List.mem_flatMap.mpr ⟨s,hs,hv⟩)).trans_le
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
    · obtain rfl := List.eq_of_mem_replicate padding
      have zero : x = 0 := by simpa [Pivot.rowNames] using hx
      subst x
      omega
  let p (i : Fin r) : RowCode (k+3*r) :=
    have live : i.val < padded.length := exactLen.symm ▸ i.isLt
    asCode (padded[i.val]'live) (allNames _ (List.getElem_mem live))
  have decoding : decode (k := k) p = padded := by
    apply List.ext_getElem
    · simpa only [decode,List.length_ofFn] using exactLen.symm
    · intro i hi hj
      simp only [decode,List.getElem_ofFn]
      rfl
  refine ⟨p,fun a => ?_⟩
  rw [decoding,← densely_renamed_exact f a]
  constructor
  · rintro ⟨b,works,keep⟩
    exact ⟨b,fun t ht => works t (List.mem_append_left _ ht),keep⟩
  · rintro ⟨b,works,keep⟩
    refine ⟨b,fun t ht => ?_,keep⟩
    rcases List.mem_append.mp ht with inPrefix | padding
    · exact works t inPrefix
    · obtain rfl := List.eq_of_mem_replicate padding
      exact .inl rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
