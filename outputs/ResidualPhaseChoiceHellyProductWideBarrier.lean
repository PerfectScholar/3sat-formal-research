import ResidualPhaseChoiceHellyProductBarrierNative

/-! Two independent inequality pairs keep four clause supports distinct,
maximal and overlapping through the wide-check preprocessor. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Choice)
open Anchored (Data supports)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact legalize_poly legalize_valid)

def padding : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,false)],[(2,true),(3,true)],[(2,false),(3,false)]]

def padded (f : CNF Nat) : CNF Nat := padding ++ f.relabel (·+4)

set_option maxHeartbeats 6500000
set_option maxRecDepth 15000

theorem padded_satisfiable (f : CNF Nat) : (padded f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨u,yes⟩
    have right := Bool.and_eq_true_iff.mp (by simpa only [padded,CNF.eval_append] using yes)
    exact ⟨u ∘ (·+4),by simpa only [CNF.eval_relabel] using right.2⟩
  · rintro ⟨u,yes⟩
    let ext := fun v => if 4 ≤ v then u (v-4) else v % 2 == 1
    have onPads : padding.eval ext = true := by
      simp [padding,CNF.eval_cons,Clause.eval_cons,Literal.eval,ext]
    have eq : ext ∘ (·+4) = u := by
      funext v
      simp [ext,show 4 ≤ v+4 by omega]
    exact ⟨ext,by simp [padded,CNF.eval_append,onPads,CNF.eval_relabel,eq,yes]⟩

private theorem pad_index (f : CNF Nat) {k : Nat} (hk : k < 4) : k < (padded f).length := by
  simp only [padded,List.length_append]
  exact hk.trans_le (Nat.le_add_right 4 _)

private theorem pad_clause (f : CNF Nat) {k : Nat} (hk : k < 4) :
    (padded f)[k]'(pad_index f hk) = padding[k]'hk := List.getElem_append_left hk

private theorem literal_of_other_clause {f : CNF Nat} (legal : ∀ c ∈ f, 0 < c.length)
    {k j : Nat} (hk : k < 4) (hj : j < (padded f).length) (other : j ≠ k) :
    ∃ l ∈ (padded f)[j], l ∉ (padded f)[k]'(pad_index f hk) := by
  rw [pad_clause f hk]
  by_cases front : j < 4
  · rw [pad_clause f front]
    have checks : ∀ x y : Fin 4, x ≠ y → (padding[x.val]).any (fun l => !padding[y.val].contains l) = true := by decide
    obtain ⟨l,listed,missing⟩ := List.any_eq_true.mp (checks ⟨j,front⟩ ⟨k,hk⟩ (fun eq => other (congrArg Fin.val eq)))
    refine ⟨l,listed,fun seen => ?_⟩
    have hit : (padding[k]'hk).contains l = true := List.contains_iff_mem.mpr seen
    change (!(padding[k]'hk).contains l) = true at missing
    rw [hit] at missing
    contradiction
  · have right : padding.length ≤ j := Nat.le_of_not_gt front
    have inside : j - padding.length < (f.relabel (·+4)).length := by
      simp only [padded,List.length_append] at hj
      omega
    have pos : 0 < ((f.relabel (·+4))[j-padding.length]).length := by
      have ok (c : Clause Nat) (hc : c ∈ f.relabel (·+4)) : 0 < c.length := by
        obtain ⟨source,seen,rfl⟩ := List.mem_map.mp hc
        simpa [Clause.relabel] using legal source seen
      exact ok _ (List.getElem_mem inside)
    let row : Clause Nat := (f.relabel (·+4))[j-padding.length]'inside
    change 0 < row.length at pos
    rw [show (padded f)[j] = row from List.getElem_append_right right]
    obtain ⟨l,seen⟩ := List.exists_mem_of_ne_nil row (fun eq => by simp [eq] at pos)
    have rowMem := List.getElem_mem (l := f.relabel (·+4)) inside
    obtain ⟨c,_,eq⟩ := List.mem_map.mp rowMem
    have high : 4 ≤ l.1 := by
      change l ∈ (f.relabel (·+4))[j-padding.length]'inside at seen
      rw [← eq] at seen
      obtain ⟨⟨v,b⟩,_,rfl⟩ := List.mem_map.mp seen
      change 4 ≤ v+4
      omega
    have low : ∀ l ∈ padding[k]'hk, l.1 < 4 := by
      have check : ∀ k : Fin 4, (padding[k.val]).all (fun l => decide (l.1 < 4)) = true := by decide
      intro x seen
      exact of_decide_eq_true (List.all_eq_true.mp (check ⟨k,hk⟩) x seen)
    exact ⟨l,seen,fun no => (Nat.not_lt.mpr high) (low l no)⟩

theorem padding_retained {f : CNF Nat} (legal : ∀ c ∈ f, 0 < c.length) {k : Nat} (hk : k < 4) :
    (k,true) ∈ MaximalSupports.retained (localQuery (padded f)) := by
  let g := padded f
  have live : (k,true) ∈ (localQuery g).1.2.1 := by
    rw [query_values]
    exact List.mem_map_of_mem (List.mem_range.mpr (pad_index f hk))
  obtain ⟨w,kept,includes⟩ := MaximalSupports.some_retained_extends live
  have base := MaximalSupports.retained_subset _ kept
  rw [query_values] at base
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp base
  by_cases same : j = k
  · simpa only [same] using kept
  have bound := List.mem_range.mp hj
  obtain ⟨l,inOther,notInPad⟩ := literal_of_other_clause legal hk bound same
  obtain ⟨a,ha,pick⟩ := offer_of_literal bound inOther
  have allows := (clause_support_iff ha (pad_index f hk)).mpr (pick.symm ▸ notInPad)
  have impossible := (clause_support_iff ha bound).mp
    (MaximalSupports.mem_signature.mp (includes (MaximalSupports.mem_signature.mpr ⟨ha,allows⟩))).2
  exact (impossible (pick.symm ▸ inOther)).elim

theorem padded_width {f : CNF Nat} (legal : ∀ c ∈ f, 0 < c.length) :
    3 < (MaximalSupports.compress (localQuery (padded f))).1.2.1.length := by
  let four : List BinaryAffine.Lit := (List.range 4).map (·,true)
  have keeps : four ⊆ MaximalSupports.retained (localQuery (padded f)) := by
    intro w hw
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    exact padding_retained legal (List.mem_range.mp hk)
  have bound := (show four.Nodup by decide).length_le_of_subset keeps
  exact Nat.lt_of_lt_of_le (by decide : 3 < four.length) bound

private theorem pad_false_offer (f : CNF Nat) {v : Nat} (hv : v < 4) :
    ∃ a ∈ (localQuery (padded f)).2.2, a.2 = (v,false) := by
  have choices : ∀ v : Fin 4, ∃ j : Fin 4, (v.val,false) ∈ padding[j.val] := by decide
  obtain ⟨k,seen⟩ := choices ⟨v,hv⟩
  exact offer_of_literal (pad_index f k.isLt) ((pad_clause f k.isLt).symm ▸ seen)

theorem padded_overlaps {f : CNF Nat} (legal : ∀ c ∈ f, 0 < c.length) :
    let d := MaximalSupports.compress (localQuery (padded f))
    disjoint d (cells (tagged d)) = false := by
  let g := padded f
  let d := MaximalSupports.compress (localQuery g)
  have shapeD : shape d (tagged d) = true := query_shape _
  have one : (0,true) ∈ d.1.2.1 := padding_retained legal (by decide)
  have two : (2,true) ∈ d.1.2.1 := padding_retained legal (by decide)
  have coveredByBoth (a : Choice) (ha : a ∈ d.2.2) (lowOrHarmless : ¬ (a.2.1 < 4 ∧ a.2.2 = true)) :
      (supports d.1 (0,true) a && supports d.1 (2,true) a) = true := by
    apply Bool.and_eq_true_iff.mpr
    change supports (localQuery g).1 (0,true) a = true ∧ supports (localQuery g).1 (2,true) a = true
    rw [clause_support_iff ha (pad_index f (by decide : 0 < 4)),clause_support_iff ha (pad_index f (by decide : 2 < 4)),
      pad_clause f (by decide : 0 < 4),pad_clause f (by decide : 2 < 4)]
    constructor <;> intro seen <;> apply lowOrHarmless <;>
      rcases List.mem_pair.mp seen with h | h <;> rw [h] <;> decide
  have none : separated d (cells (tagged d)) (0,true) (2,true) ≠ true := by
    intro apart
    obtain ⟨cell,found,miss⟩ := List.any_eq_true.mp apart
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp found
    obtain ⟨⟨_,a⟩,seen,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
    obtain ⟨ha,rfl⟩ := tagged_spec.mp seen
    have existsBoth : ∃ b ∈ block (tagged d) (classOf d a),
        (supports d.1 (0,true) b && supports d.1 (2,true) b) = true := by
      by_cases bad : a.2.1 < 4 ∧ a.2.2 = true
      · obtain ⟨b,hb,eq⟩ := pad_false_offer f bad.1
        have sameName : b.2.1 = a.2.1 := by rw [eq]
        have ids := same_id_of_variable hb ha sameName
        have same : classOf d b = classOf d a := by
          by_contra distinct
          have ok := (shape_spec shapeD hb ha).mpr (Or.inr distinct)
          have polarity : b.2.2 = false := by rw [eq]
          simp [coherent,ids] at ok
          exact Bool.false_ne_true (polarity.symm.trans ((congrArg Prod.snd ok).trans bad.2))
        exact ⟨b,block_spec.mpr ⟨hb,same⟩,coveredByBoth b hb (by simp [eq])⟩
      · exact ⟨a,block_spec.mpr ⟨ha,rfl⟩,coveredByBoth a ha bad⟩
    have yes := List.any_eq_true.mpr existsBoth
    simp [yes] at miss
  apply Bool.eq_false_iff.mpr
  intro distinct
  have tested := List.all_eq_true.mp (List.all_eq_true.mp distinct (0,true) (List.mem_dedup.mpr one))
    (2,true) (List.mem_dedup.mpr two)
  exact none (by simpa using tested)

def reduceWide (f : CNF Nat) : Data := MaximalSupports.compress (localQuery (padded (legalize f)))

theorem reduce_wide_exact (f : CNF Nat) : ¬ AllCoherent (reduceWide f) ↔ f ∈ ThreeSAT :=
  (not_congr (MaximalSupports.compress_all_coherent _)).trans
    ((uncovered_iff_satisfiable _).trans ((padded_satisfiable _).trans (legalize_exact f)))

theorem reduce_wide_shape (f : CNF Nat) : shape (reduceWide f) (tagged (reduceWide f)) = true := query_shape _

theorem reduce_wide_bounds (f : CNF Nat) : 3 < (reduceWide f).1.2.1.length ∧
    disjoint (reduceWide f) (cells (tagged (reduceWide f))) = false :=
  ⟨padded_width (fun c hc => (legalize_valid f c hc).1),padded_overlaps (fun c hc => (legalize_valid f c hc).1)⟩

theorem wide_inspect_declines (f : CNF Nat) : inspect (reduceWide f) = none := by
  simp [inspect,reduce_wide_shape f,(reduce_wide_bounds f).2]

theorem wide_resolves_uses_fallback (f : CNF Nat) :
    ProductCoverage.resolves (trim (data (padded (legalize f)))) anchors privateTriple =
      (EdgeNeighborhood.inspectWide (reduceWide f) == some true) := by
  change (if (reduceWide f).1.2.1.length ≤ 3 then short (reduceWide f) else
    inspectWide (reduceWide f) == some true) = _
  simp [Nat.not_le.mpr (reduce_wide_bounds f).1,inspectWide,wide_inspect_declines f]

attribute [local irreducible] ComputableInPolyTime

theorem padded_poly : ComputableInPolyTime padded encCNF encCNF := by
  have relabel := CNF.computableInPolyTime_relabel (binary_add' (id' (encIn := encNat)) (const 4))
  exact listAppend' (const (encOut := encCNF) padding) relabel

theorem reduce_wide_poly : ComputableInPolyTime reduceWide encCNF encData :=
  MaximalSupports.compress_poly.comp (query_poly.comp (padded_poly.comp legalize_poly))

theorem P_eq_NP_of_overlapping_wide_cover (decideCover : Data → Bool)
    (time : ComputableInPolyTime decideCover encData encBool)
    (exactOnProducts : ∀ d, shape d (tagged d) = true → 3 < d.1.2.1.length →
      disjoint d (cells (tagged d)) = false → (decideCover d = true ↔ AllCoherent d))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !decideCover (reduceWide f))
    (bool_not.comp (time.comp reduce_wide_poly)) _ enc
  intro f
  have gate := reduce_wide_bounds f
  rw [← reduce_wide_exact f,← exactOnProducts (reduceWide f) (reduce_wide_shape f) gate.1 gate.2]
  cases decideCover (reduceWide f) <;> simp

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier
