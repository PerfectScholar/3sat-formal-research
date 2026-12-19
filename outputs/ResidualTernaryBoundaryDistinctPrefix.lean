import ResidualTernaryBoundaryBatchNative
import ResidualTernaryControlEliminationExamples

/-! On genuine ternary clauses with distinct signed prefixes, preparation gives one block per clause. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.DistinctPrefix

open Cslib.Logic.PL
open ProjectionWidth.Unate (flip)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)
open PhaseJoin.AffinePropagationBarrier (admissible admissible_iff)

def single (t : Triple) : Block := ([[t.2.1],[t.2.2,flip t.1]],[[t.2.2,t.1]])

theorem single_block (t : Triple) (tag : Nat) : blockFor [(t,(tag,false))] tag = single t := by
  simp [blockFor,groupRows,specialize,specializeRow,single]

theorem single_injective : Function.Injective single := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ eq
  simp [single] at eq
  obtain ⟨⟨rfl,_,_⟩,rfl,rfl⟩ := eq
  rfl

theorem single_model (t : Triple) (a : Assignment) : Model (single t) a ↔ (literals t).eval a = true := by
  rw [← single_block t 0,singleton_model]

theorem single_names (t : Triple) (v : Nat) : v ∈ names (single t) ↔
    v = t.1.1 ∨ v = t.2.1.1 ∨ v = t.2.2.1 := by
  rcases t with ⟨⟨x,b⟩,⟨y,c⟩,⟨z,d⟩⟩
  cases b <;> cases c <;> cases d <;>
    simp [names,CNF.mem_distinctVars,CNF.vars,single,ProjectionWidth.Unate.flip] <;> tauto

private theorem only_one {α : Type} [DecidableEq α] {xs : List α} {a : α} (distinct : xs.Nodup)
    (present : a ∈ xs) : xs.filter (· == a) = [a] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    by_cases h : x = a
    · subst x
      have no : xs.filter (· == a) = [] := List.filter_eq_nil_iff.mpr fun y hy => by
        by_cases eq : y = a
        · subst y
          exact (fresh hy).elim
        · simp [eq]
      simp [no]
    · have used : a ∈ xs := (List.mem_cons.mp present).resolve_left (Ne.symm h)
      simp [h,ih nd used]

private def index (ts : List Triple) (t : Triple) : Nat := (keys ts).idxOf (headPair t)

private theorem index_inj {ts : List Triple} (nd : (ts.map headPair).Nodup)
    {t u : Triple} (ht : t ∈ ts) (hu : u ∈ ts) (eq : index ts t = index ts u) : t = u := by
  have key : headPair t ∈ keys ts := List.mem_dedup.mpr (List.mem_map_of_mem ht)
  exact List.inj_on_of_nodup_map nd ht hu ((List.idxOf_inj key).mp eq)

private theorem selected_single {ts : List Triple} (nd : (ts.map headPair).Nodup)
    {t : Triple} (ht : t ∈ ts) : groupRows (ts.map (mark (keys ts))) (index ts t) = [mark (keys ts) t] := by
  unfold groupRows
  rw [List.filter_map]
  have same : ts.filter ((fun r : Row => r.2.1 == index ts t) ∘ mark (keys ts)) =
      ts.filter (· == t) := by
    apply List.filter_congr
    intro u hu
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,mark,beq_iff_eq]
    exact ⟨index_inj nd hu ht,fun h => h ▸ rfl⟩
  rw [same,only_one (nd.of_map headPair) ht]
  rfl

private theorem ternary_identity (t : Triple) : tripleOf (literals t) = t := by
  rcases t with ⟨x,y,z⟩
  rfl

theorem legalize_literals (ts : List Triple) : legalize (ts.map literals) = ts.map literals := by
  have good : admissible (ts.map literals) = true := (admissible_iff _).mpr (by
    intro c hc
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hc
    simp [literals])
  simp [legalize,good]

private theorem parsed (ts : List Triple) : (ts.map literals).map tripleOf = ts := by
  calc
    _ = ts.map id := by
      rw [List.map_map]
      exact List.map_congr_left (fun t _ => ternary_identity t)
    _ = _ := List.map_id ts

theorem attach_literals (ts : List Triple) : attach (ts.map literals) = ts.map (mark (keys ts)) := by
  simp only [attach,parsed]

private theorem empty_binary {ts : List Triple} {rows : Input}
    (source_eq : source rows = ts.map literals) (genuine : ∀ t ∈ ts, (literals t).Nodup) : Context.binary rows = [] := by
  rw [Context.binary,source_eq]
  apply List.filter_eq_nil_iff.mpr
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
  rw [List.dedup_eq_self.mpr (genuine t ht)]
  simp [literals]

theorem one_group_literals (ts : List Triple) : Context.oneGroup (ts.map literals) = ts.map (fun t => (t,(0,false))) := by
  have ran := congrArg (List.map (fun t : Triple => (t,(0,false)))) (parsed ts)
  simpa only [Context.oneGroup,List.map_map,Function.comp_def] using ran

theorem one_group_binary (ts : List Triple) (genuine : ∀ t ∈ ts, (literals t).Nodup) :
    Context.binary (Context.oneGroup (ts.map literals)) = [] := by
  apply empty_binary (ts := ts) _ genuine
  simp [one_group_literals,source,List.map_map,Function.comp_def]

theorem within_iff_size (ts : List Triple) (unique : (ts.map headPair).Nodup) (cap : Nat) :
    within cap (attach (legalize (ts.map literals))) = true ↔ ts.length ≤ cap := by
  rw [legalize_literals,attach_literals,within_iff]
  have keySize : (keys ts).length = ts.length := by
    simp [keys,List.dedup_eq_self.mpr unique]
  constructor
  · intro h
    by_contra off
    have pos : cap < (keys ts).length := by rw [keySize]; omega
    have used : (keys ts)[cap] ∈ keys ts := List.getElem_mem pos
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    have idx : index ts t = cap := by
      unfold index
      rw [eq]
      exact (List.nodup_dedup _).idxOf_getElem cap pos
    have val : index ts t < cap := h _ (List.mem_map_of_mem ht)
    exact (Nat.lt_irrefl cap) (idx ▸ val)
  · intro h r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    have key : headPair t ∈ keys ts := List.mem_dedup.mpr (List.mem_map_of_mem ht)
    exact (List.idxOf_lt_length_of_mem key).trans_le (keySize.symm ▸ h)

theorem prepare_exact_bank (ts : List Triple) (unique : (ts.map headPair).Nodup)
    (genuine : ∀ t ∈ ts, (literals t).Nodup) : prepare (ts.map literals) = ([],ts.map single) := by
  have original : source (ts.map (mark (keys ts))) = ts.map literals := by
    simp [source,List.map_map,Function.comp_def,mark]
  rw [prepare,legalize_literals,attach_literals]
  apply Prod.ext
  · change Context.binary (ts.map (mark (keys ts))) = []
    exact empty_binary original genuine
  · let rows := ts.map (mark (keys ts))
    have plain : ts.Nodup := unique.of_map headPair
    have tags : (ts.map (index ts)).Nodup := plain.map_on (fun _ ht _ hu eq => index_inj unique ht hu eq)
    have mapped : (groups rows) = ts.map (index ts) := by
      change ((rows.map fun r => r.2.1).dedup) = _
      simp only [rows,List.map_map]
      exact List.dedup_eq_self.mpr tags
    have one (t : Triple) (ht : t ∈ ts) : blockFor rows (index ts t) = single t := by
      have eq := selected_single unique ht
      change (specialize (groupRows rows (index ts t)) (fun _ => false),
        specialize (groupRows rows (index ts t)) (fun _ => true)) = _
      rw [eq]
      simp [mark,specialize,specializeRow,single]
    change ((groups rows).map (blockFor rows)).dedup = ts.map single
    have compiled : (ts.map (blockFor rows ∘ index ts)) = ts.map single :=
      List.map_congr_left (fun t ht => one t ht)
    rw [mapped,List.map_map,compiled,List.dedup_eq_self.mpr (plain.map single_injective)]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.DistinctPrefix
