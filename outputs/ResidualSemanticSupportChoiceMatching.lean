import ResidualSemanticSupportChoiceMatchingLayout
import ResidualSemanticSupportPinnedChoices

/-! Recognize when the conflict relation is exactly the reuse of one common class. -/
namespace CanonicalResidual.SemanticSupport.ChoiceMatching

open Cslib.Logic.PL ProjectionWidth
open ChoicePair (Domain Model options offer allowed_initialized)

abbrev Tag := Choice × Choice

namespace Relations

def conflict (compat : Choice → Choice → Bool) (a b : Choice) : Bool :=
  (a.1 != b.1) && !compat a b

def near (compat : Choice → Choice → Bool) (pool : List Choice) (a b : Choice) : Bool :=
  (a == b || conflict compat a b) || pool.any (fun m => conflict compat a m && conflict compat m b)

def label (compat : Choice → Choice → Bool) (pool : List Choice) (a : Choice) : Choice :=
  (pool.find? (near compat pool a)).getD a

def tags (compat : Choice → Choice → Bool) (pool : List Choice) : List Tag := pool.map fun a => (a,label compat pool a)

def checkPair (compat : Choice → Choice → Bool) (a b : Tag) : Bool :=
  a.1.1 == b.1.1 || (compat a.1 b.1 == (a.2 != b.2))

def verified (compat : Choice → Choice → Bool) (ts : List Tag) : Bool := ts.all fun a => ts.all (checkPair compat a)

def Scheme (compat : Choice → Choice → Bool) (pool : List Choice) (color : Choice → Choice) : Prop :=
  ∀ a ∈ pool, ∀ b ∈ pool, a.1 ≠ b.1 → compat a b = decide (color a ≠ color b)

theorem verified_iff (compat : Choice → Choice → Bool) (pool : List Choice) :
    verified compat (tags compat pool) = true ↔ Scheme compat pool (label compat pool) := by
  have normalize (x y : Choice) : (x != y) = decide (x ≠ y) := Bool.eq_iff_iff.mpr (by simp [bne_iff_ne])
  simp only [verified,tags,List.all_eq_true,List.forall_mem_map,checkPair,Bool.or_eq_true,beq_iff_eq,normalize]
  constructor
  · intro h a ha b hb diff
    exact (h a ha b hb).resolve_left diff
  · intro h a ha b hb
    by_cases same : a.1 = b.1
    · exact Or.inl same
    · exact Or.inr (h a ha b hb same)

theorem conflicts_iff {compat : Choice → Choice → Bool} {pool : List Choice} {color : Choice → Choice}
    (shape : Scheme compat pool color) {a b : Choice} (ha : a ∈ pool) (hb : b ∈ pool) :
    conflict compat a b = true ↔ a.1 ≠ b.1 ∧ color a = color b := by
  by_cases same : a.1 = b.1
  · simp [conflict,same]
  · simp [conflict,same,shape a ha b hb same]

private theorem near_respects {compat : Choice → Choice → Bool} {pool : List Choice} {color : Choice → Choice}
    (shape : Scheme compat pool color) {a b : Choice} (ha : a ∈ pool) (hb : b ∈ pool)
    (close : near compat pool a b = true) : color a = color b := by
  simp only [near,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at close
  rcases close with (rfl | direct) | ⟨m,hm,first,second⟩
  · rfl
  · exact ((conflicts_iff shape ha hb).mp direct).2
  · exact (((conflicts_iff shape ha hm).mp first).2).trans (((conflicts_iff shape hm hb).mp second).2)

private theorem near_of_bridge {compat : Choice → Choice → Bool} {pool : List Choice} {color : Choice → Choice}
    (shape : Scheme compat pool color) {a b x : Choice} (ha : a ∈ pool) (hb : b ∈ pool) (hx : x ∈ pool)
    (apart : a.1 ≠ b.1) (link : color a = color b) (same : color a = color x) : near compat pool a x = true := by
  by_cases dim : a.1 = x.1
  · have first := (conflicts_iff shape ha hb).mpr ⟨apart,link⟩
    have second := (conflicts_iff shape hb hx).mpr ⟨fun eq => apart (dim.trans eq.symm),link.symm.trans same⟩
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨first,second⟩⟩))
  · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr ((conflicts_iff shape ha hx).mpr ⟨dim,same⟩))))

theorem label_found {compat : Choice → Choice → Bool} {pool : List Choice} {a : Choice} (ha : a ∈ pool) :
    label compat pool a ∈ pool ∧ near compat pool a (label compat pool a) = true := by
  unfold label
  cases h : pool.find? (near compat pool a) with
  | none => exact False.elim ((List.find?_eq_none.mp h) a ha (by simp [near]))
  | some chosen => exact ⟨List.mem_of_find?_eq_some h,List.find?_some h⟩

/-- Two hops suffice to recover a class representation whenever one exists on cross-row pairs. -/
theorem discovers_scheme {compat : Choice → Choice → Bool} {pool : List Choice} {color : Choice → Choice}
    (shape : Scheme compat pool color) : verified compat (tags compat pool) = true := by
  apply (verified_iff compat pool).mpr
  intro a ha b hb apart
  have agree : label compat pool a = label compat pool b ↔ color a = color b := by
    constructor
    · intro eq
      have af := label_found (compat := compat) ha
      have bf := label_found (compat := compat) hb
      exact (near_respects shape ha af.1 af.2).trans
        ((congrArg color eq).trans (near_respects shape hb bf.1 bf.2).symm)
    · intro eq
      have same : pool.find? (near compat pool a) = pool.find? (near compat pool b) := by
        apply List.find?_congr
        intro x hx
        apply Bool.eq_iff_iff.mpr
        exact ⟨fun h => near_of_bridge shape hb ha hx (Ne.symm apart) eq.symm
          (eq.symm.trans (near_respects shape ha hx h)),
          fun h => near_of_bridge shape ha hb hx apart eq (eq.trans (near_respects shape hb hx h))⟩
      unfold label
      rw [same]
      cases h : pool.find? (near compat pool b) with
      | some _ => rfl
      | none => exact False.elim ((List.find?_eq_none.mp h) b hb (by simp [near]))
  rw [shape a ha b hb apart]
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using not_congr agree.symm)

end Relations

def conflict (table : CNF Nat) :=
  Relations.conflict (fun a b => ChoicePath.compatible table a.2 b.2)

def near (table : CNF Nat) :=
  Relations.near (fun a b => ChoicePath.compatible table a.2 b.2)

def label (table : CNF Nat) :=
  Relations.label (fun a b => ChoicePath.compatible table a.2 b.2)

def tags (table : CNF Nat) :=
  Relations.tags (fun a b => ChoicePath.compatible table a.2 b.2)

def checkPair (table : CNF Nat) :=
  Relations.checkPair (fun a b => ChoicePath.compatible table a.2 b.2)

def verified (table : CNF Nat) :=
  Relations.verified (fun a b => ChoicePath.compatible table a.2 b.2)

def Scheme (table : CNF Nat) :=
  Relations.Scheme (fun a b => ChoicePath.compatible table a.2 b.2)

theorem verified_iff (table : CNF Nat) (pool : List Choice) :
    verified table (tags table pool) = true ↔ Scheme table pool (label table pool) :=
  Relations.verified_iff _ _

theorem discovers_scheme {table : CNF Nat} {pool : List Choice} {color : Choice → Choice}
    (shape : Scheme table pool color) : verified table (tags table pool) = true :=
  Relations.discovers_scheme shape

def rowColors (ts : List Tag) (d : Domain) : List Choice :=
  (ts.filter (fun t => t.1.1 == d.2)).map Prod.snd

def lists (ts : List Tag) (domains : List Domain) : Lists := domains.map (rowColors ts)

theorem at_zip (rows : CNF Nat) (i : Fin rows.length) : (rows[i.val],i.val) ∈ rows.zipIdx :=
  List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)

theorem read_zip {rows : CNF Nat} {d : Domain} (hd : d ∈ rows.zipIdx) :
    ∃ hi : d.2 < rows.length, rows[d.2] = d.1 := by
  exact List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hd)

theorem mark_mem {table : CNF Nat} {rows : CNF Nat} {d : Domain} (hd : d ∈ rows.zipIdx) {c : Choice} :
    c ∈ rowColors (tags table (options rows.zipIdx)) d ↔
      ∃ l ∈ d.1, label table (options rows.zipIdx) (offer d l) = c := by
  let pool := options rows.zipIdx
  constructor
  · intro hit
    obtain ⟨t,ht,val⟩ := List.mem_map.mp hit
    obtain ⟨listed,idx⟩ := List.mem_filter.mp ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp listed
    obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    have unique : (rows.zipIdx.map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range' _
    have equal : r = d := ChoicePair.eq_of_id unique hr hd (beq_iff_eq.mp idx)
    subst r
    exact ⟨l,hl,val⟩
  · rintro ⟨l,hl,rfl⟩
    have used : offer d l ∈ pool := ChoicePair.offer_mem hd hl
    exact List.mem_map.mpr ⟨(offer d l,label table pool (offer d l)),
      List.mem_filter.mpr ⟨List.mem_map_of_mem used,by simp [offer]⟩,rfl⟩

theorem model_iff_matching {table : CNF Nat} {rows : CNF Nat}
    (good : verified table (tags table (options rows.zipIdx)) = true) :
    Model (rows.zipIdx,ChoicePair.initialRelation table (options rows.zipIdx)) ↔
      Matchable (lists (tags table (options rows.zipIdx)) rows.zipIdx) := by
  let pool := options rows.zipIdx
  let ts := tags table pool
  let ds := lists ts rows.zipIdx
  have size : ds.length = rows.length := by simp [ds,lists]
  have shape := (verified_iff table pool).mp good
  have read (i : Fin rows.length) : ds[i.val]'(size.symm ▸ i.isLt) = rowColors ts (rows[i.val],i.val) := by
    simp [ds,lists,List.getElem_zipIdx]
  have membership (i : Fin rows.length) (c : Choice) :
      c ∈ ds[(Fin.cast size.symm i).val] ↔ ∃ l ∈ rows[i.val], label table pool (i.val,l) = c := by
    change c ∈ ds[i.val]'(size.symm ▸ i.isLt) ↔ _
    rw [read]
    exact mark_mem (at_zip rows i)
  constructor
  · rintro ⟨w,valid,pair⟩
    let pick (i : Fin ds.length) : Choice := label table pool (i.val,w i.val)
    have witness (i : Fin rows.length) : w i.val ∈ rows[i.val] := valid _ (at_zip rows i)
    have live (i : Fin rows.length) : (i.val,w i.val) ∈ pool := ChoicePair.offer_mem (at_zip rows i) (witness i)
    refine ⟨pick,?_,fun i => ?_⟩
    · intro i j eq
      by_contra diff
      let p := Fin.cast size i
      let q := Fin.cast size j
      have separated : p.val ≠ q.val := fun same => diff (Fin.ext same)
      have edge := pair _ (at_zip rows p) _ (at_zip rows q) separated
      have pass := ((allowed_initialized table pool _ _).mp edge).2.2
      have encoded : ChoicePath.compatible table (w p.val) (w q.val) =
          decide (label table pool (p.val,w p.val) ≠ label table pool (q.val,w q.val)) :=
        shape _ (live p) _ (live q) separated
      change ChoicePath.compatible table (w p.val) (w q.val) = true at pass
      rw [encoded] at pass
      exact (of_decide_eq_true pass) eq
    · exact (membership (Fin.cast size i) (pick i)).mpr ⟨w i.val,witness (Fin.cast size i),rfl⟩
  · rintro ⟨pick,distinct,used⟩
    have found (i : Fin rows.length) : ∃ l ∈ rows[i.val], label table pool (i.val,l) = pick (Fin.cast size.symm i) :=
      (membership i _).mp (used (Fin.cast size.symm i))
    classical
    let w (i : Nat) := if h : i < rows.length then Classical.choose (found ⟨i,h⟩) else (0,false)
    have fit (i : Fin rows.length) : w i.val ∈ rows[i.val] ∧
        label table pool (i.val,w i.val) = pick (Fin.cast size.symm i) := by
      simpa only [w,dite_eq_left i.isLt] using Classical.choose_spec (found i)
    refine ⟨w,?_,?_⟩
    · intro d hd
      obtain ⟨hi,eq⟩ := read_zip hd
      exact eq ▸ (fit ⟨d.2,hi⟩).1
    · intro a ha b hb apart
      obtain ⟨hi,eqA⟩ := read_zip ha
      obtain ⟨hj,eqB⟩ := read_zip hb
      let i : Fin rows.length := ⟨a.2,hi⟩
      let j : Fin rows.length := ⟨b.2,hj⟩
      have aLive := ChoicePair.offer_mem ha (eqA ▸ (fit i).1)
      have bLive := ChoicePair.offer_mem hb (eqB ▸ (fit j).1)
      have different : label table pool (offer a (w a.2)) ≠ label table pool (offer b (w b.2)) := by
        intro same
        have eq := distinct ((fit i).2.symm.trans (same.trans (fit j).2))
        exact apart (congrArg Fin.val eq)
      exact (allowed_initialized table pool _ _).mpr
        ⟨aLive,bLive,(shape _ aLive _ bLive apart).trans (decide_eq_true different)⟩

def checked (table : CNF Nat) (rows : CNF Nat) : Option Lists :=
  let ds := rows.zipIdx
  let marked := tags table (options ds)
  if verified table marked then some (lists marked ds) else none

def attempt (table : CNF Nat) (rows : CNF Nat) : Option Bool := (checked table rows).map decideMatch

theorem attempt_exact {table rows : CNF Nat} {b : Bool} (hit : attempt table rows = some b) :
    b = true ↔ Model (rows.zipIdx,ChoicePair.initialRelation table (options rows.zipIdx)) := by
  let ds := rows.zipIdx
  let marked := tags table (options ds)
  by_cases h : verified table marked = true
  · have eq : decideMatch (lists marked ds) = b := by simpa [attempt,checked,ds,marked,h] using hit
    exact eq ▸ ((decideMatch_exact _).trans (model_iff_matching h).symm)
  · simp [attempt,checked,ds,marked,h] at hit

end CanonicalResidual.SemanticSupport.ChoiceMatching
