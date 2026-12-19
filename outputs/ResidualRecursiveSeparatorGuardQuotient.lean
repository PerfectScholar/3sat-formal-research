import ResidualRecursiveSeparatorPrune

/-! Group guards by equality of truth value on the binary background. -/
namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth
open Guarded (Query)

def same (table : CNF Nat) (r s : Clause Nat) : Bool :=
  BinaryAffine.localTest table r s && BinaryAffine.localTest table s r

private theorem signed_mem {q : Query} {r : Clause Nat} (listed : r ∈ q.2.1)
    {v : Nat} {b d : Bool} (seen : (v,b) ∈ r) : (v,d) ∈ Guarded.alphabet q :=
  ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ (List.mem_append_left _ listed),b,seen⟩))

theorem same_exact {q : Query} {r s : Clause Nat} (thin : Context.Binary q.1)
    (hr : r ∈ q.2.1) (hs : s ∈ q.2.1) :
    same (BinaryAffine.summary q.1 (Guarded.alphabet q)) r s = true ↔
      ∀ a,q.1.eval a = true → r.eval a = s.eval a := by
  have step {r s : Clause Nat} (hr : r ∈ q.2.1) (hs : s ∈ q.2.1) :=
    BinaryAffine.localTest_exact thin (names := Guarded.alphabet q) (p := r) (r := s)
      (fun ⟨_,_⟩ hl => signed_mem hr hl) (fun ⟨_,_⟩ hl => signed_mem hs hl)
  simp only [same,Bool.and_eq_true_iff,step hr hs,step hs hr]
  constructor
  · rintro ⟨one,two⟩ a base
    cases vr : r.eval a <;> cases vs : s.eval a
    · rfl
    · exact (Bool.false_ne_true (vr.symm.trans (two a base vs))).elim
    · exact (Bool.false_ne_true (vs.symm.trans (one a base vr))).elim
    · rfl
  · intro h
    exact ⟨fun a base vr => (h a base).symm.trans vr,fun a base vs => (h a base).trans vs⟩

def first (table : CNF Nat) (guards : CNF Nat) (r : Clause Nat) : Clause Nat :=
  (guards.find? fun s => same table r s).getD r

def table (q : Query) : CNF Nat := BinaryAffine.summary q.1 (Guarded.alphabet q)

def mergeUsing (p : Query × CNF Nat) : Query :=
  (p.1.1,(p.1.2.1.map (first p.2 p.1.2.1)).dedup,p.1.2.2)

def merge (q : Query) : Query := mergeUsing (q,table q)

theorem first_keeps_class {q : Query} {r : Clause Nat} (thin : Context.Binary q.1)
    (hr : r ∈ q.2.1) :
    first (table q) q.2.1 r ∈ q.2.1 ∧
      ∀ a,q.1.eval a = true → r.eval a = (first (table q) q.2.1 r).eval a := by
  cases e : q.2.1.find? (fun s => same (table q) r s) with
  | none => exact ⟨by simpa [first,e] using hr,by simp [first,e]⟩
  | some s =>
    have hs := List.mem_of_find?_eq_some e
    have exactness := (same_exact thin hr hs).mp (List.find?_some e)
    exact ⟨by simpa [first,e] using hs,by simpa [first,e] using exactness⟩

theorem first_eq_iff {q : Query} {r s : Clause Nat} (thin : Context.Binary q.1)
    (hr : r ∈ q.2.1) (hs : s ∈ q.2.1) :
    first (table q) q.2.1 r = first (table q) q.2.1 s ↔
      ∀ a,q.1.eval a = true → r.eval a = s.eval a := by
  constructor
  · intro eq a base
    exact ((first_keeps_class thin hr).2 a base).trans
      ((congrArg (fun t : Clause Nat => t.eval a) eq).trans ((first_keeps_class thin hs).2 a base).symm)
  · intro eq
    have matched : q.2.1.find? (fun t => same (table q) r t) =
        q.2.1.find? (fun t => same (table q) s t) := by
      apply List.find?_congr
      intro t ht
      apply Bool.eq_iff_iff.mpr
      unfold table
      rw [same_exact thin hr ht,same_exact thin hs ht]
      exact ⟨fun h a base => (eq a base).symm.trans (h a base),
        fun h a base => (eq a base).trans (h a base)⟩
    unfold first
    rw [matched]
    cases found : q.2.1.find? (fun t => same (table q) s t) with
    | none => exact ((List.find?_eq_none.mp found) s hs ((same_exact thin hs hs).mpr (by simp))).elim
    | some t => rfl

theorem merge_preserves {q : Query} (thin : Context.Binary q.1) (a : Nat → Bool) :
    Guarded.Holds (merge q) a ↔ Guarded.Holds q a := by
  constructor
  · rintro ⟨base,reduced,phase⟩
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr ?_,phase⟩
    intro r hr
    have has : first (table q) q.2.1 r ∈ (merge q).2.1 :=
      List.mem_dedup.mpr (List.mem_map_of_mem hr)
    exact ((first_keeps_class thin hr).2 a base).trans ((CNF.eval_eq_true_iff ..).mp reduced _ has)
  · rintro ⟨base,original,phase⟩
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr ?_,phase⟩
    intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
    exact (CNF.eval_eq_true_iff ..).mp original _ (first_keeps_class thin hr).1

theorem merge_rows_subset (q : Query) : (merge q).2.1 ⊆ q.2.1 := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  cases e : q.2.1.find? (fun s => same (table q) r s) with
  | none => simpa [first,e] using hr
  | some u => simpa [first,e] using List.mem_of_find?_eq_some e

theorem merge_unique {q : Query} {r s : Clause Nat} (thin : Context.Binary q.1)
    (hr : r ∈ (merge q).2.1) (hs : s ∈ (merge q).2.1)
    (eq : ∀ a,q.1.eval a = true → r.eval a = s.eval a) : r = s := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  apply (first_eq_iff thin hu hv).mpr
  intro a base
  exact ((first_keeps_class thin hu).2 a base).trans
    ((eq a base).trans ((first_keeps_class thin hv).2 a base).symm)

theorem merge_eq_self_of_distinct {q : Query} (thin : Context.Binary q.1) (nodup : q.2.1.Nodup)
    (separated : ∀ r ∈ q.2.1,∀ s ∈ q.2.1,r ≠ s →
      ¬ ∀ a,q.1.eval a = true → r.eval a = s.eval a) : merge q = q := by
  have each (r : Clause Nat) (hr : r ∈ q.2.1) : first (table q) q.2.1 r = r := by
    obtain ⟨hs,equal⟩ := first_keeps_class thin hr
    by_contra ne
    exact separated r hr _ hs (Ne.symm ne) equal
  have ordered : q.2.1.map (first (table q) q.2.1) = q.2.1 := by
    calc
      _ = q.2.1.map id := List.map_congr_left each
      _ = _ := List.map_id _
  change (q.1,(q.2.1.map (first (table q) q.2.1)).dedup,q.2.2) = q
  rw [ordered,List.dedup_eq_self.mpr nodup]

theorem merge_one_class {q : Query} {r : Clause Nat} {rest : CNF Nat} (thin : Context.Binary q.1)
    (head : q.2.1 = r :: rest) (equal : ∀ s ∈ q.2.1,∀ a,q.1.eval a = true → s.eval a = r.eval a) :
    (merge q).2.1 = [r] := by
  have first_eq (s : Clause Nat) (hs : s ∈ q.2.1) : first (table q) q.2.1 s = r := by
    have hr : r ∈ q.2.1 := by simp [head]
    have yes := (same_exact thin hs hr).mpr (equal s hs)
    change same (table q) s r = true at yes
    simp [first,head,yes]
  have selected : first (table q) q.2.1 r = r := first_eq r (by simp [head])
  have all : (q.2.1.map (first (table q) q.2.1)).dedup ⊆ [r] := by
    intro u hu
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hu)
    simp [first_eq s hs]
  have nd := List.nodup_dedup (q.2.1.map (first (table q) q.2.1))
  have live : r ∈ (q.2.1.map (first (table q) q.2.1)).dedup :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨r,by simp [head],selected⟩)
  change (q.2.1.map (first (table q) q.2.1)).dedup = [r]
  generalize (q.2.1.map (first (table q) q.2.1)).dedup = kept at all nd live ⊢
  cases kept with
  | nil => simp at live
  | cons x xs =>
    have eq : x = r := List.mem_singleton.mp (all List.mem_cons_self)
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have eq : y = r := List.mem_singleton.mp (all (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ((List.nodup_cons.mp nd).1 (eq ▸ List.mem_cons_self)).elim

theorem ready_of_single_guard {q : Query} {r : Clause Nat} (thin : Context.Binary q.1)
    (one : q.2.1 = [r]) (wide : r.length ≤ 3) : ready (q,assembled 0 q) = true := by
  have width : ∀ s ∈ q.2.1,s.length ≤ 3 := by
    intro s hs
    rw [one] at hs
    simpa only [List.mem_singleton.mp hs] using wide
  refine Bool.and_eq_true_iff.mpr ⟨(Context.widthCheck_exact _).mpr thin,Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr (fun s hs => decide_eq_true_eq.mpr (width s hs)),complete_iff.mpr ?_⟩⟩
  intro p listed
  apply discovered_direct
  by_cases none : p.2 = []
  · exact room_of_no_guard_names p (by rw [none]; rfl)
  · obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ none
    obtain ⟨z,_,hz⟩ := List.mem_map.mp listed
    have sNonempty : s ≠ [] := by
      have inside : s ∈ (Component.slice (ComponentFrames.frame q) z).2 := hz.symm ▸ hs
      obtain ⟨_,l,hl,_⟩ := TwoTerminal.mem_local.mp inside
      intro eq
      exact List.not_mem_nil (eq ▸ hl)
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ sNonempty
    have sub := piece_guard_subset listed
    have eqRow : ∀ t ∈ p.2,t = r := by
      intro t ht
      have here := sub ht
      rw [one] at here
      exact List.mem_singleton.mp here
    apply PackedCover.room_of_small_transversal (q := ComponentFrames.localQuery p)
      (fun t ht => width t (sub ht)) {l.1}
    · intro t ht
      have eq : t = s := (eqRow t ht).trans (eqRow s hs).symm
      exact ⟨l,eq.symm ▸ hl,by simp⟩
    · simp

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev G := Guarded.encQuery
private abbrev Q := FourCube.encQuad
private abbrev U := encPair (encPair C R) R

private theorem implies_poly :
    ComputableInPolyTime (fun u : (CNF Nat × Clause Nat) × Clause Nat =>
      BinaryAffine.localTest u.1.1 u.1.2 u.2) U encBool := by
  let p := fst U L
  let pin := cons' (snd U L) ((map ComponentFrames.flip_poly).comp p.snd')
  exact allWithInput (test := fun (u : (CNF Nat × Clause Nat) × Clause Nat) l =>
    BinaryAffine.blocked u.1.1 (l :: u.2.map Unate.flip))
    (fst (encPair C R) R).snd' (BinaryAffine.blocked_poly.comp (p.fst'.fst'.prod pin))

private theorem first_poly :
    ComputableInPolyTime (fun u : (CNF Nat × CNF Nat) × Clause Nat => first u.1.1 u.1.2 u.2)
      (encPair (encPair C C) R) R := by
  let I := encPair (encPair C C) R
  let p := fst I R
  let r := p.snd'
  let s := snd I R
  let t := p.fst'.fst'
  have same_poly := bool_and' (implies_poly.comp ((t.prod r).prod s))
    (implies_poly.comp ((t.prod s).prod r))
  have selected := findWithInput
    (test := fun (u : (CNF Nat × CNF Nat) × Clause Nat) s => same u.1.1 u.2 s)
    (fst (encPair C C) R).snd' same_poly
  apply (optionElimWithInput (body := fun _ s => s) selected (snd (encPair C C) R) (snd I R)).of_enc_eq
  intro u
  cases hit : u.1.2.find? (fun s => same u.1.1 u.2 s) <;> simp [first,hit]

theorem mergeUsing_poly : ComputableInPolyTime mergeUsing (encPair G C) G := by
  let I := encPair G C
  let q := fst G C
  let saved := snd G C
  let rows := q.snd'.fst'
  have choose := first_poly.comp (((saved.comp (fst I R)).prod (rows.comp (fst I R))).prod (snd I R))
  have classes := (AutarkyProfile.dedup_poly R).comp
    (mapWithInput (f := fun (q : Query × CNF Nat) r => first q.2 q.1.2.1 r) rows choose)
  exact q.fst'.prod (classes.prod q.snd'.snd')

theorem table_poly : ComputableInPolyTime table G C :=
  BinaryAffine.summary_poly.comp ((fst C (encPair C Q)).prod Guarded.alphabet_poly)

theorem merge_poly : ComputableInPolyTime merge G G :=
  mergeUsing_poly.comp (id'.prod table_poly)

def synthMerged (k : Nat) (q : Query) : Option (CNF Nat) :=
  if Context.widthCheck q.1 then synth k (merge q) else none

theorem synthMerged_exact {k : Nat} {q : Query} {g : CNF Nat}
    (hit : synthMerged k q = some g) :
    Context.Binary g ∧ ∀ a,g.eval a = true ↔ Guarded.Holds q a := by
  unfold synthMerged at hit
  split at hit
  · rename_i thin
    obtain ⟨width,correct⟩ := synth_exact hit
    exact ⟨width,fun a => (correct a).trans (merge_preserves ((Context.widthCheck_exact _).mp thin) a)⟩
  · contradiction

theorem synthMerged_poly (k : Nat) : ComputableInPolyTime (synthMerged k) G (encOption C) :=
  ((computableInPolyTime_all_length_le 2).comp (fst C (encPair C Q))).ite
    ((synth_poly k).comp merge_poly) (const none)

def decideMerged (k : Nat) (q : Query) : Option Bool := decideQuery k (merge q)

theorem decideMerged_exact {k : Nat} {q : Query} {b : Bool}
    (out : decideMerged k q = some b) :
    b = true ↔ ∃ a,Guarded.Holds q a := by
  have result := decideQuery_exact out
  have found : ready (merge q,assembled k (merge q)) = true := by
    by_contra missing
    simp [decideMerged,decideQuery,missing] at out
  have narrow : Context.Binary q.1 := (Context.widthCheck_exact _).mp (Bool.and_eq_true_iff.mp found).1
  exact result.trans (exists_congr fun a => merge_preserves narrow a)

theorem decideMerged_of_one_class {q : Query} {r : Clause Nat} {rest : CNF Nat} (thin : Context.Binary q.1)
    (head : q.2.1 = r :: rest) (wide : r.length ≤ 3)
    (equal : ∀ s ∈ q.2.1,∀ a,q.1.eval a = true → s.eval a = r.eval a) :
    ∃ b,decideMerged 0 q = some b :=
  decideQuery_of_ready (ready_of_single_guard thin (merge_one_class thin head equal) wide)

theorem decideMerged_of_class_bound {q : Query} {cap : Nat} (thin : Context.Binary q.1)
    (wide : ∀ r ∈ q.2.1,r.length ≤ 3) (few : (merge q).2.1.length ≤ cap) :
    ∃ b,decideMerged (3*cap) q = some b := by
  let u := merge q
  have width : ∀ r ∈ u.2.1,r.length ≤ 3 := fun r hr => wide r (merge_rows_subset q hr)
  have names : u.2.1.numVars ≤ 3*cap :=
    (CNF.numVars_le_mul_length width).trans (Nat.mul_le_mul_left 3 few)
  have completePlan : complete (assembled (3*cap) u) = true := by
    apply complete_iff.mpr
    intro p hp
    exact discover_of_guard_count _ p ((vars_le_of_rows (piece_guard_subset hp)).trans names)
  apply decideQuery_of_ready
  exact Bool.and_eq_true_iff.mpr ⟨(Context.widthCheck_exact u.1).mpr thin,
    Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun r hr => decide_eq_true_eq.mpr (width r hr)),completePlan⟩⟩

theorem decideMerged_poly (k : Nat) : ComputableInPolyTime (decideMerged k) G (encOption encBool) :=
  (decideQuery_poly k).comp merge_poly

end CanonicalResidual.FourCube.RecursiveSeparator.GuardQuotient
