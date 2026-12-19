import ResidualPrivateLinkBatchPacking
import AffineConditionalSyndromeSharedChoiceNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open BooleanWitnessAlgebra.Conditional.Syndrome
open BatchPacking (demand demand_cons demand_append demand_perm pack pack_sound pack_lift pack_width_count)

set_option maxHeartbeats 1450000
set_option maxRecDepth 25000

abbrev Lit := Literal Nat
abbrev Key := Lit × Lit
abbrev Snapshot := (Nat × List Nat) × CNF Nat

def normalize (f : CNF Nat) : CNF Nat := f.map List.dedup

def released (f g : CNF Nat) : List Nat :=
  f.distinctVars.filter fun v => !g.distinctVars.contains v

def snapshot (f : CNF Nat) : Snapshot :=
  let g := normalize (Saturation.close f)
  ((f.length,released f g),g)

def pairRow (key : Key) : Clause Nat := [key.1,key.2]

def covers (key : Key) (r : Clause Nat) : Bool :=
  decide (4 ≤ r.length) && (r.contains key.1 && r.contains key.2)

def group (f : CNF Nat) (key : Key) : CNF Nat := f.filter (covers key)

def others (f : CNF Nat) (key : Key) : CNF Nat := f.filter (fun r => !covers key r)

def remove (key : Key) (r : Clause Nat) : Clause Nat :=
  r.filter (fun l => l != key.1 && l != key.2)

def factored (x : Nat) (f : CNF Nat) (key : Key) : CNF Nat :=
  others f key ++ SharedChoice.commonEncode x (pairRow key) ((group f key).map (remove key))

def keys (f : CNF Nat) : List Key :=
  let ls := f.flatten.dedup
  ls.flatMap fun l => ls.map (Prod.mk l)

theorem keys_length (f : CNF Nat) :
    (keys f).length = f.flatten.dedup.length * f.flatten.dedup.length := by
  have count (xs ys : Clause Nat) :
      (xs.flatMap fun x => ys.map (Prod.mk x)).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [Nat.succ_mul,Nat.add_comm,ih]
  exact count _ _

/-- Count the savings and available private names without building candidate encodings. -/
def good (q : Snapshot) (key : Key) : Bool :=
  let m := (group q.2 key).length
  (key.1.1 != key.2.1) && !q.1.2.isEmpty && decide (2 ≤ m) &&
    decide (demand q.2 + 1 ≤ q.1.2.length + m) &&
    decide (q.2.length + demand q.2 + 1 < q.1.1 + m)

def choose (q : Snapshot) : Option Key := (keys q.2).find? (good q)

def emit (q : Snapshot) (key : Key) : CNF Nat :=
  pack q.1.2.tail (factored (q.1.2.headD 0) q.2 key)

def offer (f : CNF Nat) : Option (CNF Nat) :=
  let q := snapshot f
  (choose q).map (emit q)

private theorem normalize_eval (f : CNF Nat) (a : Nat → Bool) :
    (normalize f).eval a = true ↔ f.eval a = true := by
  simp only [normalize,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_eq_true_iff,List.mem_dedup]

private theorem normalize_vars (f : CNF Nat) (v : Nat) : v ∈ (normalize f).vars ↔ v ∈ f.vars := by
  simp only [CNF.mem_vars,normalize,List.mem_map]
  constructor
  · rintro ⟨r,⟨s,hs,rfl⟩,b,on⟩
    exact ⟨s,hs,b,List.mem_dedup.mp on⟩
  · rintro ⟨r,hr,b,on⟩
    exact ⟨r.dedup,⟨r,hr,rfl⟩,b,List.mem_dedup.mpr on⟩

private theorem group_spec {f : CNF Nat} {key : Key} {r : Clause Nat} (seen : r ∈ group f key) :
    r ∈ f ∧ 4 ≤ r.length ∧ key.1 ∈ r ∧ key.2 ∈ r := by
  simpa only [group,List.mem_filter,covers,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,and_assoc] using seen

private theorem others_spec {f : CNF Nat} {key : Key} {r : Clause Nat} (seen : r ∈ others f key) :
    r ∈ f := (List.mem_filter.mp seen).1

private theorem partition (f : CNF Nat) (key : Key) : (group f key ++ others f key).Perm f :=
  List.filter_append_perm _ _

private theorem glued_row {key : Key} {r : Clause Nat} (different : key.1.1 ≠ key.2.1)
    (unique : r.Nodup) (a : key.1 ∈ r) (b : key.2 ∈ r) : (pairRow key ++ remove key r).Perm r := by
  have apart : key.1 ≠ key.2 := fun eq => different (congrArg Prod.fst eq)
  have identifies {l : Lit} : l ∈ remove key r ↔ l ∈ r ∧ l ≠ key.1 ∧ l ≠ key.2 := by
    simp [remove,Bool.and_eq_true]
  have each : (pairRow key ++ remove key r).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨by simp [pairRow,apart],unique.filter _,?_⟩
    intro l h off
    have hd : l = key.1 ∨ l = key.2 := by simpa [pairRow] using h
    exact hd.elim (identifies.mp off).2.1 (identifies.mp off).2.2
  apply (List.perm_ext_iff_of_nodup each unique).mpr
  intro l
  simp only [List.mem_append,pairRow,List.mem_cons,List.not_mem_nil,or_false,identifies]
  constructor
  · rintro ((rfl | rfl) | h)
    · exact a
    · exact b
    · exact h.1
  · intro seen
    by_cases left : l = key.1
    · exact Or.inl (.inl left)
    by_cases right : l = key.2
    · exact Or.inl (.inr right)
    exact Or.inr ⟨seen,left,right⟩

theorem factor_count (x : Nat) (f : CNF Nat) (key : Key) :
    (factored x f key).length = f.length + 1 := by
  have parts := (partition f key).length_eq
  rw [List.length_append] at parts
  rw [factored,List.length_append,SharedChoice.commonEncode_size,List.length_map]
  omega

theorem factor_demand (x : Nat) (f : CNF Nat) (key : Key)
    (apart : key.1.1 ≠ key.2.1) (distinct : ∀ r ∈ f, r.Nodup) :
    demand (factored x f key) + (group f key).length = demand f := by
  have localCost (r : Clause Nat) (used : r ∈ group f key) :
      BatchPacking.need ((x,false) :: remove key r) + 1 = BatchPacking.need r := by
    obtain ⟨original,wide,there,here⟩ := group_spec used
    have size := (glued_row apart (distinct r original) there here).length_eq
    simp only [pairRow,List.length_append,List.length_cons,List.length_nil,BatchPacking.need] at size ⊢
    omega
  have tally (g : CNF Nat) (sub : g ⊆ group f key) :
      demand (g.map fun r => (x,false) :: remove key r) + g.length = demand g := by
    induction g with
    | nil => rfl
    | cons r rs ih =>
      have first := localCost r (sub List.mem_cons_self)
      have rest := ih (fun _ on => sub (List.mem_cons_of_mem _ on))
      simp only [List.map_cons,demand_cons,List.length_cons]
      omega
  have parts := demand_perm (partition f key)
  rw [demand_append] at parts
  have groupCost := tally _ (fun _ h => h)
  simp only [factored,demand_append,SharedChoice.commonEncode,demand_cons,List.map_map,Function.comp_def]
  have zero : BatchPacking.need ((x,true)::pairRow key) = 0 := rfl
  omega

private theorem others_lits {f : CNF Nat} {key : Key} {l : Lit} {r : Clause Nat}
    (inR : l ∈ r) (row : r ∈ others f key) : l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,others_spec row,l.2,inR⟩

private theorem head_lits {f : CNF Nat} {key : Key}
    (nonempty : group f key ≠ []) {l : Lit} (used : l ∈ pairRow key) : l.1 ∈ f.vars := by
  obtain ⟨r,row⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨original,_,a,b⟩ := group_spec row
  have h : l = key.1 ∨ l = key.2 := by simpa [pairRow] using used
  rcases h with rfl | rfl
  · exact CNF.mem_vars.mpr ⟨r,original,key.1.2,a⟩
  · exact CNF.mem_vars.mpr ⟨r,original,key.2.2,b⟩

private theorem tails_lits {f : CNF Nat} {key : Key} {l : Lit} {r : Clause Nat}
    (inR : l ∈ r) (row : r ∈ (group f key).map (remove key)) : l.1 ∈ f.vars := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp row
  exact CNF.mem_vars.mpr ⟨s,(group_spec hs).1,l.2,(List.mem_filter.mp inR).1⟩

private theorem factored_lits {x : Nat} {f : CNF Nat} {key : Key}
    (nonempty : group f key ≠ []) {r : Clause Nat} {l : Lit}
    (row : r ∈ factored x f key) (used : l ∈ r) : l.1 = x ∨ l.1 ∈ f.vars := by
  rcases List.mem_append.mp row with old | encoded
  · exact .inr (others_lits used old)
  · rcases List.mem_cons.mp encoded with rfl | tail
    · exact (List.mem_cons.mp used).elim (fun eq => .inl (congrArg Prod.fst eq))
        (fun seen => .inr (head_lits nonempty seen))
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp tail
      exact (List.mem_cons.mp used).elim (fun eq => .inl (congrArg Prod.fst eq))
        (fun seen => .inr (tails_lits seen hq))

theorem factor_extends {x : Nat} {f : CNF Nat} {key : Key} (fresh : x ∉ f.vars)
    (many : group f key ≠ []) (apart : key.1.1 ≠ key.2.1) (unique : ∀ r ∈ f, r.Nodup)
    (a : Nat → Bool) :
    WideAuxiliary.ExtendsBy (factored x f key) {x} a ↔ f.eval a = true := by
  let rest := others f key
  let tails := (group f key).map (remove key)
  let head := pairRow key
  let groupCNF := SharedChoice.independent (SharedChoice.common head tails)
  have groupSame : groupCNF.eval a = true ↔ (group f key).eval a = true := by
    simp only [CNF.eval_eq_true_iff,groupCNF,SharedChoice.independent,
      SharedChoice.common,tails,List.map_map,Function.comp_def,List.forall_mem_map]
    apply forall_congr'
    intro r
    apply imp_congr_right
    intro hr
    obtain ⟨row,_,l,m⟩ := group_spec hr
    have same := glued_row apart (unique r row) l m
    change Clause.eval a (pairRow key ++ remove key r) = true ↔ r.eval a = true
    simp only [Clause.eval_eq_true_iff,same.mem_iff]
  have restSame {b : Nat → Bool} (off : ∀ v ∉ ({x} : Finset Nat), b v = a v) :
      rest.eval b = rest.eval a := CNF.eval_congr (fun v used => by
    obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp used
    exact off v (by
      intro one
      have name : v = x := Finset.mem_singleton.mp one
      exact fresh (name ▸ others_lits hl hr)))
  have common := SharedChoice.commonEncode_exact x head tails
    (fun l hl eq => fresh (eq ▸ head_lits many hl))
    (fun r hr l hl eq => fresh (eq ▸ tails_lits hl hr)) a
  have split : f.eval a = true ↔ rest.eval a = true ∧ (group f key).eval a = true := by
    have order := (List.perm_append_comm (l₁ := rest) (l₂ := group f key)).trans (partition f key)
    have same : (rest ++ group f key).eval a = true ↔ f.eval a = true := by
      simp only [CNF.eval_eq_true_iff,order.mem_iff]
    exact same.symm.trans (by rw [CNF.eval_append,Bool.and_eq_true])
  rw [split,← groupSame,← common]
  constructor
  · rintro ⟨b,kept,on⟩
    rw [factored,CNF.eval_append,Bool.and_eq_true] at on
    exact ⟨(restSame kept).symm.trans on.1,⟨b,kept,on.2⟩⟩
  · rintro ⟨restModel,b,kept,model⟩
    refine ⟨b,kept,?_⟩
    rw [factored,CNF.eval_append,Bool.and_eq_true]
    exact ⟨(restSame kept).trans restModel,model⟩

theorem good_spec {q : Snapshot} {k : Key} (yes : good q k = true) :
    k.1.1 ≠ k.2.1 ∧ q.1.2 ≠ [] ∧ 2 ≤ (group q.2 k).length ∧
      demand q.2 + 1 ≤ q.1.2.length + (group q.2 k).length ∧
      q.2.length + demand q.2 + 1 < q.1.1 + (group q.2 k).length := by
  simpa only [good,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    decide_eq_true_eq,and_assoc] using yes

theorem choose_good {q : Snapshot} {k : Key} (found : choose q = some k) : good q k = true :=
  List.find?_some found

theorem key_scanned {q : Snapshot} {k : Key} (yes : good q k = true) : choose q ≠ none := by
  obtain ⟨_,_,many,_,_⟩ := good_spec yes
  have live : group q.2 k ≠ [] := fun eq => by rw [eq,List.length_nil] at many; omega
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ live
  obtain ⟨inF,_,a,b⟩ := group_spec hr
  have ka : k.1 ∈ q.2.flatten.dedup := List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,inF,a⟩)
  have kb : k.2 ∈ q.2.flatten.dedup := List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,inF,b⟩)
  have candidate : k ∈ keys q.2 := List.mem_flatMap.mpr ⟨k.1,ka,List.mem_map.mpr ⟨k.2,kb,Prod.eta _⟩⟩
  intro no
  exact List.find?_eq_none.mp no k candidate yes

private theorem snapshot_nodup (f : CNF Nat) : ∀ r ∈ (snapshot f).2, r.Nodup := by
  intro r used
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp used
  exact List.nodup_dedup w

private theorem released_nodup (f g : CNF Nat) : (released f g).Nodup :=
  (CNF.nodup_distinctVars _).filter _

private theorem released_away {f g : CNF Nat} {v : Nat} (inPool : v ∈ released f g) :
    v ∉ g.vars := by
  intro visible
  have h := (List.mem_filter.mp inPool).2
  change (!g.distinctVars.contains v) = true at h
  rw [List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr visible)] at h
  contradiction

theorem emit_size {f : CNF Nat} {k : Key} (yes : good (snapshot f) k = true) :
    let q := snapshot f
    (∀ r ∈ emit q k, r.length ≤ 3) ∧
      (emit q k).length + (group q.2 k).length = q.2.length + demand q.2 + 1 ∧
      (emit q k).length < f.length := by
  let q := snapshot f
  let x := q.1.2.headD 0
  let work := factored x q.2 k
  obtain ⟨apart,nonempty,_,available,drop⟩ := good_spec yes
  change demand q.2 + 1 ≤ q.1.2.length + (group q.2 k).length at available
  change q.2.length + demand q.2 + 1 < f.length + (group q.2 k).length at drop
  have budget := factor_demand x q.2 k apart (snapshot_nodup f)
  change demand work + (group q.2 k).length = demand q.2 at budget
  have takeOne : q.1.2.tail.length + 1 = q.1.2.length := by
    cases h : q.1.2 with
    | nil => exact (nonempty h).elim
    | cons v rest => rfl
  have enough : demand work ≤ q.1.2.tail.length := by
    omega
  obtain ⟨width,count⟩ := pack_width_count q.1.2.tail work enough
  have countEq : (emit q k).length = q.2.length + 1 + demand work := by
    change (pack q.1.2.tail work).length = _
    rw [count,factor_count]
  change (∀ r ∈ emit q k, r.length ≤ 3) ∧
    (emit q k).length + (group q.2 k).length = q.2.length + demand q.2 + 1 ∧ (emit q k).length < f.length
  exact ⟨width,by omega,by omega⟩

theorem emit_extends {f : CNF Nat} {k : Key} (yes : good (snapshot f) k = true) (a : Nat → Bool) :
    let q := snapshot f
    (∃ b : Nat → Bool, (emit q k).eval b = true ∧ ∀ v ∈ q.2.vars,b v = a v) ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v ∈ q.2.vars,b v = a v := by
  let q := snapshot f
  let g := q.2
  let x := q.1.2.headD 0
  let pool := q.1.2.tail
  let work := factored x g k
  obtain ⟨apart,nonempty,many,_,_⟩ := good_spec yes
  have live : group g k ≠ [] := fun eq => by change 2 ≤ (group g k).length at many; rw [eq,List.length_nil] at many; omega
  have poolUnique : q.1.2.Nodup := released_nodup f g
  have tailSub : pool.Sublist q.1.2 := List.tail_sublist _
  have headIn : x ∈ q.1.2 := by
    cases h : q.1.2 with
    | nil => exact (nonempty h).elim
    | cons v rest => simp [x,h]
  have noX : x ∉ pool := by
    cases h : q.1.2 with
    | nil => exact (nonempty h).elim
    | cons v rest => simpa [x,pool,h] using (List.nodup_cons.mp (h ▸ poolUnique)).1
  have free {v : Nat} (used : v ∈ q.1.2) : v ∉ g.vars := released_away (f := f) used
  have localExact (a : Nat → Bool) := factor_extends (free headIn) live apart (snapshot_nodup f) a
  have original : g.eval a = true ↔ ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v ∈ g.vars,b v = a v := by
    change (normalize (Saturation.close f)).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v ∈ (normalize (Saturation.close f)).vars,b v = a v
    simp only [normalize_eval,normalize_vars]
    exact Saturation.close_extends f a
  change (∃ b : Nat → Bool, (pack pool work).eval b = true ∧ ∀ v ∈ g.vars,b v = a v) ↔ _
  rw [← original]
  constructor
  · rintro ⟨b,model,kept⟩
    have packed := pack_sound pool work b model
    have visible := (localExact b).mp ⟨b,fun _ _ => rfl,packed⟩
    exact (CNF.eval_congr kept) ▸ visible
  · intro model
    obtain ⟨b,kept,good⟩ := (localExact a).mpr model
    have unused : ∀ r ∈ work, ∀ l ∈ r, l.1 ∉ pool := by
      intro r hr l hl occupied
      rcases factored_lits live hr hl with eq | outside
      · exact noX (eq ▸ occupied)
      · exact free (tailSub.subset occupied) outside
    obtain ⟨c,holds,keptMore⟩ := pack_lift pool work b (poolUnique.sublist tailSub) unused good
    exact ⟨c,holds,fun v visible =>
      (keptMore v (fun on => free (tailSub.subset on) visible)).trans
        (kept v (fun on => free ((Finset.mem_singleton.mp on).symm ▸ headIn) visible))⟩

theorem offer_spec {f g : CNF Nat} (hit : offer f = some g) :
    (g.Satisfiable ↔ f.Satisfiable) ∧ (∀ r ∈ g, r.length ≤ 3) ∧ g.length < f.length := by
  cases h : choose (snapshot f) with
  | none => simp [offer,h] at hit
  | some k =>
    have eq : emit (snapshot f) k = g := by simpa [offer,h] using hit
    subst g
    have yes := choose_good h
    obtain ⟨width,_,drop⟩ := emit_size yes
    refine ⟨?_,width,drop⟩
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨b,hb,_⟩ := (emit_extends yes a).mp ⟨a,model,fun _ _ => rfl⟩
      exact ⟨b,hb⟩
    · rintro ⟨a,model⟩
      obtain ⟨b,hb,_⟩ := (emit_extends yes a).mpr ⟨a,model,fun _ _ => rfl⟩
      exact ⟨b,hb⟩

#print axioms factor_demand
#print axioms keys_length
#print axioms key_scanned
#print axioms factor_extends
#print axioms emit_size
#print axioms emit_extends
#print axioms offer_spec

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary
