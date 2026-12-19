import ResidualScopeGuardWitnessPropagationPrivateSplitJointSix
import ResidualScopeGuardWitnessPropagationPrivateSplitJointShortNative

/-! Combine the binary decision with a scan of source clauses against shared unit demands. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Six

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE (Hypergraph ThreeUniform LargeUnions Agrees)
open GuardAnchorChain (Fits condition condition_exact condition_poly)
open Short (domain freeRow)

set_option maxHeartbeats 1150000

def frame (p : GuardAnchorChain.Trial) : CNF Nat := condition (Short.retain 2 p,p.2)
def units (f : CNF Nat) : Clause Nat := f.flatMap fun r => if r.length = 1 then r else []
def blocked (p : CNF Nat × Clause Nat) : Bool := p.1.any fun r => r.all fun l => p.2.contains l.negate

def solve (p : GuardAnchorChain.Trial) : Bool :=
  let base := frame p
  TwoSAT.solve base && !(blocked (p.1,units base))

def solvePatch (p : (CNF Nat × CNF Nat) × Clause Nat) : Bool := solve (gather p.1,p.2)

theorem mem_units {f : CNF Nat} {l : Literal Nat} : l ∈ units f ↔ [l] ∈ f := by
  constructor
  · intro present
    obtain ⟨r,hr,inside⟩ := List.mem_flatMap.mp present
    split at inside
    · rename_i one
      obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp one
      obtain rfl := List.mem_singleton.mp inside
      exact hr
    · simp at inside
  · intro present
    exact List.mem_flatMap.mpr ⟨[l],present,by simp⟩

theorem blocked_exact (p : CNF Nat × Clause Nat) : blocked p = true ↔
    ∃ r ∈ p.1, ∀ l ∈ r, l.negate ∈ p.2 := by
  simp [blocked,List.any_eq_true,List.all_eq_true]

theorem only_literal {r : Clause Nat} (distinct : r.Nodup) {l : Literal Nat}
    (used : l ∈ r) (only : ∀ q ∈ r, q = l) : r = [l] := by
  cases r with
  | nil => simp at used
  | cons h tail =>
    have same := only h List.mem_cons_self
    subst h
    have empty : tail = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro q hq
      have eq := only q (List.mem_cons_of_mem _ hq)
      exact (List.nodup_cons.mp distinct).1 (eq ▸ hq))
    simp [empty]

theorem trigger_unit {f : CNF Nat} {pins : Clause Nat} {a : Nat → Bool} {l : Literal Nat}
    (shape : DistinctThree f) (fit : Fits pins a) (arm : Trigger f (domain pins) a l) :
    l ∈ units (frame (f,pins)) := by
  obtain ⟨r,source,used,unset,blockedOthers⟩ := arm
  have openPin : l.1 ∉ pins.map Prod.fst := fun yes => unset (List.mem_toFinset.mpr yes)
  have localUsed : l ∈ freeRow pins r := List.mem_filter.mpr ⟨used,by simp [openPin]⟩
  have unique : (freeRow pins r).Nodup := (List.filter_sublist ..).nodup (List.Nodup.of_map Prod.fst (shape r source).2)
  have row : freeRow pins r = [l] := only_literal unique localUsed (by
    intro q hq
    by_contra apart
    obtain ⟨hq,off⟩ := List.mem_filter.mp hq
    have present := List.mem_toFinset.mp (blockedOthers q hq apart).1
    simp [present] at off)
  have survives : r.any pins.contains = false := by
    apply Bool.eq_false_iff.mpr
    intro does
    obtain ⟨q,hq,hpin⟩ := List.any_eq_true.mp does
    have member := List.contains_iff_mem.mp hpin
    by_cases eq : q = l
    · exact openPin (List.mem_map_of_mem (eq ▸ member))
    · exact (blockedOthers q hq eq).2 ((Literal.eval_eq_true_iff ..).mp (fit q member))
  have retained : r ∈ Short.retain 2 (f,pins) := List.mem_filter.mpr ⟨source,by simp [row]⟩
  have beforeMap : r ∈ (Short.retain 2 (f,pins)).filter (fun q => !(q.any pins.contains)) :=
    List.mem_filter.mpr ⟨retained,by simp [survives]⟩
  have mapped := List.mem_map_of_mem (f := freeRow pins) beforeMap
  rw [row] at mapped
  apply mem_units.mpr
  exact List.mem_append_right _ mapped

private theorem fit_agrees {pins : Clause Nat} {a b : Nat → Bool}
    (fit : Fits pins a) (same : Agrees (domain pins) a b) : Fits pins b := by
  intro l used
  apply (Literal.eval_eq_true_iff ..).mpr
  exact (same l.1 (List.mem_toFinset.mpr (List.mem_map_of_mem used))).trans ((Literal.eval_eq_true_iff ..).mp (fit l used))

theorem solve_true_of_model {p : GuardAnchorChain.Trial} {a : Nat → Bool}
    (fit : Fits p.2 a) (model : p.1.eval a = true) : solve p = true := by
  unfold solve
  refine Bool.and_eq_true_iff.mpr ⟨Short.solve_true_of_model (by decide) (by decide) fit model,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨r,used,denies⟩ := (blocked_exact _).mp hit
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
  have holds : (frame p).eval a = true := (condition_exact (Short.retain 2 p) p.2 a).mpr
    ⟨fit,(CNF.eval_eq_true_iff ..).mpr fun q hq => (CNF.eval_eq_true_iff ..).mp model q (List.mem_filter.mp hq).1⟩
  have unit := (CNF.eval_eq_true_iff ..).mp holds _ (mem_units.mp (denies l hl))
  obtain ⟨v,s⟩ := l
  cases s <;> simp [Clause.eval_cons,Clause.eval_nil,Std.Sat.Literal.negate,yes] at unit

theorem solve_exact {f : CNF Nat} {es : Hypergraph} {cap : Nat} (shape : DistinctThree f) (cover : Covers f es)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (limit : (patch f).card ≤ cap)
    (pins : Clause Nat) (six : (domain pins).card ≤ 6) :
    solve (f,pins) = true ↔ ∃ a, Fits pins a ∧ f.eval a = true := by
  refine ⟨?_,fun ⟨_,fit,yes⟩ => solve_true_of_model fit yes⟩
  intro verdict
  unfold solve at verdict
  obtain ⟨binary,passed⟩ := Bool.and_eq_true_iff.mp verdict
  obtain ⟨_,a,base⟩ := (TwoSAT.solve_eq_true_iff _).mp binary
  obtain ⟨fit,short⟩ := (condition_exact (Short.retain 2 (f,pins)) pins a).mp base
  rw [Short.retain_exact shape pins 2] at short
  have noStar : NoStar f (domain pins) a := by
    intro r hr
    by_contra! all
    have blockedHere := (blocked_exact (f,units (frame (f,pins)))).mpr
      ⟨r,hr,fun l hl => trigger_unit shape fit (all l hl)⟩
    simp [blockedHere] at passed
  obtain ⟨b,agrees,yes⟩ := (projection_six cover uniform expands limit (domain pins) a six).mp ⟨⟨a,fun _ _ => rfl,short⟩,noStar⟩
  exact ⟨b,fit_agrees fit agrees,yes⟩

theorem solvePatch_exact {f g : CNF Nat} {es : Hypergraph} {cap : Nat} (selected : g ⊆ f)
    (shape : DistinctThree f) (cover : Covers f es) (uniform : ThreeUniform es) (expands : LargeUnions es cap)
    (limit : (patch g).card ≤ cap) (pins : Clause Nat) (six : (domain pins).card ≤ 6) :
    solvePatch ((f,g),pins) = true ↔ ∃ a, Fits pins a ∧ (rowsOn f (patch g)).eval a = true := by
  unfold solvePatch
  simp only [gather_exact]
  exact solve_exact (fun r hr => shape r (rowsOn_mem.mp hr).1) (fun r hr => cover r (rowsOn_mem.mp hr).1)
    uniform expands (by rwa [patch_complete selected]) pins six

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev T := encPair C R
private abbrev Q := encPair (encPair C C) R

theorem units_poly : ComputableInPolyTime units C R := by
  have emit := (decide_eq' (length_list L) (const 1)).ite (id' (encIn := R)) (const [])
  have per : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => if p.2.length = 1 then p.2 else []) (encPair C R) R :=
    (emit.comp (snd C R)).of_enc_eq fun p => by by_cases h : p.2.length = 1 <;> simp [h]
  exact flatMapWithInput (f := fun (_ : CNF Nat) (r : Clause Nat) => if r.length = 1 then r else []) id' per

theorem blocked_poly : ComputableInPolyTime blocked T encBool := by
  let V := encPair T R
  let A := encPair V L
  have literal := snd V L
  have opp := ((fst encNat encBool).prod (bool_not.comp (snd encNat encBool))).comp literal
  have check := allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) (l : Literal Nat) => p.1.2.contains l.negate)
    (snd T R) (contains (fst V L).fst'.snd' opp)
  exact anyWithInput (test := fun (p : CNF Nat × Clause Nat) (r : Clause Nat) => r.all fun l => p.2.contains l.negate)
    (fst C R) check

theorem solve_poly : ComputableInPolyTime solve T encBool := by
  have baseCode := condition_poly.comp ((Short.retain_poly 2).prod (snd C R))
  have base : ComputableInPolyTime frame T C := baseCode.of_enc_eq fun _ => rfl
  let p := fst T C
  let shared := snd T C
  have bad := blocked_poly.comp (p.fst'.prod (units_poly.comp shared))
  have code := bool_and' (TwoSAT.computableInPolyTime_solve.comp shared) (bool_not.comp bad)
  have packed : ComputableInPolyTime (fun q : GuardAnchorChain.Trial => (q,frame q)) T (encPair T C) := id'.prod base
  have compiled := code.comp packed
  exact compiled.of_enc_eq fun _ => rfl

theorem solvePatch_poly : ComputableInPolyTime solvePatch Q encBool :=
  solve_poly.comp ((gather_poly.comp (fst (encPair C C) R)).prod (snd (encPair C C) R))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Six
