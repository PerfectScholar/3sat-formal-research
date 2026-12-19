import ResidualAffineDenialFusion
import ResidualClosedComponentWords

/-! Certify coverage of a target denial on small affine slices, then delete all
denials contained in that target. The slices never enumerate the intersections of
the deleted denials. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineClauseVolume (deny deny_exact)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

abbrev Row := Clause Nat
abbrev Axis := List Nat
abbrev Target := Query × Row
abbrev Probe := Target × Axis

def fixed (p : Target × Row) : Equations :=
  p.2.map pin ++ deny p.1.2 ++ p.1.1.1

def emptyOrCovered (p : Equations × CNF Nat) : Bool :=
  !XORSAT.solve p.1 || p.2.any (fun c => containsDenial (p.1,([],c)))

def coversOn (p : Probe) : Bool :=
  decide (p.2.length ≤ 3) &&
    (assignments 3 p.2).all (fun word => emptyOrCovered (fixed (p.1,p.2.zip word),p.1.1.2))

private theorem mapped_word (ns : Axis) (a : Assignment) {l : Literal Nat}
    (hl : l ∈ ns.zip (ns.map a)) : a l.1 = l.2 := by
  induction ns generalizing l with
  | nil => simp at hl
  | cons n ns ih =>
    rcases List.mem_cons.mp hl with h | h
    · rw [h]
    · exact ih h

private theorem map_pins (ns : Axis) (a : Assignment) : AffineSystem.Holds ((ns.zip (ns.map a)).map pin) a := by
  intro e he
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
  exact (AffineClauseVolume.pin_holds a l).mpr (mapped_word ns a hl)

theorem fixed_model {q : Query} {t : Row} (ns : Axis) {a : Assignment}
    (ha : q.1.Holds a) (ht : t.eval a = false) :
    (fixed ((q,t),ns.zip (ns.map a))).Holds a := by
  simpa only [fixed,AffineSystem.Holds,List.forall_mem_append] using
    And.intro (And.intro (map_pins ns a) ((deny_exact t a).mpr ht)) ha

theorem emptyOrCovered_exact (p : Equations × CNF Nat) :
    emptyOrCovered p = true ↔
      (¬ XORSAT.Satisfiable p.1) ∨ ∃ c ∈ p.2, ∀ a : Assignment, p.1.Holds a → c.eval a = false := by
  have dead : XORSAT.solve p.1 = false ↔ ¬ XORSAT.Satisfiable p.1 :=
    Bool.eq_false_iff.trans (not_congr (XORSAT.solve_eq_true_iff p.1))
  simp only [emptyOrCovered,Bool.or_eq_true,Bool.not_eq_true',dead,
    List.any_eq_true,containsDenial_exact,Clause.eval_nil]
  simp

theorem coversOn_sound {q : Query} {t : Row} {ns : Axis}
    (check : coversOn ((q,t),ns) = true) {a : Assignment} (ha : q.1.Holds a)
    (ht : t.eval a = false) : ∃ c ∈ q.2, c.eval a = false := by
  obtain ⟨width,report⟩ := Bool.and_eq_true_iff.mp check
  have word : ns.map a ∈ assignments 3 ns := by
    rw [assignments_of_fits (decide_eq_true_eq.mp width),mem_bitWords,List.length_map]
  have all := List.all_eq_true.mp report _ word
  have current := fixed_model ns ha ht
  rcases (emptyOrCovered_exact _).mp all with no | ⟨c,hc,hit⟩
  · exact (no ⟨a,current⟩).elim
  · exact ⟨c,hc,hit a current⟩

theorem coversOn_entails {q : Query} {t : Row} {ns : Axis}
    (check : coversOn ((q,t),ns) = true) {a : Assignment} (ha : q.1.Holds a)
    (h : q.2.eval a = true) : t.eval a = true := by
  by_contra no
  obtain ⟨c,hc,fail⟩ := coversOn_sound check ha (Bool.eq_false_iff.mpr no)
  exact Bool.noConfusion (fail.symm.trans ((CNF.eval_eq_true_iff ..).mp h c hc))

def axes (q : Query) : List Axis := (pool q).map (List.map Prod.fst)

theorem axes_complete {q : Query} {ns : Axis} (small : ns.length ≤ 3) (names : ns ⊆ labels q) : ns ∈ axes q := by
  let signed := ns.map fun v => (v,false)
  have listed : signed ∈ pool q := by
    apply shorts_mem.mpr
    refine ⟨by simpa [signed],?_⟩
    intro l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact List.mem_flatMap.mpr ⟨v,names hv,by simp⟩
  exact List.mem_map.mpr ⟨signed,listed,by simp [signed,List.map_map,Function.comp_def]⟩

def discovers (p : Target) : Bool := (axes p.1).any fun ns => coversOn (p,ns)

theorem discovers_exact (p : Target) : discovers p = true ↔ ∃ ns ∈ axes p.1, coversOn (p,ns) = true :=
  List.any_eq_true

def kept (p : Target) : CNF Nat :=
  p.1.2.filter fun c => !containsDenial (p.1.1,(c,p.2))

def replace (p : Target) : CNF Nat := p.2 :: kept p

theorem replace_exact_of_entails {p : Target} {a : Assignment} (ha : p.1.1.Holds a)
    (entails : p.1.2.eval a = true → p.2.eval a = true) :
    (replace p).eval a = p.1.2.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [replace,CNF.eval_cons,Bool.and_eq_true]
  constructor
  · rintro ⟨t,tail⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    by_cases included : containsDenial (p.1.1,(c,p.2)) = true
    · by_contra falseHere
      have no := (containsDenial_exact _ _ _).mp included a ha (Bool.eq_false_iff.mpr falseHere)
      exact Bool.noConfusion (no.symm.trans t)
    · have keptHere : c ∈ kept p :=
        List.mem_filter.mpr ⟨hc,by simpa only [Bool.not_eq_true',Bool.eq_false_iff] using included⟩
      exact (CNF.eval_eq_true_iff ..).mp tail c keptHere
  · intro original
    refine ⟨entails original,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    exact fun c hc => (CNF.eval_eq_true_iff ..).mp original c (List.mem_filter.mp hc).1

theorem replace_exact {p : Target} (ok : discovers p = true) {a : Assignment} (ha : p.1.1.Holds a) :
    (replace p).eval a = p.1.2.eval a := by
  obtain ⟨ns,_,hit⟩ := (discovers_exact p).mp ok
  exact replace_exact_of_entails ha (coversOn_entails hit ha)

def good (p : Target) : Bool := decide ((replace p).length < p.1.2.length) && discovers p

def whole (p : Target) : Bool := (kept p).isEmpty && good p

def pickTarget (q : Query) : Option Row :=
  ((pool q).find? fun t => whole (q,t)).orElse fun _ => (pool q).find? fun t => good (q,t)

def contract (q : Query) : CNF Nat :=
  (pickTarget q).elim q.2 fun t => replace (q,t)

theorem pickTarget_good {q : Query} {t : Row} (h : pickTarget q = some t) : good (q,t) = true := by
  unfold pickTarget at h
  cases first : (pool q).find? (fun t => whole (q,t)) with
  | none =>
    rw [first,Option.orElse_none] at h
    exact List.find?_some (p := fun t => good (q,t)) h
  | some c =>
    rw [first,Option.orElse_some] at h
    cases h
    have found := List.find?_some (p := fun t => whole (q,t)) first
    exact (Bool.and_eq_true_iff.mp found).2

theorem pickTarget_mem {q : Query} {t : Row} (h : pickTarget q = some t) : t ∈ pool q := by
  unfold pickTarget at h
  cases first : (pool q).find? (fun t => whole (q,t)) with
  | none =>
    rw [first,Option.orElse_none] at h
    exact List.mem_of_find?_eq_some h
  | some c =>
    rw [first,Option.orElse_some] at h
    cases h
    exact List.mem_of_find?_eq_some first

theorem contract_exact (q : Query) {a : Assignment} (ha : q.1.Holds a) :
    (contract q).eval a = q.2.eval a := by
  cases chosen : pickTarget q with
  | none => simp [contract,chosen]
  | some t =>
    have sound := (Bool.and_eq_true_iff.mp (pickTarget_good chosen)).2
    simpa only [contract,chosen,Option.elim_some] using replace_exact sound ha

theorem contract_decreases {q : Query} (changed : contract q ≠ q.2) :
    (contract q).length < q.2.length := by
  cases chosen : pickTarget q with
  | none => exact (changed (by simp [contract,chosen])).elim
  | some t =>
    have short := (Bool.and_eq_true_iff.mp (pickTarget_good chosen)).1
    simpa only [contract,chosen,Option.elim_some] using
      (decide_eq_true_eq.mp short : (replace (q,t)).length < q.2.length)

theorem contract_width (q : Query) (fits : ∀ r ∈ q.2,r.length ≤ 3) :
    ∀ r ∈ contract q,r.length ≤ 3 := by
  intro r used
  cases chosen : pickTarget q with
  | none => exact fits r (by simpa [contract,chosen] using used)
  | some t =>
    have whereRow : r ∈ t :: kept (q,t) := by simpa [contract,chosen,replace] using used
    rcases List.mem_cons.mp whereRow with rfl | later
    · exact (shorts_mem.mp (pickTarget_mem chosen)).1
    · exact fits r (List.mem_filter.mp later).1

theorem contract_one_of_whole {q : Query} {t : Row} (inPool : t ∈ pool q)
    (accept : whole (q,t) = true) : ∃ c, contract q = [c] := by
  cases first : (pool q).find? (fun t => whole (q,t)) with
  | none => exact False.elim (by simpa [accept] using List.find?_eq_none.mp first t inPool)
  | some c =>
    have h : whole (q,c) = true := List.find?_some (p := fun t => whole (q,t)) first
    have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).1
    exact ⟨c,by simp [contract,pickTarget,first,replace,empty]⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover
