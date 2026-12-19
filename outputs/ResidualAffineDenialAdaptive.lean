import ResidualAffineDenialPhaseCover

/-! Adaptive bounded affine splits can use different names after opposite
phases. Leaves reuse the single-denial coverage criterion. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineClauseVolume (deny deny_exact pin_holds)
open ClosedComponentSqueeze (assignments_of_fits)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

def pinState (q : Query) (v : Nat) (b : Bool) : Query :=
  (pin (v,b) :: q.1,q.2)

def check : Nat → Axis → Query → Bool
  | 0, _, q => emptyOrCovered q
  | k+1, ns, q => emptyOrCovered q ||
      ns.any (fun v => check k ns (pinState q v false) && check k ns (pinState q v true))

theorem leaf_sound {q : Query} (ok : emptyOrCovered q = true) {a : Assignment} (ha : q.1.Holds a) :
    ∃ c ∈ q.2, c.eval a = false := by
  rcases (emptyOrCovered_exact q).mp ok with dead | ⟨c,hc,covered⟩
  · exact (dead ⟨a,ha⟩).elim
  · exact ⟨c,hc,covered a ha⟩

theorem pinState_holds (q : Query) (v : Nat) (b : Bool) (a : Assignment) :
    (pinState q v b).1.Holds a ↔ a v = b ∧ q.1.Holds a := by
  simp only [pinState,AffineSystem.Holds,List.forall_mem_cons,pin_holds]

theorem check_sound {k : Nat} {ns : Axis} {q : Query} (ok : check k ns q = true)
    {a : Assignment} (ha : q.1.Holds a) : ∃ c ∈ q.2, c.eval a = false := by
  induction k generalizing q with
  | zero => exact leaf_sound ok ha
  | succ k ih =>
    rw [check,Bool.or_eq_true] at ok
    rcases ok with leaf | split
    · exact leaf_sound leaf ha
    · obtain ⟨v,_,two⟩ := List.any_eq_true.mp split
      obtain ⟨no,yes⟩ := Bool.and_eq_true_iff.mp two
      cases value : a v with
      | false => exact ih (q := pinState q v false) no ((pinState_holds q v false a).mpr ⟨value,ha⟩)
      | true => exact ih (q := pinState q v true) yes ((pinState_holds q v true a).mpr ⟨value,ha⟩)

theorem check_leaf (k : Nat) (ns : Axis) {q : Query} (ok : emptyOrCovered q = true) :
    check k ns q = true := by
  cases k with
  | zero => exact ok
  | succ k => simp [check,ok]

theorem check_split {k : Nat} {ns : Axis} {q : Query} {v : Nat} (inside : v ∈ ns)
    (no : check k ns (pinState q v false) = true) (yes : check k ns (pinState q v true) = true) :
    check (k+1) ns q = true := by
  rw [check,Bool.or_eq_true]
  exact .inr (List.any_eq_true.mpr ⟨v,inside,Bool.and_eq_true_iff.mpr ⟨no,yes⟩⟩)

theorem leaf_respects {F G : Equations} {cs : CNF Nat} (same : ∀ a : Assignment, F.Holds a ↔ G.Holds a) :
    emptyOrCovered (F,cs) = emptyOrCovered (G,cs) := by
  apply Bool.eq_iff_iff.mpr
  rw [emptyOrCovered_exact,emptyOrCovered_exact]
  constructor
  · rintro (dead | ⟨c,hc,covered⟩)
    · exact .inl fun ⟨a,ha⟩ => dead ⟨a,(same a).mpr ha⟩
    · exact .inr ⟨c,hc,fun a ha => covered a ((same a).mpr ha)⟩
  · rintro (dead | ⟨c,hc,covered⟩)
    · exact .inl fun ⟨a,ha⟩ => dead ⟨a,(same a).mp ha⟩
    · exact .inr ⟨c,hc,fun a ha => covered a ((same a).mp ha)⟩

def Uniform (q : Query) (ns : Axis) : Prop :=
  ∀ w : List Bool, w.length = ns.length → emptyOrCovered ((ns.zip w).map pin ++ q.1,q.2) = true

private theorem uniform_tail {q : Query} {v : Nat} {ns : Axis} (cover : Uniform q (v::ns)) (b : Bool) :
    Uniform (pinState q v b) ns := by
  intro w width
  have old := cover (b::w) (by simpa only [List.length_cons] using congrArg (· + 1) width)
  have reorders (a : Assignment) :
      AffineSystem.Holds ((ns.zip w).map pin ++ (pinState q v b).1) a ↔
        AffineSystem.Holds (((v::ns).zip (b::w)).map pin ++ q.1) a := by
    simp only [pinState,List.zip_cons_cons,List.map_cons,AffineSystem.Holds,
      List.forall_mem_append,List.forall_mem_cons]
    tauto
  exact (leaf_respects (cs := q.2) reorders).trans old

theorem check_of_uniform {k : Nat} {available ns : Axis} {q : Query}
    (within : ns ⊆ available) (small : ns.length ≤ k) (hit : Uniform q ns) :
    check k available q = true := by
  induction k generalizing ns q with
  | zero =>
    have nil : ns = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
    subst ns
    exact hit [] rfl
  | succ k ih =>
    cases ns with
    | nil => exact check_leaf (k+1) available (hit [] rfl)
    | cons v tail =>
      have shorter := Nat.le_of_succ_le_succ small
      have keep : tail ⊆ available := fun _ mem => within (List.mem_cons_of_mem _ mem)
      exact check_split (within List.mem_cons_self) (ih keep shorter (uniform_tail hit false))
        (ih keep shorter (uniform_tail hit true))

def sliceBase (p : Target) : Query := (deny p.2 ++ p.1.1,p.1.2)

theorem coversOn_uniform {p : Target} {ns : Axis} (checked : coversOn (p,ns) = true) :
    ns.length ≤ 3 ∧ Uniform (sliceBase p) ns := by
  obtain ⟨width,every⟩ := Bool.and_eq_true_iff.mp checked
  have short : ns.length ≤ 3 := decide_eq_true_eq.mp width
  refine ⟨short,fun w size => ?_⟩
  have existsWord : w ∈ ClosedComponentSqueeze.assignments 3 ns := by
    rw [assignments_of_fits short,mem_bitWords]
    exact size
  simpa only [sliceBase,fixed,List.append_assoc] using List.all_eq_true.mp every w existsWord

theorem uniform_common_denial {q : Query} {ns : Axis} (hit : Uniform q ns)
    {x y : Assignment} (ax : q.1.Holds x) (ay : q.1.Holds y) (same : ns.map x = ns.map y) :
    ∃ c ∈ q.2, c.eval x = false ∧ c.eval y = false := by
  have checked := hit (ns.map x) (List.length_map ..)
  have padded (a : Assignment) (valid : q.1.Holds a) :
      AffineSystem.Holds ((ns.zip (ns.map a)).map pin ++ q.1) a := by
    simpa only [fixed,deny,List.map_nil,List.append_nil] using
      (fixed_model (t := []) ns valid (by rfl))
  have xphase := padded x ax
  have yphase := padded y ay
  rw [← same] at yphase
  rcases (emptyOrCovered_exact _).mp checked with dead | ⟨c,hc,ok⟩
  · exact (dead ⟨x,xphase⟩).elim
  · exact ⟨c,hc,ok x xphase,ok y yphase⟩

def accepts (k : Nat) (p : Target) : Bool := check k (labels p.1) (sliceBase p)

theorem accepts_entails {k : Nat} {p : Target} (ok : accepts k p = true) {a : Assignment}
    (ha : p.1.1.Holds a) (hf : p.1.2.eval a = true) : p.2.eval a = true := by
  by_contra no
  have denied := (deny_exact p.2 a).mpr (Bool.eq_false_iff.mpr no)
  have found : (sliceBase p).1.Holds a := by
    simpa only [sliceBase,AffineSystem.Holds,List.forall_mem_append] using And.intro denied ha
  obtain ⟨c,hc,fail⟩ := check_sound (q := sliceBase p) ok found
  exact Bool.noConfusion (fail.symm.trans ((CNF.eval_eq_true_iff ..).mp hf c hc))

theorem accepts_old {p : Target} {k : Nat} (small : 3 ≤ k) (ok : discovers p = true) :
    accepts k p = true := by
  obtain ⟨ns,used,checked⟩ := (discovers_exact p).mp ok
  obtain ⟨short,uniform⟩ := coversOn_uniform checked
  have visible : ns ⊆ labels p.1 := by
    obtain ⟨ls,listed,rfl⟩ := List.mem_map.mp used
    intro v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    have fromPool := (shorts_mem.mp listed).2 l hl
    obtain ⟨n,hn,sign⟩ := List.mem_flatMap.mp fromPool
    rcases List.mem_cons.mp sign with e | e
    · exact (congrArg Prod.fst e) ▸ hn
    · have eq := List.mem_singleton.mp e
      exact (congrArg Prod.fst eq) ▸ hn
  exact check_of_uniform visible (short.trans small) uniform

def good (k : Nat) (p : Target) : Bool :=
  decide ((replace p).length < p.1.2.length) && accepts k p

def whole (k : Nat) (p : Target) : Bool := (kept p).isEmpty && good k p

def pick (k : Nat) (q : Query) : Option Row :=
  ((pool q).find? fun t => whole k (q,t)).orElse fun _ => (pool q).find? fun t => good k (q,t)

def contract (k : Nat) (q : Query) : CNF Nat :=
  (pick k q).elim q.2 fun t => replace (q,t)

theorem pick_good {k : Nat} {q : Query} {t : Row} (hit : pick k q = some t) : good k (q,t) = true := by
  unfold pick at hit
  cases first : (pool q).find? (fun t => whole k (q,t)) with
  | none =>
    rw [first,Option.orElse_none] at hit
    exact List.find?_some (p := fun t => good k (q,t)) hit
  | some c =>
    rw [first,Option.orElse_some] at hit
    cases hit
    exact (Bool.and_eq_true_iff.mp (List.find?_some (p := fun t => whole k (q,t)) first)).2

theorem contract_exact (k : Nat) (q : Query) {a : Assignment} (ha : q.1.Holds a) :
    (contract k q).eval a = q.2.eval a := by
  cases found : pick k q with
  | none => simp [contract,found]
  | some t =>
    have ok := (Bool.and_eq_true_iff.mp (pick_good found)).2
    simpa only [contract,found,Option.elim_some] using replace_exact_of_entails ha (accepts_entails ok ha)

theorem contract_one {k : Nat} {q : Query} {t : Row} (inPool : t ∈ pool q)
    (ok : whole k (q,t) = true) : ∃ c, contract k q = [c] := by
  cases first : (pool q).find? (fun t => whole k (q,t)) with
  | none => exact False.elim (by simpa [ok] using List.find?_eq_none.mp first t inPool)
  | some c =>
    have works := List.find?_some (p := fun t => whole k (q,t)) first
    have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp works).1
    exact ⟨c,by simp [contract,pick,first,replace,empty]⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.check_sound
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.accepts_old
