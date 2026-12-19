import ResidualTwinFold
import ResidualPhaseBarrier

/-! Read the full sign-pair incidence from the clauses, then offer a
single shared plan regardless of how many endpoints it assigns. -/
namespace CanonicalResidual.Paired

open Cslib Cslib.Complexity Cslib.Logic.PL Finset

instance (f : Key) (a b : Nat) : Decidable (Phase.Broadcast f a b) := by
  unfold Phase.Broadcast
  infer_instance

def edges (f : Key) : Finset (Nat × Nat) :=
  ((vars f) ×ˢ (vars f)).filter fun e => e.1 < e.2 ∧ Phase.Broadcast f e.1 e.2

theorem edge_spec {f : Key} {a b : Nat} :
    (a,b) ∈ edges f ↔ a < b ∧ Phase.Broadcast f a b := by
  simp only [edges, Finset.mem_filter, Finset.mem_product]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨h.2.2.1,h.2.2.2.1⟩,h⟩

theorem edge_budget (f : Key) : (edges f).card ≤ (vars f).card^2 := by
  simpa only [edges, Finset.card_product, pow_two] using
    (Finset.card_filter_le ((vars f) ×ˢ (vars f))
      (fun e : Nat × Nat => e.1 < e.2 ∧ Phase.Broadcast f e.1 e.2))

def plan (f : Key) : Row := (edges f).biUnion fun e => {(e.1,true),(e.2,true)}

theorem plan_positive {f : Key} {l : Literal Nat} (marked : l ∈ plan f) : l.2 = true := by
  obtain ⟨⟨a,b⟩,_,endpoint⟩ := Finset.mem_biUnion.mp marked
  rcases Finset.mem_insert.mp endpoint with rfl | last
  · rfl
  · obtain rfl := Finset.mem_singleton.mp last
    rfl

theorem plan_consistent (f : Key) : ¬ Tautological (plan f) := by
  rintro ⟨l,first,other⟩
  have p := plan_positive first
  have q := plan_positive other
  simp only [p,Bool.not_true,reduceCtorEq] at q

theorem plan_active (f : Key) : Obligation.names (plan f) ⊆ vars f := by
  intro v hv
  obtain ⟨s,lit⟩ := Obligation.mem_names.mp hv
  obtain ⟨⟨a,b⟩,member,endpoint⟩ := Finset.mem_biUnion.mp lit
  obtain ⟨left,right⟩ := Finset.mem_product.mp (Finset.mem_filter.mp member).1
  simp only [Finset.mem_insert,Finset.mem_singleton, Prod.mk.injEq] at endpoint
  rcases endpoint with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption

private theorem exists_third {f : Key} (many : 2 < (vars f).card) (a b : Nat) :
    ∃ v ∈ vars f, v ≠ a ∧ v ≠ b := by
  classical
  by_contra none
  have sub : vars f ⊆ ({a,b} : Finset Nat) := by
    intro v used
    by_cases left : v = a
    · simp [left]
    by_cases right : v = b
    · simp [right]
    exact (none ⟨v,used,left,right⟩).elim
  have small : ({a,b} : Finset Nat).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  exact (not_le_of_gt many) ((Finset.card_le_card sub).trans small)

theorem edge_in_bodies {f : Key} {a b : Nat} (many : 2 < (vars f).card)
    (listed : (a,b) ∈ edges f) : ({(a,true),(b,true)} : Row) ∈ Twin.bodies f := by
  obtain ⟨v,used,va,vb⟩ := exists_third many a b
  have both := (edge_spec.mp listed).2.2.2.2 v used va vb
  let pos := Phase.busRow a b v true
  have erased : pos.erase (v,true) = ({(a,true),(b,true)} : Row) := by
    ext l
    simp only [pos,Phase.busRow,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨different,present⟩
      exact present.elim Or.inl (fun h => Or.inr (h.resolve_right different))
    · rintro (rfl | rfl)
      · exact ⟨fun eq => va (congrArg Prod.fst eq).symm,Or.inl rfl⟩
      · exact ⟨fun eq => vb (congrArg Prod.fst eq).symm,Or.inr (Or.inl rfl)⟩
  refine Twin.mem_bodies.mpr ⟨pos,both true,(v,true),by simp [pos,Phase.busRow],?_,erased⟩
  rw [Twin.mate,erased]
  have swapped : insert (Twin.opposite (v,true)) ({(a,true),(b,true)} : Row) =
      Phase.busRow a b v false := by
    ext l
    simp [Twin.opposite,Phase.busRow,or_assoc,or_comm]
  exact swapped.symm ▸ both false

def offer (cap : Nat) (f : Key) : Option Key :=
  let p := plan f
  if p.Nonempty then Phase.check cap f p else none

theorem offer_sound {cap : Nat} {f out : Key} (found : offer cap f = some out) :
    (Sat out ↔ Sat f) ∧ (vars out).card < (vars f).card := by
  unfold offer at found
  dsimp only at found
  split at found
  · exact Phase.check_sound found
  · contradiction

def prepare (cap : Nat) (f : Key) : Key := Twin.fold ((offer cap f).getD f)

theorem prepare_sat (cap : Nat) (f : Key) : Sat (prepare cap f) ↔ Sat f := by
  unfold prepare
  rw [Twin.fold_sat]
  cases status : offer cap f with
  | none => simp
  | some g => simpa only [status,Option.getD_some] using (offer_sound status).1

def decideWithPairs (cap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) &&
    let initial := prepare cap (encode (Obligation.preprocess rows))
    let reduced := Phase.run cap (vars initial).card initial
    solveWithElimination (Separator.runCuts cap (vars reduced).card reduced)

theorem decideWithPairs_correct (cap : Nat) (rows : CNF Nat) :
    decideWithPairs cap rows = true ↔ rows ∈ ThreeSAT := by
  change decideWithPairs cap rows = true ↔ (∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable
  simp only [decideWithPairs,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    solveWithElimination_correct,Separator.runCuts_sat,Phase.run_sat,prepare_sat,
    sat_encode,Obligation.preprocess_sat]

end CanonicalResidual.Paired

#print axioms CanonicalResidual.Paired.edge_budget
#print axioms CanonicalResidual.Paired.edge_in_bodies
#print axioms CanonicalResidual.Paired.decideWithPairs_correct
