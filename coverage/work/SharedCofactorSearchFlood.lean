import SharedCofactorSearchFixture

/-! Local structural replay of the cap-one flood stages. Each active name
has at least three distinct co-occurring names. No singleton interior can
fit in one or two boundary names, so there is no call to a capped solver. -/
namespace CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture.FloodReplay

open Cslib.Logic.PL SemanticSupport

def neighbors (v : Nat) : Finset Nat := ((TwoTerminal.localRows formula [v]).vars.toFinset).erase v

private theorem degree {v : Nat} (live : v ∈ formula.distinctVars) : 3 ≤ (neighbors v).card := by
  have audit : formula.distinctVars.all (fun v => decide (3 ≤ (neighbors v).card)) = true := by
    decide +native
  exact of_decide_eq_true (List.all_eq_true.mp audit v live)

private theorem not_closed {v : Nat} (live : v ∈ formula.distinctVars) (e : TwoTerminal.Ends) :
    ¬ TwoTerminal.Closed formula e [v] := by
  intro closed
  have sub : neighbors v ⊆ ({e.1,e.2} : Finset Nat) := by
    intro w hw
    obtain ⟨off,find⟩ := Finset.mem_erase.mp hw
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp find)
    rcases closed r hr (w,b) lit with inside | first | second
    · exact (off (List.mem_singleton.mp inside)).elim
    · simp [first]
    · simp [second]
  have atMost : ({e.1,e.2} : Finset Nat).card ≤ 2 := by
    by_cases same : e.1 = e.2 <;> simp [same]
  have size := (degree live).trans ((Finset.card_le_card sub).trans atMost)
  omega

private theorem no_interior {inside : List Nat} (nonempty : inside ≠ [])
    (short : inside.length ≤ 1) (live : inside ⊆ formula.distinctVars)
    (e : TwoTerminal.Ends) (closed : TwoTerminal.Closed formula e inside) : False := by
  rcases inside with _ | ⟨v,rest⟩
  · exact nonempty rfl
  · have nil : rest = [] := List.length_eq_zero_iff.mp (by simp at short; omega)
    subst rest
    exact not_closed (live (by simp)) e closed

private theorem unary_layout_false (e : TwoTerminal.Ends) : NeutralFlood.layout 1 formula e.1
    (TwoTerminal.flood 1 formula (e.1,e.1) e.2) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨nonempty,_,short,closed⟩ := (NeutralFlood.layout_iff ..).mp yes
  have live : TwoTerminal.flood 1 formula (e.1,e.1) e.2 ⊆ formula.distinctVars := by
    simpa [TwoTerminal.flood] using TwoTerminal.grow_active formula (e.1,e.1) [e.2]
  exact no_interior nonempty short live _ closed

private theorem signed_regions_nil (e : TwoTerminal.Ends) : SignedFlood.certified 1 formula e = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro inside seen
  have valid := (TwoTerminal.valid_iff ..).mp (List.mem_filter.mp seen).2
  exact no_interior valid.2.2.2.1 valid.2.2.2.2.2.1 valid.2.2.2.2.1 e valid.2.2.2.2.2.2

private theorem guards_nil_of (ps : List ForcedFlood.Plan) (all : ∀ p ∈ ps, p = ([],[])) :
    ForcedFlood.guards ps = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨p,hp,haveRow⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  simp [all p hp] at haveRow

private theorem regions_nil_of (ps : List ForcedFlood.Plan) (all : ∀ p ∈ ps, p = ([],[]))
    (lock : List Nat) : (ForcedFlood.regions lock ps).flatten = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨r,hr,used⟩ := List.mem_flatten.mp hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  simp [all p (List.mem_filter.mp hp).1] at used

private theorem all_unary (p : ForcedFlood.Plan) (seen : p ∈ ForcedFlood.plans 1 formula) :
    p = ([],[]) := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp seen
  simp [ForcedFlood.offer,ForcedFlood.profile,unary_layout_false]

theorem unary_fixed : FloodClosure.advance 1 formula = formula := by
  have empty : Probe.emptyRow formula = false := by decide +kernel
  have G := guards_nil_of _ all_unary
  have R := regions_nil_of _ all_unary (ForcedFlood.guards (ForcedFlood.plans 1 formula)).distinctVars
  have inv : FloodClosure.invalid ([] : CNF Nat) = false := by decide +kernel
  simp [FloodClosure.advance,empty,FloodClosure.commit,FloodClosure.exterior,FloodClosure.removed,
    R,G,inv,TwoTerminal.outsideRows,TwoTerminal.touches]

private theorem packet_empty (e : TwoTerminal.Ends) : SignedFlood.packet 1 formula e = (e,[],[]) := by
  simp [SignedFlood.packet,signed_regions_nil,SignedFlood.rejects]

private theorem all_signed (p : ForcedFlood.Plan) (seen : p ∈ SignedFlood.planList 1 formula) :
    p = ([],[]) := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp seen
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
  simp [packet_empty,SignedFlood.asPlan,SignedFlood.summary]

theorem signed_guards_nil : SignedLearning.fresh 1 formula = [] := by
  simp [SignedLearning.fresh,SignedLearning.guards,guards_nil_of _ all_signed]

private theorem framed_eq : SignedFlood.framed 1 formula = formula := by
  simp [SignedFlood.framed,ForcedFlood.finish,regions_nil_of _ all_signed,guards_nil_of _ all_signed,
    TwoTerminal.outsideRows,TwoTerminal.touches]

private theorem edges_nil : SignedFlood.edges 1 formula = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨q,hq,hit⟩ := List.mem_filterMap.mp hr
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
  simp [packet_empty,SignedFlood.edgeFor,SignedFlood.excludesParity] at hit

theorem signed_does_not_shrink : ¬ (SignedLearning.signed 1 formula).numVars < formula.numVars := by
  unfold SignedLearning.signed SignedFlood.prepare
  rw [framed_eq,edges_nil]
  decide +native

end CanonicalResidual.Coverage.SharedCofactorFold.SearchFixture.FloodReplay
