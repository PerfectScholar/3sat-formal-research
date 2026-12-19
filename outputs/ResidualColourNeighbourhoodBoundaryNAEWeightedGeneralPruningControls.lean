import ResidualColourNeighbourhoodBoundaryNAEWeightedGeneralPruningNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Pruning

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def singletonNames (arms : WeightedFormula) : List Nat :=
  arms.map (fun r=>(r.1.headD (0,true)).1)

theorem singleton_packet_names (arms : WeightedFormula) (one : ∀ r∈arms,r.1.length=1) :
    ∀ d∈packets arms,d.1.map Prod.fst=singletonNames arms := by
  induction arms with
  | nil =>
    intro d dm
    obtain rfl := List.mem_singleton.mp dm
    rfl
  | cons r rs ih =>
    intro d dm
    obtain ⟨c,cm,hm⟩ := List.mem_flatMap.mp dm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hm
    have rest := ih (fun t tm=>one t (List.mem_cons_of_mem _ tm)) q qm
    obtain ⟨l,eq⟩ := List.length_eq_one_iff.mp (one r List.mem_cons_self)
    have cm' : c∈[([l],some true),([opposite l],some false)] := by
      simpa [eq,cells,firstMismatch] using cm
    have names : c.1.map Prod.fst=[l.1] := by
      rcases List.mem_cons.mp cm' with rfl | h
      · rfl
      · obtain rfl := List.mem_singleton.mp h
        rfl
    simp [singletonNames,eq,List.map_append,names,rest,singletonNames]

theorem no_tautology_distinct (r : Row) (nd : (r.map Prod.fst).Nodup) :
    tautology r=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨l,lm,hm⟩ := List.any_eq_true.mp h
  have op := List.contains_iff_mem.mp hm
  have same : l=opposite l := List.inj_on_of_nodup_map nd lm op rfl
  rcases l with ⟨v,b⟩
  cases b <;> simp [opposite] at same

theorem independent_singleton_stream (anchor : Lit) (arms : WeightedFormula)
    (one : ∀ r∈arms,r.1.length=1) (nd : (anchor.1::singletonNames arms).Nodup) :
    packetsPruned anchor arms=packets arms ∧ (packetsPruned anchor arms).length=2^arms.length := by
  have live (d : Packet) (dm : d∈packets arms) : livePacket anchor d=true := by
    have e := singleton_packet_names arms one d dm
    have names : ((anchor::d.1).map Prod.fst).Nodup := by
      change (anchor.1::d.1.map Prod.fst).Nodup
      rw [e]
      exact nd
    simp [livePacket,no_tautology_distinct _ names]
  have same : prune anchor (packets arms)=packets arms := List.filter_eq_self.mpr live
  exact ⟨(pruned_is_filter anchor arms).trans same,
    ((congrArg List.length ((pruned_is_filter anchor arms).trans same))).trans (singleton_packet_count arms one)⟩

#print axioms independent_singleton_stream

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Pruning

