import ResidualChoiceFrontierMajorityWideNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Wide

def monochrome (n : Nat) : Table := (List.range n,palette.map fun v => List.replicate n v)

theorem monochrome_eval (n : Nat) (a : Assignment) :
    eval (monochrome n) a = true ↔ ∃ v : Value,∀ i < n,a i = v := by
  have constRow (v : Value) : (List.range n).map (fun _ => v) = List.replicate n v := by
    simp [List.map_const']
  rw [eval,List.contains_iff_mem]
  change (List.range n).map a ∈ palette.map (fun v => List.replicate n v) ↔ _
  constructor
  · intro yes
    obtain ⟨v,_,same⟩ := List.mem_map.mp yes
    rw [← constRow] at same
    exact ⟨v,fun i hi => (List.map_inj_left.mp same i (List.mem_range.mpr hi)).symm⟩
  · rintro ⟨v,all⟩
    have inPalette : v ∈ palette := by rcases v with _ | (_ | _) <;> decide
    refine List.mem_map.mpr ⟨v,inPalette,?_⟩
    rw [← constRow]
    exact List.map_congr_left (fun i hi => (all i (List.mem_range.mp hi)).symm)

private theorem monochrome_closed (n : Nat) : TableClosedBy Ties.firstRule (monochrome n) := by
  intro a b c ha hb hc
  obtain ⟨x,hx⟩ := (monochrome_eval n a).mp ha
  obtain ⟨y,hy⟩ := (monochrome_eval n b).mp hb
  obtain ⟨z,hz⟩ := (monochrome_eval n c).mp hc
  exact (monochrome_eval n _).mpr ⟨Ties.firstOnTie x y z,fun i hi => by
    simp [combineBy,Ties.firstRule,hx i hi,hy i hi,hz i hi]⟩

theorem monochrome_wide_accepted (n : Nat) : decideWide [monochrome n] = some true := by
  obtain ⟨b,answer⟩ := (decideWide_total [monochrome n]).mpr
    ⟨Ties.firstRule,fun t ht => (List.mem_singleton.mp ht).symm ▸ monochrome_closed n⟩
  have yes : Sat [monochrome n] :=
    ⟨fun _ => none,fun t ht => (List.mem_singleton.mp ht).symm ▸ (monochrome_eval n _).mpr ⟨none,by simp⟩⟩
  have bit := (decideWide_exact answer).mpr yes
  rwa [bit] at answer

theorem monochrome_binary_entry_declines (n : Nat) : Ordered.decideOrdered [monochrome (n+3)] = none := by
  cases ans : Ordered.decideOrdered [monochrome (n+3)] with
  | none => rfl
  | some b =>
    have cap := (Ordered.decideOrdered_total.mp ⟨b,ans⟩).1
      (monochrome (n+3)) List.mem_cons_self
    simp [monochrome] at cap

def evenTriple : Table :=
  ([0,1,2],[[some false,some false,some false],[some false,some true,some true],
    [some true,some false,some true],[some true,some true,some false]])

private theorem even_pair_closed (q : Table) (hq : q ∈ pairs evenTriple) : TableClosedBy fixedOperations q :=
  (check_iff q).mp (List.all_eq_true.mp (show (pairs evenTriple).all check = true by decide +kernel) q hq)

private def oddPoint (v : Nat) : Value := some (v == 0)

theorem even_missing_model : Holds (pairs evenTriple) oddPoint ∧ eval evenTriple oddPoint = false := by
  exact ⟨List.all_eq_true.mp (show (pairs evenTriple).all (fun q => eval q oddPoint) = true by decide +kernel),
    by decide +kernel⟩

theorem even_pairs_recognized : Ordered.recognizes (pairNetwork [evenTriple]) = true := by
  refine (Ordered.recognizes_exact (pairNetwork_rank [evenTriple])).mpr ⟨fixedOperations,?_⟩
  intro q hq
  obtain ⟨t,ht,within⟩ := List.mem_flatMap.mp hq
  exact even_pair_closed q ((List.mem_singleton.mp ht) ▸ within)

theorem even_wide_declines : decideWide [evenTriple] = none := by
  have outside : noExtra evenTriple = false :=
    Bool.eq_false_iff.mpr (fun good => by
      have yes := ((noExtra_exact even_pair_closed).mp good oddPoint).mp even_missing_model.1
      exact Bool.false_ne_true (even_missing_model.2.symm.trans yes))
  simp [decideWide,recognizes,even_pairs_recognized,outside]

theorem nullary_verdicts :
    decideWide [([],[])] = some false ∧ decideWide [([],[[]])] = some true := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Wide
