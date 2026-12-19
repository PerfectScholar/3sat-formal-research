import ResidualChoiceFrontierBlockSummary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.BlockSummary

open Cslib.Logic.PL
open PhaseJoin.Cofactor

private theorem grow_mono (q : Trim.Query) {a b : List Nat} (subset : a ⊆ b) :
    Blocks.grow q a ⊆ Blocks.grow q b := by
  intro v hv
  obtain ⟨active,before | neighbor⟩ := Blocks.mem_grow.mp hv
  · exact Blocks.mem_grow.mpr ⟨active,Or.inl (subset before)⟩
  · obtain ⟨r,hr,bit,seen⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp neighbor)
    obtain ⟨present,l,use,inside⟩ := TwoTerminal.mem_local.mp hr
    have listed := TwoTerminal.mem_local.mpr ⟨present,⟨l,use,subset inside⟩⟩
    exact Blocks.mem_grow.mpr ⟨active,Or.inr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,listed,bit,seen⟩))⟩

private theorem reach_monotone {q : Trim.Query} {v : Nat} (active : v ∈ Blocks.active q) (k : Nat) :
    Blocks.reach k q v ⊆ Blocks.reach (k+1) q v := by
  rw [Blocks.reach_succ]
  exact fun w hw => Blocks.mem_grow.mpr ⟨(Blocks.reach_active active k).2 hw,Or.inl hw⟩

private theorem reach_nodup (q : Trim.Query) (v k : Nat) : (Blocks.reach k q v).Nodup := by
  cases k
  · simp [Blocks.reach]
  · rw [Blocks.reach_succ]
    exact ((CNF.nodup_distinctVars _).filter _).filter _

private theorem reaches_closed {q : Trim.Query} {v : Nat} {b : List Nat} {cap : Nat}
    (active : v ∈ Blocks.active q) (start : v ∈ b) (sealed : Blocks.Closed q b) (small : b.length ≤ cap) :
    Blocks.Closed q (Blocks.reach cap q v) ∧ (Blocks.reach cap q v).length ≤ cap := by
  have within (k : Nat) : Blocks.reach k q v ⊆ b := by
    induction k with
    | zero =>
      intro w hw
      exact (List.mem_singleton.mp hw).symm ▸ start
    | succ k ih =>
      rw [Blocks.reach_succ]
      exact fun w hw => (Blocks.closed_iff.mp sealed) (grow_mono q ih hw)
  have progress (k : Nat) :
      Blocks.Closed q (Blocks.reach k q v) ∨ k+1 ≤ (Blocks.reach k q v).length := by
    induction k with
    | zero => exact Or.inr (Nat.le_refl 1)
    | succ k ih =>
      by_cases final : Blocks.Closed q (Blocks.reach (k+1) q v)
      · exact Or.inl final
      · have oldOpen : ¬ Blocks.Closed q (Blocks.reach k q v) := by
          intro oldClosed
          have oldBack : Blocks.reach (k+1) q v ⊆ Blocks.reach k q v := by
            rw [Blocks.reach_succ]
            exact Blocks.closed_iff.mp oldClosed
          apply final
          exact Blocks.closed_iff.mpr (fun w hw =>
            reach_monotone active k ((Blocks.closed_iff.mp oldClosed) (grow_mono q oldBack hw)))
        have strict : ¬ Blocks.reach (k+1) q v ⊆ Blocks.reach k q v := by
          intro stays
          apply oldOpen
          exact Blocks.closed_iff.mpr (by rw [← Blocks.reach_succ]; exact stays)
        obtain ⟨w,new,notOld⟩ : ∃ w ∈ Blocks.reach (k+1) q v,w ∉ Blocks.reach k q v := by
          classical
          by_contra all
          push Not at all
          exact strict all
        have bumps : (w::Blocks.reach k q v).length ≤ (Blocks.reach (k+1) q v).length :=
          (List.nodup_cons.mpr ⟨notOld,reach_nodup q v k⟩).length_le_of_subset (by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | old
            · exact new
            · exact reach_monotone active k old)
        exact Or.inr ((Nat.succ_le_succ (ih.resolve_left oldOpen)).trans bumps)
  have width := ((reach_nodup q v cap).length_le_of_subset (within cap)).trans small
  exact ⟨(progress cap).resolve_right (by omega),width⟩

theorem ready_of_closed_cover {cap : Nat} {q : Query}
    (covered : ∀ v ∈ hidden q,∃ b : List Nat,v ∈ b ∧ b.length ≤ cap ∧ Blocks.Closed (shape q) b) :
    ready cap q = true := by
  apply List.all_eq_true.mpr
  intro part known
  obtain ⟨v,active,rfl⟩ := Blocks.block_cases known
  obtain ⟨b,starter,small,closed⟩ := covered v (Blocks.mem_active.mp active).2
  have ⟨connected,bound⟩ := reaches_closed active starter closed small
  have same (w : Nat) : w ∈ Blocks.offer cap (shape q) v ↔ w ∈ Blocks.reach cap (shape q) v :=
    Blocks.offer_mem active
  have width : (Blocks.offer cap (shape q) v).length ≤ cap :=
    ((((CNF.nodup_distinctVars _).filter _).filter _).length_le_of_subset (fun w hv => (same w).mp hv)).trans bound
  have fits : Blocks.Closed (shape q) (Blocks.offer cap (shape q) v) :=
    Blocks.closed_iff.mpr (fun w hv => (same w).mpr
      ((Blocks.closed_iff.mp connected) (grow_mono _ (fun u hu => (same u).mp hu) hv)))
  exact Blocks.check_iff.mpr ⟨width,fits⟩

theorem ready_one_if_one_hidden {q : Query}
    (unique : ∀ t ∈ q.1, ∀ v ∈ t.1, ∀ w ∈ t.1,v ∈ hidden q → w ∈ hidden q → v = w) :
    ready 1 q = true := by
  apply ready_of_closed_cover
  intro v privateName
  refine ⟨[v],by simp,by simp,?_⟩
  intro row loc l used isHidden
  obtain ⟨inFormula,l',used',eq⟩ := TwoTerminal.mem_local.mp loc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp inFormula
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used'
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp used
  have eqX : x = v := List.mem_singleton.mp eq
  subst x
  exact List.mem_singleton.mpr (unique t ht w hw v hx isHidden privateName)

/-- The compressed table can replace its whole block of factors inside a larger network. -/
theorem compile_in_context {sharedCap localCap : Nat} {q : Query} {t : Table} {outside : Network}
    (picked : compile sharedCap localCap q = some t)
    (interface : ∀ v ∈ names q.1,v ∈ names outside → v ∈ q.2) :
    Sat (t::outside) ↔ Sat (q.1++outside) := by
  constructor
  · rintro ⟨a,valid⟩
    obtain ⟨x,agreesOn,inside⟩ := (compile_exact picked a).mp (valid t List.mem_cons_self)
    let combined (v : Nat) := if v ∈ names q.1 then x v else a v
    refine ⟨combined,?_⟩
    intro s hs
    rcases List.mem_append.mp hs with localFactor | other
    · have same (v : Nat) (used : v ∈ s.1) : combined v = x v := by
        exact ite_eq_left (mem_names.mpr ⟨s,localFactor,used⟩)
      exact (eval_congr same).trans (inside s localFactor)
    · have same (v : Nat) (used : v ∈ s.1) : combined v = a v := by
        by_cases hit : v ∈ names q.1
        · exact (ite_eq_left hit).trans (agreesOn v (interface v hit (mem_names.mpr ⟨s,other,used⟩)))
        · exact ite_eq_right hit
      exact (eval_congr same).trans (valid s (List.mem_cons_of_mem _ other))
  · rintro ⟨a,valid⟩
    refine ⟨a,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | other
    · exact (compile_exact picked a).mpr ⟨a,fun _ _ => rfl,fun s hs => valid s (List.mem_append_left _ hs)⟩
    · exact valid s (List.mem_append_right _ other)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.BlockSummary
