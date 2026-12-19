import ResidualAffineObservationRankSharedNative
import Mathlib.Data.List.Perm.Subperm

/-! Every recursive child can be encoded within a fixed budget from the original clause alphabet. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open AffineClauseVolume (Query)
open AffineRows (Eqn Equations encEqn encSystem)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 2300000
set_option maxRecDepth 15000

abbrev encQuery := encPair encSystem encCNF

private abbrev LitEnc := encPair encNat encBool
private abbrev RowEnc := encList LitEnc
private abbrev NameEnc := encList encNat

private theorem encoded_perm {α : Type} (enc : α ↪ List Bool) {xs ys : List α}
    (perm : xs.Perm ys) : (encList enc xs).length = (encList enc ys).length := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp only [encList_cons,List.length_append,length_frame,ih]
  | swap a b tail =>
    simp only [encList_cons,List.length_append,length_frame]
    omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem nodup_encoding_le {α : Type} (enc : α ↪ List Bool) {xs ys : List α}
    (unique : xs.Nodup) (sub : xs ⊆ ys) : (encList enc xs).length ≤ (encList enc ys).length := by
  obtain ⟨zs,perm,listed⟩ := List.subperm_iff.mp (unique.subperm sub)
  exact (length_encList_sublist enc listed).trans (encoded_perm enc perm).le

private theorem signed_names_size (f : CNF Nat) : (NameEnc f.vars).length ≤ (encCNF f).length := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    have row : (NameEnc (r.map Prod.fst)).length ≤ (RowEnc r).length :=
      length_encList_map_le _ _ (fun l _ => length_le_encPair_left encNat encBool l)
    change (NameEnc ((r ++ f.flatten).map Prod.fst)).length ≤ (encList RowEnc (r::f)).length
    rw [List.map_append,encList_append,encList_cons,List.length_append,List.length_append,length_frame]
    change ((encList encNat) (r.map Prod.fst)).length ≤ (RowEnc r).length at row
    have old : ((encList encNat) (f.flatten.map Prod.fst)).length ≤ (encList RowEnc f).length := ih
    omega

theorem distinctNames_encoding_le (f : CNF Nat) : (NameEnc f.distinctVars).length ≤ (encCNF f).length :=
  (nodup_encoding_le encNat (CNF.nodup_distinctVars f) (fun _ h => CNF.mem_distinctVars.mp h)).trans
    (signed_names_size f)

private theorem tidy_names (q : Query) : (Components.tidy q).2.vars ⊆ q.2.vars := by
  intro v hv
  obtain ⟨c,hc,s,lit⟩ := CNF.mem_vars.mp hv
  have used : c ∈ Components.liveBody q := (List.mem_filter.mp hc).1
  obtain ⟨parent,hp,rfl⟩ := List.mem_map.mp used
  exact CNF.mem_vars.mpr ⟨parent,hp,s,(List.mem_filter.mp lit).1⟩

private theorem tidy_encoding (q : Query) : (encCNF (Components.tidy q).2).length ≤ (encCNF q.2).length := by
  change (encList RowEnc (AffineClauseBatch.trim (q.1,Components.liveBody q))).length ≤ (encList RowEnc q.2).length
  exact (length_encList_sublist RowEnc List.filter_sublist).trans
    (length_encList_map_le _ _ (fun c _ => length_encList_sublist LitEnc List.filter_sublist))

theorem projected_names (q : Query) : XORSAT.labels (observed q).1 ⊆ q.2.vars := by
  intro v hv
  obtain ⟨e,he,found⟩ := XORSAT.mem_labels.mp hv
  have inBoard := (AffineRows.project_board q.1 (outsideNames q.1 q.2.distinctVars) e he).subset found
  apply CNF.mem_distinctVars.mp
  by_contra outside
  have hidden : v ∈ outsideNames q.1 q.2.distinctVars := by simp [outsideNames,inBoard,outside]
  exact AffineRows.project_omits q.1 _ hidden e he found

private theorem readout_count (F : Equations) : (Readout.board F).length ≤ (XORSAT.labels F).length + 1 := by
  by_cases live : XORSAT.Satisfiable F
  · rw [Readout.board_rows live,List.length_map]
    omega
  · have off : ¬ (SignedAffineStamps.analyze F).1 = true :=
      fun h => live ((SignedAffineStamps.analyze_live F).mp h)
    simp [Readout.board,off]

private theorem readout_row {F : Equations} {e : Eqn} (seen : e ∈ Readout.board F) :
    e.vars = [] ∨ ∃ v ∈ XORSAT.labels F, ∃ tail : List Nat,
      tail.Sublist (XORSAT.labels F) ∧ e.vars = v :: tail := by
  by_cases live : XORSAT.Satisfiable F
  · rw [Readout.board_rows live] at seen
    obtain ⟨v,on,rfl⟩ := List.mem_map.mp seen
    exact Or.inr ⟨v,on,_,Readout.support_sublist ..,rfl⟩
  · have off : ¬ (SignedAffineStamps.analyze F).1 = true :=
      fun h => live ((SignedAffineStamps.analyze_live F).mp h)
    have equal : e = (⟨[],true⟩ : Eqn) := by simpa [Readout.board,off] using seen
    exact Or.inl (equal ▸ rfl)

private theorem readout_names (F : Equations) : XORSAT.labels (Readout.board F) ⊆ XORSAT.labels F := by
  intro v hv
  obtain ⟨e,he,found⟩ := XORSAT.mem_labels.mp hv
  rcases readout_row he with empty | ⟨u,hu,tail,sub,equal⟩
  · simp [empty] at found
  · rw [equal,List.mem_cons] at found
    exact found.elim (· ▸ hu) (fun h => sub.subset h)

private theorem split_filters {q p : Query} (used : p ∈ Joint.split q) :
    p.1.Sublist q.1 ∧ p.2.Sublist q.2 := by
  rcases List.mem_cons.mp used with rfl | other
  · exact ⟨List.filter_sublist,List.filter_sublist⟩
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp other
    exact ⟨List.filter_sublist,List.filter_sublist⟩

def prepared (q : Query) : Query := Joint.normalized (observed (Components.tidy q))

private theorem observedOnSource (q : Query) :
    XORSAT.labels (observed (Components.tidy q)).1 ⊆ q.2.vars :=
  fun _ h => tidy_names q (projected_names (Components.tidy q) h)

private theorem observedCount (q : Query) : (XORSAT.labels (observed (Components.tidy q)).1).length ≤
    q.2.distinctVars.length :=
  (XORSAT.nodup_labels _).length_le_of_subset (fun _ h => CNF.mem_distinctVars.mpr (observedOnSource q h))

private theorem observedBits (q : Query) : (NameEnc (XORSAT.labels (observed (Components.tidy q)).1)).length ≤
    (encCNF q.2).length :=
  (nodup_encoding_le encNat (XORSAT.nodup_labels _)
    (fun _ h => CNF.mem_distinctVars.mpr (observedOnSource q h))).trans (distinctNames_encoding_le q.2)

private theorem normalized_vars_bits {f : CNF Nat} {F : Equations} {e : Eqn}
    (labels : (NameEnc (XORSAT.labels F)).length ≤ (encCNF f).length)
    (used : e ∈ Readout.board F) : (NameEnc e.vars).length ≤ 3 * (encCNF f).length + 1 := by
  rcases readout_row used with empty | ⟨v,hv,tail,sub,equal⟩
  · simp [empty,NameEnc,encList_nil]
  · have head := (length_le_encList_of_mem encNat hv).trans labels
    have suffix := (length_encList_sublist encNat sub).trans labels
    rw [equal,encList_cons,List.length_append,length_frame]
    omega

/-- The affine clauses have a dense size cap from the parent CNF's original alphabet. -/
structure Within (f : CNF Nat) (p : Query) : Prop where
  cnfNames : p.2.vars ⊆ f.vars
  cnfBits : (encCNF p.2).length ≤ (encCNF f).length
  affineNames : XORSAT.labels p.1 ⊆ f.vars
  affineCount : p.1.length ≤ f.distinctVars.length + 1
  affineRowBits : ∀ e ∈ p.1, (NameEnc e.vars).length ≤ 3 * (encCNF f).length + 1

theorem pieces_within {q p : Query} (used : p ∈ Components.pieces q) : Within q.2 p := by
  have sub := split_filters (q := prepared q) used
  have board : p.1.Sublist (Readout.board (observed (Components.tidy q)).1) := sub.1
  have clause : p.2.Sublist (Components.tidy q).2 := sub.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hv
    exact tidy_names q (CNF.mem_vars.mpr ⟨c,clause.subset hc,b,hl⟩)
  · exact (length_encList_sublist RowEnc clause).trans (tidy_encoding q)
  · intro v hv
    obtain ⟨e,he,on⟩ := XORSAT.mem_labels.mp hv
    have saved := XORSAT.mem_labels.mpr ⟨e,board.subset he,on⟩
    exact observedOnSource q (readout_names _ saved)
  · exact board.length_le.trans ((readout_count _).trans (Nat.add_le_add_right (observedCount q) 1))
  · intro e he
    exact normalized_vars_bits (observedBits q) (board.subset he)

theorem piece_count (q : Query) : (Components.pieces q).length ≤ q.2.distinctVars.length + 1 := by
  let p := prepared q
  have scaffold : (Joint.scaffold p).distinctVars ⊆ q.2.distinctVars := by
    intro v hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    apply CNF.mem_distinctVars.mpr
    rcases List.mem_append.mp hr with clause | equation
    · exact tidy_names q (CNF.mem_vars.mpr ⟨r,clause,b,hl⟩)
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp equation
      obtain ⟨u,on,equal⟩ := List.mem_map.mp hl
      have same : u = v := congrArg Prod.fst equal
      have saved := XORSAT.mem_labels.mpr ⟨e,he,same ▸ on⟩
      exact observedOnSource q (readout_names _ saved)
  have count := (ClosedComponentSqueeze.components_count (Joint.scaffold p)).2
  have names := (CNF.nodup_distinctVars (Joint.scaffold p)).length_le_of_subset scaffold
  change (Joint.split p).length ≤ _
  simp only [Joint.split,List.length_cons,List.length_map]
  simp only [CNF.length_distinctVars] at names ⊢
  change (Joint.groups p).length ≤ (Joint.scaffold p).numVars at count
  omega

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared