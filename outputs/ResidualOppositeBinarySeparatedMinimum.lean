import ResidualOppositeBinarySeparatedRank

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open SharedAffineDenialReplay (build condition survives survives_exact)
open AffineClauseVolume (opposite)

set_option maxRecDepth 8500
set_option maxHeartbeats 1900000

def extendsOn (p : Zone) (F G : Equations) : Prop :=
  ∀ a : Assignment, F.Holds a →
    ∃ b : Assignment, G.Holds b ∧ ∀ v,p v = true → b v = a v

def sameOn (p : Zone) (F G : Equations) : Prop := extendsOn p F G ∧ extendsOn p G F

theorem row_agrees {p : Zone} {r : Clause Nat} {a b : Assignment}
    (scope : rowOn p r) (same : ∀ v,p v = true → a v = b v) : r.eval a = r.eval b := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,used,h⟩
    exact ⟨l,used,(same l.1 (scope l used)).symm.trans h⟩
  · rintro ⟨l,used,h⟩
    exact ⟨l,used,(same l.1 (scope l used)).trans h⟩

theorem left_view {p : Zone} {F H J : Equations} (left : boardOn p F)
    (right : boardOn (other p) H) (live : XORSAT.Satisfiable H)
    (same : ∀ a : Assignment,J.Holds a ↔ F.Holds a ∧ H.Holds a) : sameOn p F J := by
  obtain ⟨b,hb⟩ := live
  constructor
  · intro a ha
    exact ⟨glue p a b,(same _).mpr ⟨glue_board_left left ha,glue_board_right right hb⟩,
      fun v used => by simp [glue,used]⟩
  · intro a ha
    exact ⟨a,((same a).mp ha).1,fun _ _ => rfl⟩

private theorem survival_view {p : Zone} {F G : Equations} {r s : Clause Nat}
    (same : sameOn p F G) (rScope : rowOn p r) (sScope : rowOn p s)
    (Fr : SharedAffineDenialReplay.Covers F r) (Fs : SharedAffineDenialReplay.Covers F s) (Gr : SharedAffineDenialReplay.Covers G r) (Gs : SharedAffineDenialReplay.Covers G s) :
    survives (build F) (condition (build F) r) s =
      survives (build G) (condition (build G) r) s := by
  apply Bool.eq_iff_iff.mpr
  rw [survives_exact F Fr Fs,survives_exact G Gr Gs]
  have carries {F G : Equations} (ext : extendsOn p F G)
      (h : ∃ a, F.Holds a ∧ r.eval a = false ∧ s.eval a = false) :
      ∃ a, G.Holds a ∧ r.eval a = false ∧ s.eval a = false := by
    obtain ⟨a,ha,noR,noS⟩ := h
    obtain ⟨b,hb,same⟩ := ext a ha
    exact ⟨b,hb,(row_agrees rScope same).trans noR,(row_agrees sScope same).trans noS⟩
  exact ⟨carries same.1,carries same.2⟩

theorem trim_view {p : Zone} {F G : Equations} {r : Clause Nat}
    (same : sameOn p F G) (scope : rowOn p r) (Fr : SharedAffineDenialReplay.Covers F r) (Gr : SharedAffineDenialReplay.Covers G r) :
    MinimumClause.trim (build F,r) = MinimumClause.trim (build G,r) := by
  have live : MinimumClause.live (build F) r = MinimumClause.live (build G) r :=
    survival_view same scope (fun _ h => False.elim (List.not_mem_nil h))
      Fr (fun _ h => False.elim (List.not_mem_nil h)) Gr (fun _ h => False.elim (List.not_mem_nil h))
  have go (todo kept : Clause Nat) (todoIn : todo ⊆ r) (keptIn : kept ⊆ r) :
      todo.foldl (MinimumClause.step (build F)) kept =
        todo.foldl (MinimumClause.step (build G)) kept := by
    induction todo generalizing kept with
    | nil => rfl
    | cons l ls ih =>
      have inside := todoIn List.mem_cons_self
      have sameTest : MinimumClause.test (build F) kept l = MinimumClause.test (build G) kept l := by
        have sScope : rowOn p [opposite l] := by
          intro x used
          obtain rfl := List.mem_singleton.mp used
          exact scope l inside
        have sF : SharedAffineDenialReplay.Covers F [opposite l] := by
          intro x used
          obtain rfl := List.mem_singleton.mp used
          exact Fr l inside
        have sG : SharedAffineDenialReplay.Covers G [opposite l] := by
          intro x used
          obtain rfl := List.mem_singleton.mp used
          exact Gr l inside
        exact survival_view same (fun v hv => scope v (keptIn hv)) sScope
          (fun v hv => Fr v (keptIn hv)) sF (fun v hv => Gr v (keptIn hv)) sG
      have tail : ls ⊆ r := fun _ h => todoIn (List.mem_cons_of_mem _ h)
      simp only [List.foldl_cons,MinimumClause.step,sameTest]
      split
      · exact ih _ tail (fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ inside) (fun prior => keptIn prior))
      · exact ih _ tail keptIn
  have selected := go r [] (List.Subset.refl _) (fun _ h => (List.not_mem_nil h).elim)
  simp only [MinimumClause.trim,live,MinimumClause.selected,selected]

theorem normalized_located {p : Zone} {q : Query} (scope : located p q) :
    located p (MinimumClause.normalize q) := by
  refine ⟨scope.1,?_⟩
  intro r used l appears
  obtain ⟨s,prior,found⟩ := List.mem_filterMap.mp used
  exact scope.2 s prior l ((MinimumClause.trim_sublist found).subset appears)

theorem normalized_rows_product {p : Zone} {q t j : Query}
    (left : located p q) (right : located (other p) t)
    (liveL : XORSAT.Satisfiable q.1) (liveR : XORSAT.Satisfiable t.1)
    (sameBoard : ∀ a : Assignment,j.1.Holds a ↔ q.1.Holds a ∧ t.1.Holds a)
    (sameRows : ∀ r : Clause Nat,r ∈ j.2 ↔ r ∈ q.2 ++ t.2) (r : Clause Nat) :
    r ∈ (MinimumClause.normalize j).2 ↔
      r ∈ (MinimumClause.normalize q).2 ++ (MinimumClause.normalize t).2 := by
  let F := SeedBinary.extend q
  let H := SeedBinary.extend t
  let J := SeedBinary.extend j
  have viewL : sameOn p F J := by
    have orig := left_view left.1 right.1 liveR sameBoard
    constructor
    · intro a ha
      obtain ⟨b,hb,w⟩ := orig.1 a ((SeedBinary.extend_holds ..).mp ha)
      exact ⟨b,(SeedBinary.extend_holds ..).mpr hb,w⟩
    · intro a ha
      obtain ⟨b,hb,w⟩ := orig.2 a ((SeedBinary.extend_holds ..).mp ha)
      exact ⟨b,(SeedBinary.extend_holds ..).mpr hb,w⟩
  have viewR : sameOn (other p) H J := by
    have again : boardOn (other (other p)) q.1 := by simpa only [other_other] using left.1
    have orig := left_view right.1 again liveL (fun a => (sameBoard a).trans and_comm)
    constructor
    · intro a ha
      obtain ⟨b,hb,w⟩ := orig.1 a ((SeedBinary.extend_holds ..).mp ha)
      exact ⟨b,(SeedBinary.extend_holds ..).mpr hb,w⟩
    · intro a ha
      obtain ⟨b,hb,w⟩ := orig.2 a ((SeedBinary.extend_holds ..).mp ha)
      exact ⟨b,(SeedBinary.extend_holds ..).mpr hb,w⟩
  have trimmedL (s : Clause Nat) (src : s ∈ q.2) (used : s ∈ j.2) :
      MinimumClause.trim (build F,s) = MinimumClause.trim (build J,s) :=
    trim_view viewL (left.2 s src) (fun _ => SeedBinary.ordinary_named src)
      (fun _ => SeedBinary.ordinary_named used)
  have trimmedR (s : Clause Nat) (src : s ∈ t.2) (used : s ∈ j.2) :
      MinimumClause.trim (build H,s) = MinimumClause.trim (build J,s) :=
    trim_view viewR (right.2 s src) (fun _ => SeedBinary.ordinary_named src)
      (fun _ => SeedBinary.ordinary_named used)
  rw [List.mem_append]
  constructor
  · intro seen
    obtain ⟨s,used,eq⟩ := List.mem_filterMap.mp seen
    rcases List.mem_append.mp ((sameRows s).mp used) with fromL | fromR
    · exact .inl (List.mem_filterMap.mpr ⟨s,fromL,(trimmedL s fromL used).trans eq⟩)
    · exact .inr (List.mem_filterMap.mpr ⟨s,fromR,(trimmedR s fromR used).trans eq⟩)
  · rintro (fromL | fromR)
    · obtain ⟨s,prior,eq⟩ := List.mem_filterMap.mp fromL
      have used := (sameRows s).mpr (List.mem_append_left _ prior)
      exact List.mem_filterMap.mpr ⟨s,used,(trimmedL s prior used).symm.trans eq⟩
    · obtain ⟨s,prior,eq⟩ := List.mem_filterMap.mp fromR
      have used := (sameRows s).mpr (List.mem_append_right _ prior)
      exact List.mem_filterMap.mpr ⟨s,used,(trimmedR s prior used).symm.trans eq⟩

end CanonicalResidual.OppositeBinaryBalance.Separated
