import ResidualSignedIncidenceProjection

namespace CanonicalResidual.TwoTerminal.SignedIncidence.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open PhaseJoin.Cofactor

set_option maxHeartbeats 1050000

private theorem filters_partition {α : Type} (tests : List (α → Bool)) (xs : List α)
    (cover : ∀ x ∈ xs,∃ test ∈ tests,test x = true)
    (apart : tests.Pairwise (fun a b => ∀ x ∈ xs,a x = true → b x = false)) :
    (tests.flatMap (fun test => xs.filter test)).Perm xs := by
  induction tests generalizing xs with
  | nil =>
    have empty : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa using cover x hx)
    simp [empty]
  | cons pick others ih =>
    let rest := xs.filter (fun x => !pick x)
    obtain ⟨away,tail⟩ := List.pairwise_cons.mp apart
    have coversRest (x : α) (hx : x ∈ rest) : ∃ test ∈ others,test x = true := by
      obtain ⟨original,notPicked⟩ := List.mem_filter.mp hx
      obtain ⟨test,used,chosen⟩ := cover x original
      rcases List.mem_cons.mp used with rfl | old
      · simp [chosen] at notPicked
      · exact ⟨test,old,chosen⟩
    have apartRest : others.Pairwise (fun a b => ∀ x ∈ rest,a x = true → b x = false) :=
      tail.imp (fun h x hx => h x (List.mem_filter.mp hx).1)
    have same : others.flatMap (fun test => xs.filter test) =
        others.flatMap (fun test => rest.filter test) := by
      apply List.flatMap_congr
      intro test ht
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro x hx
      by_cases accepted : test x = true
      · have notPicked : pick x = false := Bool.eq_false_iff.mpr (fun eq => by
          have no := away test ht x hx eq
          rw [no] at accepted
          contradiction)
        simp [accepted,notPicked]
      · simp [Bool.eq_false_iff.mpr accepted]
    rw [List.flatMap_cons,same]
    exact ((ih rest coversRest apartRest).append_left _).trans (List.filter_append_perm pick xs)

theorem rows_partition (f : CNF Nat) :
    (Trim.header (query f) ++ (discover (query f)).flatMap (localRows f)).Perm f := by
  let q := query f
  let tests : List (Row → Bool) := (fun r => !touches (inside f) r) ::
    (discover q).map (fun b r => touches b r)
  have cover (r : Row) (hr : r ∈ f) : ∃ test ∈ tests, test r = true := by
    cases selected : touches (inside f) r
    · exact ⟨_,List.mem_cons_self,by simp [selected]⟩
    · obtain ⟨l,hl,inScope⟩ := (touches_iff ..).mp selected
      have active : l.1 ∈ Blocks.active q := by simpa [q,active_query] using inScope
      obtain ⟨b,known,here⟩ := Blocks.block_cover (k := ProjectionWidth.RelativeBorder.Search.fuel q) active
      exact ⟨touches b,List.mem_cons_of_mem _ (List.mem_map_of_mem (discover_mem.mpr known)),
        (touches_iff ..).mpr ⟨l,hl,here⟩⟩
  have apart : tests.Pairwise (fun a b => ∀ r ∈ f,a r = true → b r = false) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro test used r hr exterior
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
      apply Bool.eq_false_iff.mpr
      intro touchesB
      obtain ⟨l,hl,here⟩ := (touches_iff ..).mp touchesB
      have live : l.1 ∈ inside f := (Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp hb) here)).2
      have hit := (touches_iff (inside f) r).mpr ⟨l,hl,live⟩
      simp [hit] at exterior
    · apply List.pairwise_map.mpr
      apply (discover_nodup q).imp_of_mem
      intro b c hb hc apart r hr touchesB
      apply Bool.eq_false_iff.mpr
      intro touchesC
      obtain ⟨l,hl,inC⟩ := (touches_iff ..).mp touchesC
      have bOn := discover_mem.mp hb
      have cOn := discover_mem.mp hc
      have localB : r ∈ localRows f b := List.mem_filter.mpr ⟨hr,touchesB⟩
      have permitted := (Blocks.mem_active.mp (Blocks.block_scope cOn inC)).2
      have inB := catalogue_closed bOn r localB l hl permitted
      exact apart (Blocks.overlap_equal (catalogue_ready q) bOn cOn inB inC)
  have represented := filters_partition tests f cover apart
  simp only [tests,List.flatMap_cons,List.flatMap_map] at represented
  change (f.filter (fun r => !touches (inside f) r) ++
    (discover q).flatMap (fun b => f.filter (touches b))).Perm f
  exact represented

private theorem project_sublist (f : CNF Nat) (ns : Names) :
    (Component.project f ns).flatten.Sublist f.flatten := by
  unfold Component.project
  split
  · exact List.nil_sublist _
  · simp only [List.flatten_cons,List.flatten_nil,List.append_nil,Component.exteriorClause]
    exact (List.dedup_sublist _).trans List.filter_sublist

theorem compile_literal_sublist (f : CNF Nat) :
    (compile f).flatten.Sublist
      ((Trim.header (query f) ++ (discover (query f)).flatMap (localRows f)).flatten) := by
  have sub (bs : List Names) :
      (bs.flatMap (fun b => Component.project (localRows f b) b)).flatten.Sublist
        (bs.flatMap (localRows f)).flatten := by
    induction bs with
    | nil => exact List.Sublist.refl _
    | cons b bs ih =>
      simp only [List.flatMap_cons,List.flatten_append]
      exact (project_sublist _ _).append ih
  simp only [compile,List.flatten_append,pieces]
  exact (List.Sublist.refl _).append (sub _)

theorem compile_literals (f : CNF Nat) : (compile f).flatten.length ≤ f.flatten.length :=
  (compile_literal_sublist f).length_le.trans (rows_partition f).flatten.length_eq.le

theorem compile_rows (f : CNF Nat) : (compile f).length ≤ f.length := by
  let q := query f
  have known (b : Names) (hb : b ∈ discover q) : (localRows f b).length ≥ 1 := by
    obtain ⟨v,active,eq⟩ := Blocks.block_cases (discover_mem.mp hb)
    have inB : v ∈ b := (show atSeed q v = b from eq) ▸ seed_hit active
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1)
    exact List.length_pos_of_mem (mem_local.mpr ⟨hr,(v,bit),hl,inB⟩)
  have parts (bs : List Names) (good : bs ⊆ discover q) :
      (bs.flatMap (fun b => Component.project (localRows f b) b)).length ≤ (bs.flatMap (localRows f)).length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatMap_cons,List.length_append]
      have one := (Component.project_at_most_one (localRows f b) b).trans (known b (good List.mem_cons_self))
      exact Nat.add_le_add one (ih (fun _ h => good (List.mem_cons_of_mem _ h)))
  calc
    (compile f).length ≤ (Trim.header q ++ (discover q).flatMap (localRows f)).length := by
      simp only [compile,pieces,List.length_append]
      exact Nat.add_le_add_left (parts (discover q) (fun _ h => h)) _
    _ = f.length := (rows_partition f).length_eq

private theorem framed_weight {α : Type} (enc : α ↪ List Bool) (rows : List (List α)) :
    (encList (encList enc) rows).length = 2*(encList enc rows.flatten).length + rows.length := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    have frame : (encList (encList enc) (r :: rest)).length =
        2*(encList enc r).length+1 + (encList (encList enc) rest).length := by
      simp only [length_encList,List.map_cons,List.sum_cons]
    have joined : (encList enc (r ++ rest.flatten)).length =
        (encList enc r).length + (encList enc rest.flatten).length := by
      simp only [length_encList,List.map_append,List.sum_append]
    rw [frame,ih,List.flatten_cons,joined,List.length_cons]
    omega

private theorem encoding_weight (f : CNF Nat) :
    (encCNF f).length = 2*(encList BatchBinary.encLit f.flatten).length + f.length :=
  framed_weight BatchBinary.encLit f

theorem compile_bits (f : CNF Nat) : (encCNF (compile f)).length ≤ (encCNF f).length := by
  have sub := length_encList_sublist BatchBinary.encLit (compile_literal_sublist f)
  have sameSize :
      (encList BatchBinary.encLit
        ((Trim.header (query f) ++ (discover (query f)).flatMap (localRows f)).flatten)).length =
      (encList BatchBinary.encLit f.flatten).length := by
    simp only [length_encList]
    exact ((rows_partition f).flatten.map (fun l => 2*(BatchBinary.encLit l).length+1)).sum_eq
  rw [sameSize] at sub
  rw [encoding_weight,encoding_weight]
  have rows := compile_rows f
  omega

end CanonicalResidual.TwoTerminal.SignedIncidence.Components
