import ResidualWidePairCapacityColour
import Mathlib.Combinatorics.Hall.Finite

namespace CanonicalResidual.WidePairSupport.Capacity.ColourImages

open Cslib.Logic.PL Finset
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color key_eq)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (raw rows row lit)
open ColourApexFold (Graph adjacent adjacent_symm ShortCycleFree)
open ColourApexFold.SquareParityPadding (Loopless)
open ChoicePair (Choice State)
open ChoicePair.MatchingRelaxation (Tags Valid label insert classify tags tags_valid tags_cover refutes)

set_option maxHeartbeats 2100000
set_option maxRecDepth 18000

/-- Count all offers in a set of rows before checking any individual Hall
subset. Three distinct offers per row and at most three per label suffice. -/
theorem hall_of_fibres {I K : Type} [Fintype I] [DecidableEq I] [DecidableEq K]
    {k : Nat} (positive : 0 < k) (tag : I × Fin k → K)
    (fit : ∀ x,(univ.filter fun p => tag p = x).card ≤ k) :
    ∃ pick : I → K,Function.Injective pick ∧ ∀ i,∃ c : Fin k,tag (i,c) = pick i := by
  let menu (i : I) := (univ : Finset (Fin k)).image fun c => tag (i,c)
  have hall : ∀ s : Finset I,s.card ≤ (s.biUnion menu).card := by
    intro s
    let offers := s.product (univ : Finset (Fin k))
    have sends (x : I × Fin k) (hx : x ∈ offers) : tag x ∈ s.biUnion menu := by
      exact mem_biUnion.mpr ⟨x.1,(mem_product.mp hx).1,mem_image_of_mem _ (mem_univ _)⟩
    have bound := card_le_mul_card_image_of_maps_to sends k (fun x _ =>
      (card_le_card (filter_subset_filter _ (subset_univ offers))).trans (fit x))
    have size : offers.card = s.card * k := by simp [offers]
    rw [size,Nat.mul_comm s.card k] at bound
    exact Nat.le_of_mul_le_mul_left bound positive
  obtain ⟨pick,unique,has⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' menu).mp hall
  exact ⟨pick,unique,fun i => by simpa [menu] using has i⟩

private def RowDistinct (ts : Tags) : Prop :=
  ∀ a ∈ ts,∀ b ∈ ts,a.2 = b.2 → a.1.1 = b.1.1 → a.1 = b.1

private theorem insert_rowDistinct {p : ChoicePair.MatchingRelaxation.Input} {ts : Tags} {a : Choice}
    (valid : Valid p.1 ts) (safe : RowDistinct ts) (fresh : a ∉ ts.map Prod.fst) :
    RowDistinct (insert p ts a) := by
  have new (b : ChoiceMatching.Tag) (hb : b ∈ ts) (same : label p ts a = b.2) (rowId : a.1 = b.1.1) : False := by
    unfold label at same
    cases h : ts.find? (fun t => p.2.contains t.2 && ChoicePair.MatchingRelaxation.fits p.1 ts a t.2) with
    | none =>
      rw [h] at same
      change a = b.2 at same
      exact fresh (show a ∈ ts.map Prod.fst from same.symm ▸ valid.representatives b hb)
    | some t =>
      have found := List.find?_some (p := fun (t : ChoiceMatching.Tag) => p.2.contains t.2 &&
        ChoicePair.MatchingRelaxation.fits p.1 ts a t.2) h
      have yes := (Bool.and_eq_true_iff.mp found).2
      have check := List.all_eq_true.mp yes b hb
      rw [h] at same
      change t.2 = b.2 at same
      simp [same,rowId] at check
  intro b hb c hc eq same
  rcases List.mem_cons.mp hb with rfl | oldB <;> rcases List.mem_cons.mp hc with rfl | oldC
  · rfl
  · exact (new c oldC eq same).elim
  · exact (new b oldB eq.symm same.symm).elim
  · exact safe b oldB c oldC eq same

private theorem fold_rowDistinct (p : ChoicePair.MatchingRelaxation.Input)
    (todo : List Choice) {ts : Tags} (valid : Valid p.1 ts) (safe : RowDistinct ts)
    (unique : todo.Nodup) (apart : ∀ a ∈ todo,a ∉ ts.map Prod.fst) :
    RowDistinct (todo.foldl (insert p) ts) := by
  induction todo generalizing ts with
  | nil => exact safe
  | cons a rest ih =>
    obtain ⟨unused,tailUnique⟩ := List.nodup_cons.mp unique
    have fresh := apart a List.mem_cons_self
    apply ih (ChoicePair.MatchingRelaxation.insert_valid valid fresh) (insert_rowDistinct valid safe fresh) tailUnique
    intro b hb hit
    change b ∈ a :: ts.map Prod.fst at hit
    rcases List.mem_cons.mp hit with rfl | old
    · exact unused hb
    · exact apart _ (List.mem_cons_of_mem _ hb) old

theorem tags_rowDistinct (s : State) : RowDistinct (tags s) := by
  unfold tags classify
  apply fold_rowDistinct
  · exact ⟨by simp,by simp⟩
  · simp [RowDistinct]
  · exact List.nodup_dedup _
  · simp

/-- Every clique of visible vertices has at most three members. -/
def SmallCliques (g : Graph) : Prop :=
  ∀ s : Finset Nat,s ⊆ g.1.toFinset → Set.Pairwise (↑s : Set Nat) (fun u v => adjacent g u v = true) → s.card ≤ 3

abbrev Index (g : Graph) := Fin g.1.dedup.length

def vertexAt (g : Graph) (i : Index g) : Nat := g.1.dedup[i.val]

theorem vertexAt_inj (g : Graph) : Function.Injective (vertexAt g) := by
  intro i j h
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff (List.nodup_dedup _) (hi := i.isLt) (hj := j.isLt)).mp h

theorem vertexAt_mem (g : Graph) (i : Index g) : vertexAt g i ∈ g.1 :=
  List.mem_dedup.mp (List.getElem_mem i.isLt)

def boardState (g : Graph) : State := lift (seed g) (rows g)

def boardOffer (g : Graph) (i : Index g) (c : Color) : Choice := (i.val,lit (vertexAt g i) c)

theorem domains_length (g : Graph) : (boardState g).1.length = g.1.dedup.length := by
  simp [boardState,lift,rows]

theorem domain_at (g : Graph) (i : Index g) :
    (boardState g).1[i.val]'((domains_length g).symm ▸ i.isLt) = (row (vertexAt g i),i.val) := by
  simp [boardState,lift,List.getElem_zipIdx,rows,vertexAt]

theorem boardOffer_mem (g : Graph) (i : Index g) (c : Color) :
    boardOffer g i c ∈ ChoicePair.options (boardState g).1 := by
  have hd : (row (vertexAt g i),i.val) ∈ (boardState g).1 := domain_at g i ▸ List.getElem_mem ..
  exact ChoicePair.offer_mem hd (lit_mem_row (vertexAt g i) c)

theorem boardOffer_inj (g : Graph) : Function.Injective (fun p : Index g × Color => boardOffer g p.1 p.2) := by
  intro p q h
  have i : p.1 = q.1 := Fin.ext (congrArg Prod.fst h)
  have c : p.2 = q.2 := (key_eq.mp (congrArg (fun a : Choice => a.2.1) h)).2
  exact Prod.ext i c

theorem compat_colours {g : Graph} (free : Loopless g) (i j : Index g) (c d : Color) :
    compat (seed g) (boardOffer g i c) (boardOffer g j d) = true ↔
      adjacent g (vertexAt g i) (vertexAt g j) = false ∨ c ≠ d := by
  simp only [compat,boardOffer,Bool.and_eq_true,List.contains_iff_mem]
  have hi := vertexAt_mem g i
  have hj := vertexAt_mem g j
  rw [seed_edge free hi hj,seed_edge free hj hi,← adjacent_symm g (vertexAt g i) (vertexAt g j),ne_comm (a := d)]
  exact and_self_iff

theorem allows_colours {g : Graph} (free : Loopless g) (i j : Index g) (c d : Color) :
    ChoicePair.allowed (boardState g).2 (boardOffer g i c) (boardOffer g j d) = true ↔
      adjacent g (vertexAt g i) (vertexAt g j) = false ∨ c ≠ d := by
  have hi := boardOffer_mem g i c
  have hj := boardOffer_mem g j d
  refine Iff.trans ?_ (compat_colours free i j c d)
  change ChoicePair.allowed (withEdges (seed g) (ChoicePair.options (boardState g).1))
    (boardOffer g i c) (boardOffer g j d) = true ↔ _
  simp only [ChoicePair.allowed,Bool.and_eq_true,List.contains_iff_mem,mem_withEdges,hi,hj,true_and]
  rw [compat_symm (seed g) (boardOffer g j d) (boardOffer g i c)]
  exact and_self_iff

theorem relaxation_passes {g : Graph} (free : Loopless g) (small : SmallCliques g) :
    refutes (boardState g) = false := by
  classical
  let s := boardState g
  let ds := ChoiceMatching.lists (tags s) s.1
  have tagged (p : Index g × Color) : ∃ t ∈ tags s,t.1 = boardOffer g p.1 p.2 :=
    List.mem_map.mp (tags_cover s (boardOffer_mem g p.1 p.2))
  choose tag seen ofOffer using tagged
  let category (p : Index g × Color) := (tag p).2
  have bounded (x : Choice) : (univ.filter fun p => category p = x).card ≤ 3 := by
    let choices : Finset (Index g × Color) := univ.filter fun p => category p = x
    let loc (p : Index g × Color) := vertexAt g p.1
    have vertexInject : Set.InjOn loc ↑choices := by
      intro p hp q hq same
      have id : p.1 = q.1 := vertexAt_inj g same
      have kp := (mem_filter.mp hp).2
      have kq := (mem_filter.mp hq).2
      apply boardOffer_inj g
      change boardOffer g p.1 p.2 = boardOffer g q.1 q.2
      rw [← ofOffer p,← ofOffer q]
      exact tags_rowDistinct s _ (seen p) _ (seen q) (kp.trans kq.symm) (by simp [ofOffer,boardOffer,id])
    have near : Set.Pairwise (↑(choices.image loc) : Set Nat) (fun u v => adjacent g u v = true) := by
      intro u hu v hv apart
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      have diff : p.1 ≠ q.1 := fun same => apart (congrArg (vertexAt g) same)
      have kp := (mem_filter.mp hp).2
      have kq := (mem_filter.mp hq).2
      have different : (tag p).1.1 ≠ (tag q).1.1 := by
        rw [ofOffer p,ofOffer q]
        exact fun eq => diff (Fin.ext eq)
      have deny := (tags_valid s).incompatible _ (seen p) _ (seen q) (kp.trans kq.symm) different
      rw [ofOffer p,ofOffer q] at deny
      apply Bool.eq_true_of_not_eq_false
      intro no
      exact Bool.false_ne_true (deny.symm.trans ((allows_colours free p.1 q.1 p.2 q.2).mpr (.inl no)))
    have names : choices.image loc ⊆ g.1.toFinset := by
      intro u hu
      obtain ⟨p,_,rfl⟩ := mem_image.mp hu
      exact List.mem_toFinset.mpr (vertexAt_mem g p.1)
    change choices.card ≤ 3
    rw [← card_image_of_injOn vertexInject]
    exact small _ names near
  obtain ⟨pick,inj,fit⟩ := hall_of_fibres (by decide : 0 < 3) category bounded
  have count : ds.length = g.1.dedup.length := by simp [ds,ChoiceMatching.lists,s,domains_length]
  let toIdx (i : Fin ds.length) : Index g := ⟨i.val,count ▸ i.isLt⟩
  have matchable : ChoiceMatching.Matchable ds := by
    refine ⟨pick ∘ toIdx,fun i j h => Fin.ext (congrArg (fun j : Index g => j.val) (inj h)),?_⟩
    intro i
    obtain ⟨c,hc⟩ := fit (toIdx i)
    let p := (toIdx i,c)
    have rowId : (tag p).1.1 = i.val := by rw [ofOffer p]; rfl
    have row : ds[i.val] = ChoiceMatching.rowColors (tags s) (row (vertexAt g (toIdx i)),i.val) := by
      unfold ds ChoiceMatching.lists
      rw [List.getElem_map,domain_at g (toIdx i)]
    rw [row]
    exact List.mem_map.mpr ⟨tag p,List.mem_filter.mpr ⟨seen p,by simp [rowId]⟩,hc⟩
  change (!ChoiceMatching.decideMatch ds) = false
  rw [(ChoiceMatching.decideMatch_exact _).mpr matchable]
  rfl

end CanonicalResidual.WidePairSupport.Capacity.ColourImages
