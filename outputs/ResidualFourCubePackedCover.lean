import ResidualFourCubeSharedPivotNative
import ResidualScopeExteriorPolarityNative

/-! A maximal packing supplies a small transversal of the wide rows. -/
namespace CanonicalResidual.FourCube.PackedCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth

def hits (names : List Nat) (r : Clause Nat) : Bool := r.any fun l => names.contains l.1

theorem hits_iff (names : List Nat) (r : Clause Nat) :
    hits names r = true ↔ ∃ l ∈ r,l.1 ∈ names := by
  simp [hits,List.any_eq_true]

def push (p : CNF Nat) (r : Clause Nat) : CNF Nat :=
  if hits p.distinctVars r then p else r::p

def pack (f : CNF Nat) : CNF Nat := f.foldl push []

def cover (f : CNF Nat) : List Nat := (pack f).distinctVars

private theorem in_row {r : Clause Nat} {p : CNF Nat} (used : r ∈ p)
    {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ p.distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩)

private theorem push_subset (p : CNF Nat) (r : Clause Nat) : p ⊆ push p r := by
  intro c hc
  by_cases h : hits p.distinctVars r = true
  · simpa [push,h] using hc
  · simp [push,h,hc]

private theorem names_mono {p q : CNF Nat} (sub : p ⊆ q) : p.distinctVars ⊆ q.distinctVars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  exact in_row (sub hr) hl

private theorem grow (f p : CNF Nat) : p ⊆ f.foldl push p := by
  induction f generalizing p with
  | nil => exact fun _ h => h
  | cons r f ih =>
    exact fun _ h => ih (push p r) (push_subset p r h)

theorem cover_hits {f : CNF Nat} (nonempty : ∀ r ∈ f,r ≠ []) :
    ∀ r ∈ f,hits (cover f) r = true := by
  have loop (todo p : CNF Nat) (nz : ∀ r ∈ todo,r ≠ []) :
      ∀ r ∈ todo,hits (todo.foldl push p).distinctVars r = true := by
    induction todo generalizing p with
    | nil => simp
    | cons r todo ih =>
      intro c hc
      rcases List.mem_cons.mp hc with same | after
      · subst c
        have here : hits (push p r).distinctVars r = true := by
          by_cases h : hits p.distinctVars r = true
          · simp [push,h]
          · cases r with
            | nil => exact (nz [] List.mem_cons_self rfl).elim
            | cons l ls =>
              apply (hits_iff ..).mpr
              have used : (l :: ls : Clause Nat) ∈ push p (l :: ls) := by simp [push,h]
              exact ⟨l,List.mem_cons_self,in_row used List.mem_cons_self⟩
        obtain ⟨l,hl,keep⟩ := (hits_iff ..).mp here
        exact (hits_iff ..).mpr ⟨l,hl,names_mono (grow todo (push p r)) keep⟩
      · exact ih (push p r) (fun row mem => nz row (List.mem_cons_of_mem _ mem)) c after
  exact loop f [] nonempty

private theorem push_sublist (seen : CNF Nat) (p : CNF Nat) (hp : p.reverse.Sublist seen) (r : Clause Nat) :
    (push p r).reverse.Sublist (seen ++ [r]) := by
  by_cases h : hits p.distinctVars r = true
  · simpa [push,h] using hp.trans (List.sublist_append_left seen [r])
  · simpa [push,h] using hp.append (List.Sublist.refl [r])

private theorem fold_sublist (f seen p : CNF Nat) (hp : p.reverse.Sublist seen) :
    (f.foldl push p).reverse.Sublist (seen ++ f) := by
  induction f generalizing seen p with
  | nil => simpa using hp
  | cons r f ih => simpa [List.append_assoc] using ih (seen ++ [r]) (push p r) (push_sublist seen p hp r)

theorem pack_subset (f : CNF Nat) : pack f ⊆ f := by
  have h : (pack f).reverse.Sublist f := by simpa [pack] using fold_sublist f [] [] (by simp)
  exact fun _ hr => h.subset (List.mem_reverse.mpr hr)

def Apart (r s : Clause Nat) : Prop := ∀ l ∈ r,∀ m ∈ s,l.1 ≠ m.1

theorem pack_pairwise (f : CNF Nat) : (pack f).Pairwise Apart := by
  have fold (todo p : CNF Nat) (disjoint : p.Pairwise Apart) :
      (todo.foldl push p).Pairwise Apart := by
    induction todo generalizing p with
    | nil => exact disjoint
    | cons r todo ih =>
      apply ih
      by_cases touched : hits p.distinctVars r = true
      · simpa [push,touched] using disjoint
      · simp only [push,touched,Bool.false_eq_true,ite_false,List.pairwise_cons]
        refine ⟨fun s hs l hl m hm eq => touched ((hits_iff ..).mpr ⟨l,hl,?_⟩),disjoint⟩
        simpa only [eq] using in_row hs hm
  exact fold f [] (by simp)

theorem pack_card_le {f : CNF Nat} (s : Finset Nat)
    (hit : ∀ r ∈ f,∃ l ∈ r,l.1 ∈ s) : (pack f).length ≤ s.card := by
  have count (p : CNF Nat) (t : Finset Nat) (sep : p.Pairwise Apart)
      (all : ∀ r ∈ p,∃ l ∈ r,l.1 ∈ t) : p.length ≤ t.card := by
    induction p generalizing t with
    | nil => simp
    | cons r rest ih =>
      obtain ⟨l,hl,live⟩ := all r List.mem_cons_self
      obtain ⟨apart,rem⟩ := List.pairwise_cons.mp sep
      have sub (u : Clause Nat) (hu : u ∈ rest) : ∃ m ∈ u,m.1 ∈ t.erase l.1 := by
        obtain ⟨m,hm,ok⟩ := all u (List.mem_cons_of_mem _ hu)
        exact ⟨m,hm,Finset.mem_erase.mpr ⟨(apart u hu l hl m hm).symm,ok⟩⟩
      have bound := ih (t.erase l.1) rem sub
      have card := Finset.card_erase_add_one live
      simp only [List.length_cons]
      omega
  exact count (pack f) s (pack_pairwise f) (fun r hr => hit r (pack_subset f hr))

theorem cover_length_le {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) :
    (cover f).length ≤ 3*(pack f).length := by
  have vars := CNF.length_vars_le_mul_length (fun r hr => wide r (pack_subset f hr))
  have d : (pack f).distinctVars.length ≤ (pack f).vars.length := by
    rw [CNF.length_distinctVars]
    exact List.toFinset_card_le _
  exact d.trans (by simpa [Nat.mul_comm] using vars)

theorem cover_of_small_transversal {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3)
    (s : Finset Nat) (hit : ∀ r ∈ f,∃ l ∈ r,l.1 ∈ s) :
    (cover f).length ≤ 3*s.card :=
  (cover_length_le wide).trans (Nat.mul_le_mul_left 3 (pack_card_le s hit))

private abbrev C := encCNF
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev K := encList N

theorem push_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => push p.1 p.2) (encPair C R) C := by
  let I := encPair C R
  let data := fst I L
  have known := (CNF.computableInPolyTime_distinctVars N).comp data.fst'
  have item : ComputableInPolyTime (fun x : (CNF Nat × Clause Nat) × Literal Nat =>
      x.1.1.distinctVars.contains x.2.1) (encPair I L) encBool :=
    contains known (snd I L).fst'
  have hit := anyWithInput (encA := L)
    (test := fun (p : CNF Nat × Clause Nat) (l : Literal Nat) => p.1.distinctVars.contains l.1) (snd C R) item
  exact hit.ite (fst C R) (cons' (snd C R) (fst C R))

theorem pack_poly : ComputableInPolyTime pack C C := by
  have same (p : CNF Nat) : (C p.reverse).length = (C p).length := by
    change (encList R p.reverse).length = (encList R p).length
    simp [length_encList,List.map_reverse]
  exact (foldl_spec (encA := R) (encL := encList R) (step := push) id' (const []) push_poly
    (fun (_f : CNF Nat) seen p => p.reverse.Sublist seen)
    (fun _ => List.Sublist.refl []) (fun _ seen p r _ hp => push_sublist seen p hp r)
    PolyBounded.self (fun _ _ p pref hp => by
      rw [← same]
      exact length_encList_sublist R (hp.trans pref.sublist))).1

theorem cover_poly : ComputableInPolyTime cover C K :=
  (CNF.computableInPolyTime_distinctVars N).comp pack_poly

end CanonicalResidual.FourCube.PackedCover
