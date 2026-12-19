import ResidualColourNeighbourhoodBoundaryNAEAffineGuideExchange

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board)
open PhaseJoin.AffineClauseLearning (pin pin_exact)
open AffineSubsumption (mix_literals unequal_exact)

set_option maxRecDepth 22200
set_option maxHeartbeats 5900000

def remaining (s : Board) : Formula := (AffineSubsumption.trim s).2

def child (s : Board) (f : Formula) (l : Lit) : Board := (pin l :: s.1,f)

def feasiblePin (base : System) (l : Lit) : Bool :=
  XORSAT.solve (pin l :: base)

def samePin (base : System) (l m : Lit) : Bool :=
  PhaseJoin.AffineWidthTwo.implies (base,AffineSubsumption.equal l m)

def representatives (base : System) (r : Row) : Row :=
  ((r.take 3).filter (feasiblePin base)).eraseDupsBy (samePin base)

theorem same_pin_exact (base : System) (l m : Lit) :
    samePin base l m = true ↔ ∀ a, base.Holds a → l.eval a = m.eval a := by
  simp only [samePin,PhaseJoin.AffineWidthTwo.implies_exact,AffineSubsumption.equal_exact]

theorem representatives_sublist (base : System) (r : Row) :
    (representatives base r).Sublist (r.take 3) :=
  (List.eraseDupsBy_sublist _).trans List.filter_sublist

theorem representative_exists {base : System} {r : Row} {l : Lit}
    (listed : l ∈ r.take 3) (live : feasiblePin base l = true) :
    ∃ m ∈ representatives base r, ∀ a, base.Holds a → l.eval a = m.eval a := by
  obtain ⟨m,inRep,eq⟩ := List.exists_mem_eraseDupsBy (r := samePin base) (List.mem_filter.mpr ⟨listed,live⟩)
  refine ⟨m,inRep,?_⟩
  rcases eq with rfl | eqv
  · exact fun _ _ => rfl
  · exact (same_pin_exact ..).mp eqv

def check : Nat → Board → Bool
  | 0, s => reported s
  | k+1, s =>
    if XORSAT.solve s.1 then
      match remaining s with
      | [] => true
      | r :: rows => (representatives s.1 r).any (fun l => check k (child s (r::rows) l))
    else false

def Guides (k : Nat) (s : Board) : Prop :=
  ∃ es : System, es.length ≤ k ∧ Covers (es ++ s.1) s.2

def Charted (s : Board) : Prop := chart s.2 ⊆ s.1

private theorem remaining_subset (s : Board) : remaining s ⊆ s.2 :=
  (AffineSubsumption.trim_raw_sublist s).subset

theorem covers_remaining (s : Board) (es : System) :
    Covers (es ++ s.1) (remaining s) ↔ Covers (es ++ s.1) s.2 := by
  constructor
  · rintro ⟨live,each⟩
    refine ⟨live,fun a model => ?_⟩
    have base := ((append_holds ..).mp model).2
    have trimmed : FourBoundary.Affine.Joint.Holds (AffineSubsumption.trim s) a := ⟨base,each a model⟩
    exact ((AffineSubsumption.trim_exact s a).mp trimmed).2
  · rintro ⟨live,each⟩
    exact ⟨live,fun a model => (models_iff ..).mpr
      (fun r used => (models_iff ..).mp (each a model) r (remaining_subset s used))⟩

private theorem row_in_base {s : Board} {r : Row} (incl : Charted s) (used : r ∈ s.2)
    {a : Assignment} (base : s.1.Holds a) : (rowEquation r).Holds a :=
  base _ (incl (List.mem_map_of_mem used))

private theorem bad_witness {s : Board} {r : Row} (used : r ∈ remaining s) :
    ∃ a, s.1.Holds a ∧ ¬ Mix a r := by
  classical
  obtain ⟨raw,kept⟩ := List.mem_filter.mp (show r ∈ s.2.filter
    (fun r => !AffineSubsumption.discharged s.1 (AffineSubsumption.report s) r) from used)
  by_contra! all
  have entailed := (AffineSubsumption.discharged_exact s raw).mpr all
  simp [entailed] at kept

theorem anchor_exchange {s : Board} {r : Row} (incl : Charted s) (listed : r ∈ remaining s)
    (short : r.length ≤ 3) {es : System} (cover : Covers (es ++ s.1) s.2) :
    ∃ l ∈ r.take 3, ∃ other : System, other.length < es.length ∧
      Covers (other ++ (child s (remaining s) l).1) (remaining s) := by
  have raw := remaining_subset s listed
  obtain ⟨bad,baseBad,notMixed⟩ := bad_witness listed
  obtain ⟨good,valid⟩ := cover.1
  have rowModel (a : Assignment) (h : (es ++ s.1 : System).Holds a) : Mix a r :=
    (models_iff ..).mp (cover.2 a h) r raw
  rcases r with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · have mixed := rowModel good valid
    simp [Mix,Clause.eval_nil] at mixed
  · obtain ⟨⟨l,hl,on⟩,⟨m,hm,off⟩⟩ := (mix_literals ..).mp (rowModel good valid)
    have same := (List.mem_singleton.mp hl).trans (List.mem_singleton.mp hm).symm
    rw [← same,on] at off
    contradiction
  · exact (notMixed ((binary_chart ..).mp (row_in_base incl raw baseBad))).elim
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
    subst tail
    have badBits := bad_ternary bad u v w (row_in_base incl raw baseBad) notMixed
    have parityFor (a : Assignment) (h : (es ++ s.1 : System).Holds a) :
        u.eval a + v.eval a + w.eval a = false :=
      (ternary_chart ..).mp (row_in_base incl raw ((append_holds ..).mp h).2)
    have exchange (l : Lit) (inside : l ∈ ([u,v,w] : Row).take 3)
        (off : l.eval bad = false)
        (forced : ∀ a, (es ++ s.1 : System).Holds a → l.eval a = true) :
        ∃ l ∈ ([u,v,w] : Row).take 3, ∃ other : System, other.length < es.length ∧
          Covers (other ++ (child s (remaining s) l).1) (remaining s) := by
      obtain ⟨e,used,same⟩ := forced_exchange s.1 es (pin l) cover.1
        (fun a hb he => (pin_exact ..).mpr (forced a ((append_holds ..).mpr ⟨he,hb⟩)))
        ⟨bad,baseBad,fun pinBad => by
          have on := (pin_exact ..).mp pinBad
          rw [off] at on
          contradiction⟩
      have equiv (a : Assignment) : (es ++ s.1 : System).Holds a ↔
          (withoutEq es e ++ (child s (remaining s) l).1 : System).Holds a := by
        rw [append_holds,append_holds]
        change es.Holds a ∧ s.1.Holds a ↔ (withoutEq es e).Holds a ∧ AffineSystem.Holds (pin l :: s.1) a
        rw [cons_holds]
        constructor
        · rintro ⟨all,base⟩
          obtain ⟨pinA,others⟩ := (same a base).mp all
          exact ⟨others,pinA,base⟩
        · rintro ⟨others,pinA,base⟩
          exact ⟨(same a base).mpr ⟨pinA,others⟩,base⟩
      refine ⟨l,inside,withoutEq es e,withoutEq_shorter used,?_⟩
      refine ⟨⟨good,(equiv good).mp valid⟩,fun a model => ?_⟩
      exact (models_iff ..).mpr (fun q seen => (models_iff ..).mp
        (cover.2 a ((equiv a).mpr model)) q (remaining_subset s seen))
    rcases AffineSubsumption.triangle_entails (es ++ s.1) u v w rowModel with uv | uw | vw
    · apply exchange w (by simp) badBits.2.2
      intro a yes
      exact (mix_from_sum _ _ _ (parityFor a yes)).mp ((unequal_exact ..).mp (uv a yes))
    · apply exchange v (by simp) badBits.2.1
      intro a yes
      have parity : u.eval a + w.eval a + v.eval a = false := by rw [← parityFor a yes]; abel
      exact (mix_from_sum _ _ _ parity).mp ((unequal_exact ..).mp (uw a yes))
    · apply exchange u (by simp) badBits.1
      intro a yes
      have parity : v.eval a + w.eval a + u.eval a = false := by rw [← parityFor a yes]; abel
      exact (mix_from_sum _ _ _ parity).mp ((unequal_exact ..).mp (vw a yes))

theorem check_sound (k : Nat) (s : Board) (pass : check k s = true) : Guides k s := by
  induction k generalizing s with
  | zero => exact ⟨[],le_rfl,(reported_exact s).mp pass⟩
  | succ k ih =>
    by_cases base : XORSAT.solve s.1 = true
    · cases r : remaining s with
      | nil =>
        have complete : reported s = true := by simp [reported,remaining] at r ⊢; simp [base,r]
        exact ⟨[],Nat.zero_le _,(reported_exact s).mp complete⟩
      | cons first rest =>
        have found : (representatives s.1 first).any (fun l => check k (child s (first::rest) l)) = true := by
          simpa [check,base,r] using pass
        obtain ⟨l,_,yes⟩ := List.any_eq_true.mp found
        obtain ⟨es,small,complete⟩ := ih _ yes
        have isRem : Covers ((es ++ [pin l]) ++ s.1) (remaining s) := by
          simpa [r,child,List.append_assoc] using complete
        exact ⟨es ++ [pin l],by simp; omega,(covers_remaining s _).mp isRem⟩
    · simp [check,base] at pass

theorem check_complete (k : Nat) (s : Board) (incl : Charted s)
    (small : ∀ r ∈ s.2,r.length ≤ 3) (has : Guides k s) : check k s = true := by
  induction k generalizing s with
  | zero =>
    obtain ⟨es,zero,complete⟩ := has
    obtain rfl := List.length_eq_zero_iff.mp (by omega : es.length = 0)
    exact (reported_exact s).mpr complete
  | succ k ih =>
    obtain ⟨es,bound,complete⟩ := has
    obtain ⟨a,model⟩ := complete.1
    have base : XORSAT.solve s.1 = true :=
      (XORSAT.solve_eq_true_iff _).mpr ⟨a,((append_holds ..).mp model).2⟩
    cases left : remaining s with
    | nil => simp [check,base,left]
    | cons r rest =>
      have source : r ∈ remaining s := by rw [left]; exact List.mem_cons_self
      obtain ⟨l,listed,other,less,cert⟩ :=
        anchor_exchange incl source (small r (remaining_subset s source)) complete
      have viable : feasiblePin s.1 l = true := by
        obtain ⟨b,live⟩ := cert.1
        exact (XORSAT.solve_eq_true_iff _).mpr ⟨b,((append_holds ..).mp live).2⟩
      obtain ⟨m,representative,eq⟩ := representative_exists listed viable
      have equalChild (b : Assignment) :
          ((child s (remaining s) l).1).Holds b ↔ ((child s (remaining s) m).1).Holds b := by
        change AffineSystem.Holds (pin l :: s.1) b ↔ AffineSystem.Holds (pin m :: s.1) b
        rw [cons_holds,cons_holds,pin_exact,pin_exact]
        exact ⟨fun ⟨on,h⟩ => ⟨(eq b h).symm.trans on,h⟩,fun ⟨on,h⟩ => ⟨(eq b h).trans on,h⟩⟩
      have equalAll (b : Assignment) :
          (other ++ (child s (remaining s) l).1 : System).Holds b ↔
            (other ++ (child s (remaining s) m).1 : System).Holds b := by
        rw [append_holds,append_holds,equalChild]
      have certM : Covers (other ++ (child s (remaining s) m).1) (remaining s) := by
        obtain ⟨⟨b,live⟩,each⟩ := cert
        exact ⟨⟨b,(equalAll b).mp live⟩,fun c h => each c ((equalAll c).mpr h)⟩
      let next := child s (r::rest) m
      have inherited : Charted next := by
        intro e used
        obtain ⟨row,raw,rfl⟩ := List.mem_map.mp used
        exact List.mem_cons_of_mem _ (incl (List.mem_map_of_mem
          (remaining_subset s (by simpa [next,child,left] using raw))))
      have width : ∀ row ∈ next.2,row.length ≤ 3 := fun row raw =>
        small row (remaining_subset s (by simpa [next,child,left] using raw))
      have nextHas : Guides k next := ⟨other,by omega,by simpa [next,child,left] using certM⟩
      have yes : check k next = true := ih next inherited width nextHas
      simpa [check,base,left] using (List.any_eq_true.mpr ⟨m,representative,yes⟩ :
        (representatives s.1 r).any (fun l => check k (child s (r::rest) l)) = true)

def accepts (k : Nat) (f : Formula) : Bool := check k (chart f,f)

theorem accepts_exact (k : Nat) (f : Formula) (short : ∀ r ∈ f,r.length ≤ 3) :
    accepts k f = true ↔ Guides k (chart f,f) :=
  ⟨check_sound k _,check_complete k _ (fun _ h => h) short⟩

theorem accepts_sat (k : Nat) (f : Formula) (pass : accepts k f = true) :
    f.NAESatisfiable := by
  obtain ⟨_,_,⟨a,model⟩,all⟩ := check_sound k (chart f,f) pass
  exact ⟨a,all a model⟩

/-- Potential visits count every child of the first unresolved row, including
    children skipped by short circuiting or affine inconsistency. -/
def visits : Nat → Board → Nat
  | 0, _ => 1
  | k+1, s =>
    match remaining s with
    | [] => 1
    | r :: rs => 1 + ((representatives s.1 r).map (fun l => visits k (child s (r::rs) l))).sum

theorem visits_bound (k : Nat) (s : Board) : 2 * visits k s + 1 ≤ 3^(k+1) := by
  induction k generalizing s with
  | zero => simp [visits]
  | succ k ih =>
    have enough : 1 ≤ 3^(k+1) := Nat.one_le_pow _ _ (by decide)
    cases seen : remaining s with
    | nil =>
      rw [visits,seen,Nat.pow_succ]
      change 3 ≤ 3^(k+1) * 3
      omega
    | cons r rs =>
      have count : (representatives s.1 r).length ≤ 3 :=
        (representatives_sublist s.1 r).length_le.trans (List.length_take_le ..)
      rw [Nat.pow_succ,visits,seen]
      change 2 * (1 + ((representatives s.1 r).map (fun l => visits k (child s (r::rs) l))).sum) + 1 ≤ _
      generalize representatives s.1 r = offered at count ⊢
      rcases offered with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩
      · simp only [List.map_nil,List.sum_nil]
        omega
      · have first := ih (child s (r::rs) a)
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      · have first := ih (child s (r::rs) a)
        have next := ih (child s (r::rs) b)
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      · have first := ih (child s (r::rs) a)
        have next := ih (child s (r::rs) b)
        have third := ih (child s (r::rs) c)
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      · simp only [List.length_cons] at count
        omega

#print axioms representative_exists
#print axioms anchor_exchange
#print axioms check_sound
#print axioms check_complete
#print axioms accepts_exact
#print axioms visits_bound

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch
