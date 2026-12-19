import ResidualCNFPinHallCriticalCofactor
import ResidualUniqueAutarky

/-! A fixed protected scope shares the projected clause dictionary across its sign queries. -/
namespace CanonicalResidual.CNFPinHall.CofactorKeys

open Cslib.Logic.PL
open BoundaryStates (Fits)

abbrev Gate := Clause Nat × Clause Nat
abbrev Book := CNF Nat × List Gate
abbrev Key := List Nat

def splitRow (p : List Nat × Clause Nat) : Gate :=
  (p.2.filter fun l => p.1.contains l.1,p.2.filter fun l => !p.1.contains l.1)

def prepareBook (p : Ready) : Book :=
  let split := p.2.map fun r => splitRow (p.1,r)
  ((split.map Prod.snd).dedup,split)

def liveBody (p : (List Gate × Clause Nat) × Clause Nat) : Bool :=
  p.1.1.any fun g => g.2 == p.2 && !(g.1.any p.1.2.contains)

def signature (q : Book × Clause Nat) : Key :=
  (q.1.1.zipIdx.filter fun row => liveBody ((q.1.2,q.2),row.1)).map Prod.snd

def decode (p : CNF Nat × Key) : CNF Nat := retain p

def permits (q : List Nat × Clause Nat) : Bool :=
  within q && (q.1.all fun x => (q.2.map Prod.fst).contains x) && decide (q.2.map Prod.fst).Nodup

theorem permits_exact (q : List Nat × Clause Nat) :
    permits q = true ↔ within q = true ∧
      (∀ v ∈ q.1, ∃ b : Bool, (v,b) ∈ q.2) ∧ (q.2.map Prod.fst).Nodup := by
  simp only [permits,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,List.mem_map,
    decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨allowed,complete,unique⟩
    refine ⟨allowed,?_,unique⟩
    intro v hv
    obtain ⟨⟨w,b⟩,seen,eq⟩ := complete v hv
    change w = v at eq
    exact ⟨b,eq ▸ seen⟩
  · rintro ⟨allowed,complete,unique⟩
    exact ⟨allowed,fun v hv => by
      obtain ⟨b,seen⟩ := complete v hv
      exact ⟨(v,b),seen,rfl⟩,unique⟩

private theorem selected_iff (b : Book) (pins body : Clause Nat) :
    body ∈ decode (b.1,signature (b,pins)) ↔ body ∈ b.1 ∧ liveBody ((b.2,pins),body) = true := by
  constructor
  · intro found
    obtain ⟨⟨c,i⟩,both,rfl⟩ := List.mem_map.mp found
    obtain ⟨hi,marked⟩ := List.mem_filter.mp both
    obtain ⟨⟨d,j⟩,picked,same⟩ :=
      List.mem_map.mp (List.contains_iff_mem.mp marked)
    obtain ⟨hj,live⟩ := List.mem_filter.mp picked
    change j = i at same
    subst j
    have left := List.mem_zipIdx_iff_getElem?.mp hi
    have right := List.mem_zipIdx_iff_getElem?.mp hj
    have equal : c = d := Option.some.inj (left.symm.trans right)
    subst d
    exact ⟨List.mem_of_getElem? left,live⟩
  · rintro ⟨mem,live⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    have indexed : (b.1[i],i) ∈ b.1.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem _)
    have belongs : i ∈ signature (b,pins) := List.mem_map.mpr
      ⟨(b.1[i],i),List.mem_filter.mpr ⟨indexed,live⟩,rfl⟩
    exact List.mem_map.mpr ⟨(b.1[i],i),
      List.mem_filter.mpr ⟨indexed,List.contains_iff_mem.mpr belongs⟩,rfl⟩

theorem mem_decoded (s : Ready) (pins row : Clause Nat) :
    row ∈ decode ((prepareBook s).1,signature (prepareBook s,pins)) ↔
      ∃ c ∈ s.2, (splitRow (s.1,c)).2 = row ∧
        ((splitRow (s.1,c)).1.any pins.contains) = false := by
  rw [selected_iff]
  simp only [prepareBook,liveBody,List.any_map,List.any_eq_true,Function.comp_apply,
    Bool.and_eq_true, beq_iff_eq,Bool.not_eq_true']
  constructor
  · exact fun h => h.2
  · rintro ⟨c,hc,eq,noPin⟩
    refine ⟨?_,c,hc,eq,noPin⟩
    simp only [List.mem_dedup,List.mem_map]
    exact ⟨splitRow (s.1,c),⟨c,hc,rfl⟩,eq⟩

private theorem pin_match_iff {s : List Nat} {pins : Clause Nat} {a : Nat → Bool}
    (domain : ∀ v ∈ s, ∃ b : Bool, (v,b) ∈ pins) (fits : Fits a pins) (r : Clause Nat) :
    (splitRow (s,r)).1.any pins.contains = true ↔
      ∃ l ∈ r, l.1 ∈ s ∧ a l.1 = l.2 := by
  simp only [splitRow,List.any_eq_true,List.mem_filter,List.contains_iff_mem]
  constructor
  · rintro ⟨l,⟨seen,inside⟩,matched⟩
    exact ⟨l,seen,inside,fits l matched⟩
  · rintro ⟨⟨v,b⟩,seen,inside,same⟩
    obtain ⟨actual,assigned⟩ := domain v inside
    have w : actual = b := (fits (v,actual) assigned).symm.trans same
    exact ⟨(v,b),⟨seen,inside⟩,w ▸ assigned⟩

theorem decoded_eval (s : Ready) (pins : Clause Nat) (a : Nat → Bool)
    (domain : ∀ v ∈ s.1, ∃ b : Bool, (v,b) ∈ pins) (fits : Fits a pins) :
    (decode ((prepareBook s).1,signature (prepareBook s,pins))).eval a = s.2.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro all r hr
    by_cases matched : (splitRow (s.1,r)).1.any pins.contains = true
    · obtain ⟨l,seen,_,holds⟩ := (pin_match_iff domain fits r).mp matched
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,holds⟩
    · have stays := (mem_decoded s pins _).mpr ⟨r,hr,rfl,Bool.eq_false_iff.mpr matched⟩
      obtain ⟨l,seen,holds⟩ := (Clause.eval_eq_true_iff ..).mp (all _ stays)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp seen).1,holds⟩
  · intro all body hb
    obtain ⟨r,hr,rfl,noPin⟩ := (mem_decoded s pins body).mp hb
    obtain ⟨l,seen,holds⟩ := (Clause.eval_eq_true_iff ..).mp (all r hr)
    have outside : l.1 ∉ s.1 := by
      intro inside
      have matched := (pin_match_iff domain fits r).mpr ⟨l,seen,inside,holds⟩
      rw [noPin] at matched
      contradiction
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨l,List.mem_filter.mpr ⟨seen,by simpa using outside⟩,holds⟩

private theorem applyAssignList_outside (pins : Clause Nat) (a : Nat → Bool)
    {v : Nat} (outside : v ∉ pins.map Prod.fst) : CNF.applyAssignList pins a v = a v := by
  induction pins with
  | nil => rfl
  | cons l rest ih =>
    have different : v ≠ l.1 := fun eq => outside (eq ▸ by simp)
    have still : v ∉ rest.map Prod.fst := fun used => outside (by simp [used])
    rw [CNF.applyAssignList_cons,Function.update_of_ne different,ih still]

theorem decoded_sat (s : Ready) (pins : Clause Nat) (guard : permits (s.1,pins) = true) :
    (decode ((prepareBook s).1,signature (prepareBook s,pins))).Satisfiable ↔
      ∃ a, s.2.eval a = true ∧ Fits a pins := by
  obtain ⟨allowed,domain,unique⟩ := (permits_exact _).mp guard
  constructor
  · rintro ⟨a,model⟩
    let b := CNF.applyAssignList pins a
    have fits : Fits b pins := fun _ hl => CNF.applyAssignList_eq_of_nodup unique a hl
    have preserve : (decode ((prepareBook s).1,signature (prepareBook s,pins))).eval b =
        (decode ((prepareBook s).1,signature (prepareBook s,pins))).eval a := by
      apply CNF.eval_congr
      intro v hv
      obtain ⟨row,hr,sign,seen⟩ := CNF.mem_vars.mp hv
      obtain ⟨r,_,rfl,_⟩ := (mem_decoded s pins row).mp hr
      have off : v ∉ s.1 := by
        intro here
        have h := (List.mem_filter.mp seen).2
        rw [List.contains_iff_mem.mpr here] at h
        contradiction
      exact applyAssignList_outside pins a (fun h => by
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
        exact off (within_iff.mp allowed l hl))
    exact ⟨b,(decoded_eval s pins b domain fits).symm.trans (preserve.trans model),fits⟩
  · rintro ⟨a,sat,fits⟩
    exact ⟨a,(decoded_eval s pins a domain fits).trans sat⟩

theorem shared_signature_exact (s : Ready) (pins other : Clause Nat)
    (first : permits (s.1,pins) = true) (second : permits (s.1,other) = true)
    (same : signature (prepareBook s,pins) = signature (prepareBook s,other)) :
    (∃ a, s.2.eval a = true ∧ Fits a pins) ↔ (∃ a, s.2.eval a = true ∧ Fits a other) := by
  rw [← decoded_sat s pins first, ← decoded_sat s other second, same]

theorem decode_sat_of_subset (bodies : CNF Nat) {k l : Key} (sub : k ⊆ l)
    (model : (decode (bodies,l)).Satisfiable) : (decode (bodies,k)).Satisfiable := by
  obtain ⟨a,ha⟩ := model
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro row occurs
  obtain ⟨⟨r,i⟩,filtered,rfl⟩ := List.mem_map.mp occurs
  obtain ⟨indexed,keep⟩ := List.mem_filter.mp filtered
  have includeRow : r ∈ decode (bodies,l) :=
    List.mem_map.mpr ⟨(r,i),List.mem_filter.mpr ⟨indexed,List.contains_iff_mem.mpr
      (sub (List.contains_iff_mem.mp keep))⟩,rfl⟩
  exact (CNF.eval_eq_true_iff ..).mp ha r includeRow

theorem sat_of_signature_subset (s : Ready) (pins other : Clause Nat)
    (first : permits (s.1,pins) = true) (second : permits (s.1,other) = true)
    (sub : signature (prepareBook s,pins) ⊆ signature (prepareBook s,other))
    (model : ∃ a, s.2.eval a = true ∧ Fits a other) :
    ∃ a, s.2.eval a = true ∧ Fits a pins :=
  (decoded_sat s pins first).mp
    (decode_sat_of_subset _ sub ((decoded_sat s other second).mpr model))

#print axioms mem_decoded
#print axioms decoded_eval
#print axioms decoded_sat
#print axioms shared_signature_exact
#print axioms sat_of_signature_subset

end CanonicalResidual.CNFPinHall.CofactorKeys
