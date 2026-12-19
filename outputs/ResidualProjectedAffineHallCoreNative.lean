import ResidualProjectedAffineHallCore
import ResidualSemanticSupportChoiceMatchingNative

namespace CanonicalResidual.CNFPinHall.AffineHallCore

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport

set_option maxHeartbeats 3800000

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encBool
private abbrev X := encOption N
private abbrev ChoiceCode := encPair encUnary L
private abbrev Menu := encList ChoiceCode
private abbrev Menus := encList Menu
private abbrev Input := encPair C Ns

theorem names_poly : ComputableInPolyTime names R Ns := map (fst N B)

theorem choices_poly : ComputableInPolyTime (fun p : Clause Nat × Option Nat => choices p.1 p.2)
    (encPair R X) Menu := by
  let P := encPair R X
  let x := snd P N
  let keep := bool_not.comp (beq ((optionSome N).comp x) (fst P N).snd')
  let filtered := filterWithInput (test := fun (p : Clause Nat × Option Nat) v => !(some v == p.2))
    (names_poly.comp (fst R X)) keep
  let pack : ComputableInPolyTime (fun v : Nat => ((0,v,false) : ChoiceMatching.Choice)) N ChoiceCode :=
    (const 0).prod (id'.prod (const false))
  exact (map pack).comp filtered

theorem canMatch_poly : ComputableInPolyTime canMatch (encPair C X) B := by
  let P := encPair C X
  have rows : ComputableInPolyTime matchRows P Menus :=
    mapWithInput (f := fun (p : CNF Nat × Option Nat) c => choices c p.2)
      (fst C X) (choices_poly.comp ((snd P R).prod (fst P R).snd'))
  exact ChoiceMatching.decideMatch_poly.comp rows

def allNames (f : CNF Nat) : List Nat := (f.flatMap names).dedup

def marked (f : CNF Nat) : List Nat := (allNames f).filter (unavoidable f)

def retain (p : CNF Nat × List Nat) : CNF Nat := p.1.filter fun c => (names c).all p.2.contains

def discard (p : CNF Nat × List Nat) : CNF Nat := p.1.filter fun c => !(names c).all p.2.contains

private theorem marked_exact {f : CNF Nat} {c : Clause Nat} (live : c ∈ f) {v : Nat} (hv : v ∈ names c) :
    (marked f).contains v = unavoidable f v := by
  have seen : v ∈ allNames f := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨c,live,hv⟩)
  apply Bool.eq_iff_iff.mpr
  simp [marked,seen]

theorem retain_eq_core (f : CNF Nat) : retain (f,marked f) = core f := by
  unfold retain core
  apply List.filter_congr
  intro c hc
  apply Bool.eq_iff_iff.mpr
  simp only [keep,List.all_eq_true]
  exact ⟨fun good v hv => (marked_exact hc hv).symm ▸ good v hv,
    fun good v hv => marked_exact hc hv ▸ good v hv⟩

theorem collect_poly : ComputableInPolyTime (fun f : CNF Nat => f.flatMap names) C Ns :=
  flatMapWithInput (f := fun (_ : CNF Nat) c => names c) id' (names_poly.comp (snd C R))

theorem marked_poly : ComputableInPolyTime marked C Ns := by
  have all : ComputableInPolyTime allNames C Ns := (AutarkyProfile.dedup_poly N).comp collect_poly
  let f := fst C N
  let v := snd C N
  let test := bool_not.comp (canMatch_poly.comp (f.prod ((optionSome N).comp v)))
  exact filterWithInput (test := fun f v => unavoidable f v) all test

private theorem retained_poly : ComputableInPolyTime (fun p : (CNF Nat × List Nat) × Clause Nat =>
    (names p.2).all p.1.2.contains) (encPair Input R) B := by
  let namesIn := names_poly.comp (snd Input R)
  exact allWithInput (test := fun (p : (CNF Nat × List Nat) × Clause Nat) v => p.1.2.contains v)
    namesIn (contains ((fst (encPair Input R) N).fst'.snd') (snd (encPair Input R) N))

theorem retain_poly : ComputableInPolyTime retain Input C :=
  filterWithInput (test := fun (p : CNF Nat × List Nat) c => (names c).all p.2.contains) (fst C Ns) retained_poly

private theorem discard_poly : ComputableInPolyTime discard Input C :=
  filterWithInput (test := fun (p : CNF Nat × List Nat) c => !(names c).all p.2.contains) (fst C Ns)
    (bool_not.comp retained_poly)

theorem core_poly : ComputableInPolyTime core C C :=
  (retain_poly.comp (id'.prod marked_poly)).of_enc_eq (fun f => congrArg C (retain_eq_core f).symm)

def reserved (p : CNF Nat × List Nat) : CNF Nat := p.1 ++ p.2.dedup.map (fun v => [(v,true)])

def extractWith (p : (CNF Nat × List Nat) × List Nat) : Option (CNF Nat) :=
  let check := reserved (discard (p.1.1,p.2),p.1.2 ++ p.2)
  if canMatch (check,none) then some (retain (p.1.1,p.2)) else none

def extract (p : CNF Nat × List Nat) : Option (CNF Nat) :=
  if canMatch (p.1,none) then extractWith (p,marked p.1) else none

private theorem reserved_poly : ComputableInPolyTime reserved Input C := by
  have one : ComputableInPolyTime (fun v : Nat => ([(v,true)] : Clause Nat)) N R :=
    cons' (id'.prod (const true)) (const [])
  let rows := (map one).comp ((AutarkyProfile.dedup_poly N).comp (snd C Ns))
  exact listAppend' (fst C Ns) rows

theorem extract_poly : ComputableInPolyTime extract Input (encOption C) := by
  let admits := canMatch_poly.comp ((fst C Ns).prod (const none))
  let ctx := fst Input Ns
  let selected := snd Input Ns
  let rows := ctx.fst'.prod selected
  let preserve := listAppend' ctx.snd' selected
  let check := reserved_poly.comp ((discard_poly.comp rows).prod preserve)
  let allowed := canMatch_poly.comp (check.prod (const none))
  let returns := (optionSome C).comp (retain_poly.comp rows)
  have later : ComputableInPolyTime extractWith (encPair Input Ns) (encOption C) :=
    allowed.ite returns (const none)
  exact admits.ite (later.comp (id'.prod (marked_poly.comp (fst C Ns)))) (const none)

private theorem assign_reserved {p : CNF Nat × List Nat} (matched : Matching (reserved p) none) (a : Nat → Bool) :
    ∃ b, p.1.eval b = true ∧ ∀ v ∈ p.2, b v = a v := by
  obtain ⟨pick,inj,live⟩ := matched
  let right : CNF Nat := p.2.dedup.map (fun v => [(v,true)])
  obtain ⟨b,same,holds⟩ := assign_picks inj (fun i => (live i).1) (fun i => i.val < p.1.length) a
  refine ⟨b,(CNF.eval_eq_true_iff ..).mpr (fun c hc => ?_),?_⟩
  · obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hc
    let i : Index (reserved p) := ⟨k,hk.trans_le (by simp [reserved])⟩
    have value := holds i hk
    have eq : (reserved p)[i.val] = p.1[k] := (List.getElem_append_left' hk right).symm
    simpa only [eq] using value
  · intro v hv
    apply same v
    intro i eq bound
    have seen : [(v,true)] ∈ right := List.mem_map_of_mem (List.mem_dedup.mpr hv)
    obtain ⟨k,hk,row⟩ := List.getElem_of_mem seen
    let j : Index (reserved p) := ⟨k + p.1.length,by
      simpa [reserved,right,Nat.add_comm] using Nat.add_lt_add_right hk p.1.length⟩
    have position : (reserved p)[j.val] = [(v,true)] := (List.getElem_append_right' p.1 hk).symm.trans row
    have key : pick j = v := by simpa [position,names] using (live j).1
    have identical : i = j := inj (eq.trans key.symm)
    change i.val < p.1.length at bound
    rw [identical] at bound
    change k + p.1.length < p.1.length at bound
    omega

private theorem extract_data {p : CNF Nat × List Nat} {r : CNF Nat} (found : extract p = some r) :
    retain (p.1,marked p.1) = r ∧
      Matching (reserved (discard (p.1,marked p.1),p.2 ++ marked p.1)) none := by
  let check := reserved (discard (p.1,marked p.1),p.2 ++ marked p.1)
  cases first : canMatch (p.1,none) with
  | false => simp [extract,first] at found
  | true =>
    cases allowed : canMatch (check,none) with
    | false => simp [extract,first,extractWith,check,allowed] at found
    | true =>
      have eq : retain (p.1,marked p.1) = r := by simpa [extract,first,extractWith,check,allowed] using found
      exact ⟨eq,(canMatch_exact _ _).mp allowed⟩

theorem extract_sublist {p : CNF Nat × List Nat} {r : CNF Nat} (found : extract p = some r) :
    r.Sublist p.1 := by
  rw [← (extract_data found).1]
  exact List.filter_sublist

/-- A model of the retained rows extends to the original rows at a fixed interface. -/
theorem extract_extend {p : CNF Nat × List Nat} {r : CNF Nat} (found : extract p = some r)
    {a : Nat → Bool} (holds : r.eval a = true) : ∃ b, p.1.eval b = true ∧ ∀ v ∈ p.2, b v = a v := by
  obtain ⟨eq,matched⟩ := extract_data found
  obtain ⟨b,restored,same⟩ := assign_reserved matched a
  refine ⟨b,(CNF.eval_eq_true_iff ..).mpr (fun c hc => ?_),fun v hv => same v (List.mem_append_left _ hv)⟩
  cases kept : (names c).all (marked p.1).contains with
  | false => exact (CNF.eval_eq_true_iff ..).mp restored c (List.mem_filter.mpr ⟨hc,by simp [kept]⟩)
  | true =>
    have inR : c ∈ r := eq ▸ List.mem_filter.mpr ⟨hc,kept⟩
    have agreement (v : Nat) (hv : v ∈ names c) := same v (List.mem_append_right _
      (List.contains_iff_mem.mp (List.all_eq_true.mp kept v hv)))
    exact (eval_eq_of_names agreement).mpr ((CNF.eval_eq_true_iff ..).mp holds c inR)

theorem extract_context_exact {p : CNF Nat × List Nat} {r g : CNF Nat} (found : extract p = some r)
    (visible : ∀ c ∈ g, ∀ v ∈ names c, v ∈ p.2) : (r ++ g).Satisfiable ↔ (p.1 ++ g).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp (CNF.eval_append a r g ▸ model)
    obtain ⟨b,adapted,agrees⟩ := extract_extend found first
    refine ⟨b,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨adapted,(CNF.eval_eq_true_iff ..).mpr (fun c hc =>
      (eval_eq_of_names (fun v hv => agrees v (visible c hc v hv))).mpr ((CNF.eval_eq_true_iff ..).mp rest c hc))⟩
  · rintro ⟨a,model⟩
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp (CNF.eval_append a p.1 g ▸ model)
    refine ⟨a,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun c hc =>
      (CNF.eval_eq_true_iff ..).mp first c ((extract_sublist found).subset hc)),rest⟩

#print axioms canMatch_poly
#print axioms core_poly
#print axioms extract_poly
#print axioms extract_extend
#print axioms extract_context_exact

end CanonicalResidual.CNFPinHall.AffineHallCore
