import OMAReductions.R_opg_antidirected_trees_in_digraphs_R1

/-
Adapted from Louis DeBiasio, Antidirected trees in digraphs,
https://github.com/louisdebiasio/erdos-sos/tree/main/Digraphs/lean/Digraph
The signed-state counting argument is also presented in the accompanying manuscript.
See also Riordan and Scott, A short proof of the Erdős–Sós Conjecture,
https://arxiv.org/abs/2609.15893.

MIT License

Copyright (c) 2026 Louis DeBiasio

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:
The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.
THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- FiniteCounting

namespace OMA.AntidirectedDensity

universe u v w

theorem nodup_map_injective {Domain : Type u} {Codomain : Type v}
    (mapping : Domain → Codomain)
    (injective : ∀ first second, mapping first = mapping second → first = second)
    (values : List Domain) (distinct : values.Nodup) : (values.map mapping).Nodup := by
  change (values.map mapping).Pairwise (fun first second => first ≠ second)
  rw [List.pairwise_map]
  exact distinct.imp (fun different same => different (injective _ _ same))
theorem nodup_length_le_of_subset {Item : Type u} (source target : List Item)
    (distinct : source.Nodup) (contained : ∀ item ∈ source, item ∈ target) :
    source.length ≤ target.length := by
  classical
  induction source generalizing target with
  | nil => simp
  | cons head tail inductionHypothesis =>
    have headPresent := contained head (by simp)
    have tailBound := inductionHypothesis (target.erase head) (List.nodup_cons.mp distinct).2
      (by
        intro item present
        apply (List.mem_erase_of_ne ?_).mpr (contained item (by simp [present]))
        intro same
        exact (List.nodup_cons.mp distinct).1 (same ▸ present))
    have erasedLength := List.length_erase_of_mem headPresent
    have targetPositive : 0 < target.length := List.length_pos_of_mem headPresent
    simp only [List.length_cons]
    omega
noncomputable def uniqueItems {Item : Type u} : List Item → List Item
  | [] => []
  | head :: tail => by
    classical
    exact if head ∈ uniqueItems tail then uniqueItems tail else head :: uniqueItems tail
theorem mem_uniqueItems {Item : Type u} (values : List Item) (item : Item) :
    item ∈ uniqueItems values ↔ item ∈ values := by
  classical
  induction values generalizing item with
  | nil => simp [uniqueItems]
  | cons head tail inductionHypothesis =>
    simp only [uniqueItems]
    split
    · rename_i repeated
      have headPresent := (inductionHypothesis head).mp repeated
      simp only [inductionHypothesis, List.mem_cons]
      constructor
      · exact Or.inr
      · intro present
        rcases present with same | present
        · exact same ▸ headPresent
        · exact present
    · simp [inductionHypothesis]
theorem uniqueItems_nodup {Item : Type u} (values : List Item) :
    (uniqueItems values).Nodup := by
  classical
  induction values with
  | nil => simp [uniqueItems]
  | cons head tail inductionHypothesis =>
    simp only [uniqueItems]
    split <;> simp_all [List.nodup_cons]

structure ListingFor {Item : Type u} (predicate : Item → Prop) where
  values : List Item
  distinct : values.Nodup
  membership : ∀ item, item ∈ values ↔ predicate item
def ListingFor.card {Item : Type u} {predicate : Item → Prop}
    (listing : ListingFor predicate) : Nat := listing.values.length
noncomputable def ListingFor.ofCover {Item : Type u} (candidates : List Item)
    (predicate : Item → Prop) (complete : ∀ item, predicate item → item ∈ candidates) :
    ListingFor predicate := by
  classical
  exact ⟨(uniqueItems candidates).filter (fun item => decide (predicate item)),
    (uniqueItems_nodup candidates).filter _, by
      intro item
      simp only [List.mem_filter, mem_uniqueItems, decide_eq_true_eq]
      exact ⟨fun present => present.2, fun supported => ⟨complete item supported, supported⟩⟩⟩
def ListingFor.attached {Item : Type u} {predicate : Item → Prop}
    (listing : ListingFor predicate) : List {item // predicate item} :=
  listing.values.attachWith predicate (fun item present => (listing.membership item).mp present)
theorem ListingFor.attached_complete {Item : Type u} {predicate : Item → Prop}
    (listing : ListingFor predicate) (item : {item // predicate item}) :
    item ∈ listing.attached := by
  simp only [ListingFor.attached, List.mem_attachWith, listing.membership]
  exact item.property
theorem ListingFor.attached_nodup {Item : Type u} {predicate : Item → Prop}
    (listing : ListingFor predicate) : listing.attached.Nodup := by
  apply List.Pairwise.of_map (S := fun first second => first ≠ second) Subtype.val
    (fun first second different same => different (congrArg Subtype.val same))
  simpa only [ListingFor.attached, List.attachWith_map_subtype_val, List.Nodup] using
    listing.distinct
theorem ListingFor.attached_length {Item : Type u} {predicate : Item → Prop}
    (listing : ListingFor predicate) : listing.attached.length = listing.card := by
  simp [ListingFor.attached, ListingFor.card]
theorem ListingFor.card_le_of_injection {Domain : Type u} {Codomain : Type v}
    {sourcePredicate : Domain → Prop} {targetPredicate : Codomain → Prop}
    (source : ListingFor sourcePredicate) (target : ListingFor targetPredicate)
    (mapping : {item // sourcePredicate item} → {item // targetPredicate item})
    (injective : ∀ first second, mapping first = mapping second → first = second) :
    source.card ≤ target.card := by
  have bound := nodup_length_le_of_subset (source.attached.map mapping) target.attached
    (nodup_map_injective mapping injective source.attached source.attached_nodup)
    (fun item _ => target.attached_complete item)
  simpa only [List.length_map, ListingFor.attached_length] using bound
theorem ListingFor.card_eq_of_iff {Item : Type u} {firstPredicate secondPredicate : Item → Prop}
    (first : ListingFor firstPredicate) (second : ListingFor secondPredicate)
    (equivalent : ∀ item, firstPredicate item ↔ secondPredicate item) : first.card = second.card := by
  apply Nat.le_antisymm
  · exact first.card_le_of_injection second (fun item => ⟨item.val, (equivalent item.val).mp item.property⟩)
      (fun _ _ same => Subtype.ext (congrArg (fun item : {item // secondPredicate item} => item.val) same))
  · exact second.card_le_of_injection first (fun item => ⟨item.val, (equivalent item.val).mpr item.property⟩)
      (fun _ _ same => Subtype.ext (congrArg (fun item : {item // firstPredicate item} => item.val) same))
theorem ListingFor.card_eq_of_bijection {Domain : Type u} {Codomain : Type v}
    {sourcePredicate : Domain → Prop} {targetPredicate : Codomain → Prop}
    (source : ListingFor sourcePredicate) (target : ListingFor targetPredicate)
    (mapping : {item // sourcePredicate item} → {item // targetPredicate item})
    (injective : ∀ first second, mapping first = mapping second → first = second)
    (surjective : ∀ item, ∃ preimage, mapping preimage = item) :
    source.card = target.card := by
  classical
  apply Nat.le_antisymm (source.card_le_of_injection target mapping injective)
  let reverse := fun item => Classical.choose (surjective item)
  have reverseSpec : ∀ item, mapping (reverse item) = item :=
    fun item => Classical.choose_spec (surjective item)
  apply target.card_le_of_injection source reverse
  intro first second same
  have mapped := congrArg mapping same
  simpa only [reverseSpec] using mapped
noncomputable def ListingFor.restrict {Item : Type u} {base : Item → Prop}
    (listing : ListingFor base) (predicate : Item → Prop) :
    ListingFor (fun item => base item ∧ predicate item) := by
  classical
  exact ⟨listing.values.filter (fun item => decide (predicate item)),
    listing.distinct.filter _, by
      intro item
      simp only [List.mem_filter, listing.membership, decide_eq_true_eq]⟩
theorem filter_length_split {Item : Type u} (values : List Item)
    (first joint : Item → Prop) [DecidablePred first] [DecidablePred joint]
    (included : ∀ item ∈ values, joint item → first item) :
    (values.filter (fun item => decide (first item))).length =
      (values.filter (fun item => decide (first item ∧ ¬ joint item))).length +
      (values.filter (fun item => decide (joint item))).length := by
  induction values with
  | nil => simp
  | cons head tail inductionHypothesis =>
    have tailIncluded : ∀ item ∈ tail, joint item → first item :=
      fun item present => included item (by simp [present])
    have tailEquality := inductionHypothesis tailIncluded
    have headIncluded := included head (by simp)
    by_cases firstHead : first head <;> by_cases jointHead : joint head <;>
      simp_all [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
theorem ListingFor.restrict_card_split {Item : Type u} {base : Item → Prop}
    (listing : ListingFor base) (first joint : Item → Prop)
    (included : ∀ item, base item → joint item → first item) :
    (listing.restrict first).card =
      (listing.restrict (fun item => first item ∧ ¬ joint item)).card +
      (listing.restrict joint).card := by
  classical
  simpa [ListingFor.restrict, ListingFor.card] using filter_length_split listing.values first joint
    (fun item present => included item ((listing.membership item).mp present))
theorem ListingFor.restrict_card_complement {Item : Type u} {base : Item → Prop}
    (listing : ListingFor base) (predicate : Item → Prop) :
    (listing.restrict (fun item => ¬ predicate item)).card +
      (listing.restrict predicate).card = listing.card := by
  classical
  have split := filter_length_split listing.values (fun _ => True) predicate (by simp)
  have allValues : listing.values.filter (fun _ => true) = listing.values :=
    List.filter_eq_self.mpr (by simp)
  simpa [ListingFor.restrict, ListingFor.card, allValues] using split.symm
theorem ListingFor.card_le_add_of_injection
    {Domain : Type u} {Left : Type v} {Right : Type w}
    {sourcePredicate : Domain → Prop} {leftPredicate : Left → Prop} {rightPredicate : Right → Prop}
    (source : ListingFor sourcePredicate) (left : ListingFor leftPredicate)
    (right : ListingFor rightPredicate)
    (mapping : {item // sourcePredicate item} →
      Sum {item // leftPredicate item} {item // rightPredicate item})
    (injective : ∀ first second, mapping first = mapping second → first = second) :
    source.card ≤ left.card + right.card := by
  let target := left.attached.map (Sum.inl : _ → Sum _ {item // rightPredicate item}) ++
    right.attached.map (Sum.inr : _ → Sum {item // leftPredicate item} _)
  have bound := nodup_length_le_of_subset (source.attached.map mapping) target
    (nodup_map_injective mapping injective source.attached source.attached_nodup) (by
      intro item _
      cases item with
      | inl item => exact List.mem_append.mpr (Or.inl
          (List.mem_map.mpr ⟨item, left.attached_complete item, rfl⟩))
      | inr item => exact List.mem_append.mpr (Or.inr
          (List.mem_map.mpr ⟨item, right.attached_complete item, rfl⟩)))
  simpa only [target, List.length_append, List.length_map, ListingFor.attached_length] using bound
def ListingFor.product {Left : Type u} {Right : Type v}
    {leftPredicate : Left → Prop} {rightPredicate : Right → Prop}
    (left : ListingFor leftPredicate) (right : ListingFor rightPredicate) :
    ListingFor (fun pair : Left × Right => leftPredicate pair.1 ∧ rightPredicate pair.2) where
  values := left.values.flatMap (fun first => right.values.map (fun second => (first, second)))
  distinct := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro first _
      exact nodup_map_injective (fun second => (first, second))
        (fun _ _ same => congrArg Prod.snd same) right.values right.distinct
    · apply left.distinct.imp
      intro first second different firstPair inFirst secondPair inSecond samePair
      obtain ⟨firstRight, _, rfl⟩ := List.mem_map.mp inFirst
      obtain ⟨secondRight, _, rfl⟩ := List.mem_map.mp inSecond
      exact different (congrArg Prod.fst samePair)
  membership := by
    intro pair
    simp only [List.mem_flatMap, List.mem_map, left.membership, right.membership]
    constructor
    · rintro ⟨first, inLeft, second, inRight, same⟩
      cases same
      exact ⟨inLeft, inRight⟩
    · intro present
      exact ⟨pair.1, present.1, pair.2, present.2, rfl⟩
theorem ListingFor.product_card {Left : Type u} {Right : Type v}
    {leftPredicate : Left → Prop} {rightPredicate : Right → Prop}
    (left : ListingFor leftPredicate) (right : ListingFor rightPredicate) :
    (left.product right).card = left.card * right.card := by
  change (left.values.flatMap (fun first => right.values.map (fun second => (first, second)))).length =
    left.values.length * right.values.length
  induction left.values with
  | nil => simp
  | cons head tail inductionHypothesis =>
    simp [List.flatMap_cons, inductionHypothesis, Nat.succ_mul, Nat.add_comm]
def rangeListing (bound : Nat) : ListingFor (fun index : Nat => index < bound) :=
  ⟨List.range bound, List.nodup_range, fun _ => List.mem_range⟩

theorem rangeListing_card (bound : Nat) : (rangeListing bound).card = bound :=
  List.length_range

end OMA.AntidirectedDensity

-- PrefixRotation

namespace OMA.AntidirectedDensity

universe u

variable {Vertex : Type u}

structure Cut (Vertex : Type u) where
  «initialSegment» : List Vertex
  suffix : List Vertex
  deriving DecidableEq, Repr

def Cut.word (state : Cut Vertex) : List Vertex :=
  state.initialSegment ++ state.suffix

def Cut.ofWord (word : List Vertex) (divider : Nat) : Cut Vertex :=
  ⟨word.take divider, word.drop divider⟩
theorem Cut.word_ofWord (word : List Vertex) (divider : Nat) :
    (Cut.ofWord word divider).word = word := by
  simp [Cut.ofWord, Cut.word]

theorem Cut.ofWord_word (state : Cut Vertex) :
    Cut.ofWord state.word state.initialSegment.length = state := by
  simp [Cut.ofWord, Cut.word]

theorem Cut.divider_ofWord (word : List Vertex) (divider : Nat)
    (validDivider : divider ≤ word.length) :
    (Cut.ofWord word divider).initialSegment.length = divider := by
  simp [Cut.ofWord, Nat.min_eq_left validDivider]
theorem Cut.eq_of_word_and_divider (source target : Cut Vertex)
    (sameWord : source.word = target.word)
    (sameDivider : source.initialSegment.length = target.initialSegment.length) : source = target := by
  calc
    source = Cut.ofWord source.word source.initialSegment.length := (Cut.ofWord_word source).symm
    _ = Cut.ofWord target.word target.initialSegment.length := by rw [sameWord, sameDivider]
    _ = target := Cut.ofWord_word target
def FirstSupport (supports : List Vertex → Prop) (block : List Vertex) : Prop :=
  supports block ∧ ∀ index, index < block.length → ¬ supports (block.take index)

def HasSupportingPrefix (supports : List Vertex → Prop) (word : List Vertex) : Prop :=
  ∃ index, index ≤ word.length ∧ supports (word.take index)
private theorem exists_least_index (predicate : Nat → Prop) (bound : Nat)
    (witness : predicate bound) :
    ∃ index, index ≤ bound ∧ predicate index ∧
      ∀ earlier, earlier < index → ¬ predicate earlier := by
  classical
  induction bound using Nat.strongRecOn with
  | ind bound inductionHypothesis =>
    by_cases earlierExists : ∃ earlier, earlier < bound ∧ predicate earlier
    · obtain ⟨earlier, earlierBound, earlierWitness⟩ := earlierExists
      obtain ⟨index, indexBound, indexWitness, minimal⟩ :=
        inductionHypothesis earlier earlierBound earlierWitness
      exact ⟨index, by omega, indexWitness, minimal⟩
    · exact ⟨bound, Nat.le_refl bound, witness,
        fun earlier earlierBound earlierWitness =>
          earlierExists ⟨earlier, earlierBound, earlierWitness⟩⟩
theorem exists_least_supporting_prefix (supports : List Vertex → Prop)
    (word : List Vertex) (existsPrefix : HasSupportingPrefix supports word) :
    ∃ index, index ≤ word.length ∧ supports (word.take index) ∧
      ∀ earlier, earlier < index → ¬ supports (word.take earlier) := by
  obtain ⟨bound, boundLength, witness⟩ := existsPrefix
  obtain ⟨index, indexBound, indexWitness, minimal⟩ :=
    exists_least_index (fun index => supports (word.take index)) bound witness
  exact ⟨index, by omega, indexWitness, minimal⟩
noncomputable def firstIndex (supports : List Vertex → Prop) (word : List Vertex) : Nat := by
  classical
  exact if existsPrefix : HasSupportingPrefix supports word then
    Classical.choose (exists_least_supporting_prefix supports word existsPrefix)
  else
    0
theorem firstIndex_spec (supports : List Vertex → Prop) (word : List Vertex)
    (existsPrefix : HasSupportingPrefix supports word) :
    firstIndex supports word ≤ word.length ∧
      supports (word.take (firstIndex supports word)) ∧
      ∀ earlier, earlier < firstIndex supports word → ¬ supports (word.take earlier) := by
  classical
  simp only [firstIndex, dif_pos existsPrefix]
  exact Classical.choose_spec (exists_least_supporting_prefix supports word existsPrefix)
theorem firstIndex_eq_length (supports : List Vertex → Prop) (block tail : List Vertex)
    (minimal : FirstSupport supports block) :
    firstIndex supports (block ++ tail) = block.length := by
  have existsPrefix : HasSupportingPrefix supports (block ++ tail) := by
    refine ⟨block.length, ?_, ?_⟩
    · simp
    · simpa using minimal.1
  have specification := firstIndex_spec supports (block ++ tail) existsPrefix
  by_cases tooShort : firstIndex supports (block ++ tail) < block.length
  · have shorterSupport : supports (block.take (firstIndex supports (block ++ tail))) := by
      simpa only [List.take_append_of_le_length (Nat.le_of_lt tooShort)]
        using specification.2.1
    exact False.elim (minimal.2 _ tooShort shorterSupport)
  · by_cases tooLong : block.length < firstIndex supports (block ++ tail)
    · have notSupported := specification.2.2 block.length tooLong
      exact False.elim (notSupported (by simpa using minimal.1))
    · omega
theorem firstIndex_firstSupport (supports : List Vertex → Prop) (word : List Vertex)
    (supported : supports word) :
    FirstSupport supports (word.take (firstIndex supports word)) := by
  have existsPrefix : HasSupportingPrefix supports word :=
    ⟨word.length, Nat.le_refl _, by simpa using supported⟩
  have specification := firstIndex_spec supports word existsPrefix
  refine ⟨specification.2.1, ?_⟩
  intro earlier shorter
  have earlierBound : earlier < firstIndex supports word := by
    simpa only [List.length_take, Nat.min_eq_left specification.1] using shorter
  simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt earlierBound)]
    using specification.2.2 earlier earlierBound
noncomputable def rotate (supports : List Vertex → Prop) (state : Cut Vertex) : Cut Vertex :=
  let index := firstIndex supports state.initialSegment
  ⟨state.initialSegment.drop index, state.initialSegment.take index ++ state.suffix⟩

noncomputable def recover (supports : List Vertex → Prop) (state : Cut Vertex) : Cut Vertex :=
  let index := firstIndex supports state.suffix
  ⟨state.suffix.take index ++ state.initialSegment, state.suffix.drop index⟩
theorem recover_blocks (supports : List Vertex → Prop) (first second tail : List Vertex)
    (minimal : FirstSupport supports first) :
    recover supports ⟨second, first ++ tail⟩ = ⟨first ++ second, tail⟩ := by
  simp [recover, firstIndex_eq_length supports first tail minimal]
theorem recover_rotate (supports : List Vertex → Prop) (state : Cut Vertex)
    (supported : supports state.initialSegment) :
    recover supports (rotate supports state) = state := by
  have minimal := firstIndex_firstSupport supports state.initialSegment supported
  change recover supports
    ⟨state.initialSegment.drop (firstIndex supports state.initialSegment),
      state.initialSegment.take (firstIndex supports state.initialSegment) ++ state.suffix⟩ = state
  rw [recover_blocks supports _ _ _ minimal]
  simp only [List.take_append_drop]
theorem rotate_injective_on_support (supports : List Vertex → Prop)
    (source target : Cut Vertex) (sourceSupported : supports source.initialSegment)
    (targetSupported : supports target.initialSegment)
    (sameImage : rotate supports source = rotate supports target) : source = target := by
  calc
    source = recover supports (rotate supports source) :=
      (recover_rotate supports source sourceSupported).symm
    _ = recover supports (rotate supports target) := congrArg (recover supports) sameImage
    _ = target := recover_rotate supports target targetSupported
theorem rotate_word_perm (supports : List Vertex → Prop) (state : Cut Vertex) :
    (rotate supports state).word.Perm state.word := by
  have exchange := (List.perm_append_comm
    (l₁ := state.initialSegment.drop (firstIndex supports state.initialSegment))
    (l₂ := state.initialSegment.take (firstIndex supports state.initialSegment))).append_right state.suffix
  simpa only [List.take_append_drop, List.append_assoc, Cut.word, rotate] using exchange
def GluingCompatible (firstSupport secondSupport jointSupport : List Vertex → Prop) : Prop :=
  ∀ first second, (first ++ second).Nodup →
    firstSupport first → secondSupport second → jointSupport (first ++ second)
theorem rotate_avoids_second (firstSupport secondSupport jointSupport : List Vertex → Prop)
    (compatible : GluingCompatible firstSupport secondSupport jointSupport)
    (state : Cut Vertex) (noDuplicates : state.initialSegment.Nodup)
    (supported : firstSupport state.initialSegment) (notJoint : ¬ jointSupport state.initialSegment) :
    ¬ secondSupport (rotate firstSupport state).initialSegment := by
  intro secondSupported
  have minimal := firstIndex_firstSupport firstSupport state.initialSegment supported
  have glued := compatible
    (state.initialSegment.take (firstIndex firstSupport state.initialSegment))
    (state.initialSegment.drop (firstIndex firstSupport state.initialSegment))
    (by simpa only [List.take_append_drop] using noDuplicates)
    minimal.1 secondSupported
  exact notJoint (by simpa only [List.take_append_drop] using glued)
def GluingSource (firstSupport jointSupport : List Vertex → Prop) :=
  {state : Cut Vertex // state.initialSegment.Nodup ∧ firstSupport state.initialSegment ∧ ¬ jointSupport state.initialSegment}
noncomputable def gluingMap
    (firstSupport secondSupport jointSupport : List Vertex → Prop)
    (compatible : GluingCompatible firstSupport secondSupport jointSupport)
    (source : GluingSource firstSupport jointSupport) :
    {state : Cut Vertex // ¬ secondSupport state.initialSegment} :=
  ⟨rotate firstSupport source.val,
    rotate_avoids_second firstSupport secondSupport jointSupport compatible source.val
      source.property.1 source.property.2.1 source.property.2.2⟩
end OMA.AntidirectedDensity

-- MarkedStates

namespace OMA.AntidirectedDensity

universe u v
variable {Host : Type v}

structure MarkedCut (Vertex : Type u) where
  before : List Vertex
  marker : Vertex
  after : List Vertex
  deriving DecidableEq, Repr

def MarkedCut.word (state : MarkedCut Host) : List Host :=
  state.before ++ state.marker :: state.after

def MarkedCut.prefixList (state : MarkedCut Host) : List Host :=
  state.before ++ [state.marker]
theorem MarkedCut.eq_of_word_index (source target : MarkedCut Host)
    (sameWord : source.word = target.word)
    (sameIndex : source.before.length = target.before.length) : source = target := by
  have sameBefore : source.before = target.before := by
    calc
      source.before = source.word.take source.before.length := by simp [MarkedCut.word]
      _ = target.word.take target.before.length := by rw [sameWord, sameIndex]
      _ = target.before := by simp [MarkedCut.word]
  have sameRest : source.marker :: source.after = target.marker :: target.after :=
    List.append_cancel_left (by simpa only [MarkedCut.word, sameBefore] using sameWord)
  have sameMarker := (List.cons.inj sameRest).1
  have sameAfter := (List.cons.inj sameRest).2
  cases source
  cases target
  simp_all
theorem MarkedCut.prefixList_eq_take (state : MarkedCut Host) :
    state.prefixList = state.word.take (state.before.length + 1) := by
  simp [MarkedCut.prefixList, MarkedCut.word, List.take_append, List.take_of_length_le]
theorem MarkedCut.earlier_prefix_subset (earlier later : MarkedCut Host)
    (sameWord : earlier.word = later.word)
    (earlierIndex : earlier.before.length < later.before.length) :
    ∀ vertex, vertex ∈ earlier.prefixList → vertex ∈ later.before := by
  intro vertex present
  have bound : earlier.before.length + 1 ≤ later.before.length := by omega
  rw [earlier.prefixList_eq_take, sameWord, MarkedCut.word,
    List.take_append_of_le_length bound] at present
  exact List.mem_of_mem_take present
theorem MarkedCut.marker_not_before (face : List Host) (state : MarkedCut Host)
    (noDuplicates : (face ++ state.word).Nodup) : state.marker ∉ face ++ state.before := by
  intro repeated
  have distinct : ((face ++ state.before) ++ state.marker :: state.after).Nodup := by
    simpa only [MarkedCut.word, List.append_assoc] using noDuplicates
  exact (List.pairwise_append.mp distinct).2.2 state.marker repeated state.marker (by simp) rfl
theorem MarkedCut.marker_not_earlier (face : List Host) (earlier later : MarkedCut Host)
    (sameWord : earlier.word = later.word)
    (earlierIndex : earlier.before.length < later.before.length)
    (noDuplicates : (face ++ later.word).Nodup) :
    later.marker ∉ face ++ earlier.prefixList := by
  intro repeated
  apply later.marker_not_before face noDuplicates
  rcases List.mem_append.mp repeated with inFace | inEarlier
  · exact List.mem_append.mpr (Or.inl inFace)
  · exact List.mem_append.mpr (Or.inr
      (MarkedCut.earlier_prefix_subset earlier later sameWord earlierIndex _ inEarlier))
def EarlierSupported (supports : MarkedCut Host → Prop) (state : MarkedCut Host) : Prop :=
  ∃ earlier, earlier.word = state.word ∧ earlier.before.length < state.before.length ∧ supports earlier
theorem first_exception_word_injective (supports : MarkedCut Host → Prop)
    (source target : MarkedCut Host) (sourceSupported : supports source)
    (targetSupported : supports target) (sourceFirst : ¬ EarlierSupported supports source)
    (targetFirst : ¬ EarlierSupported supports target) (sameWord : source.word = target.word) :
    source = target := by
  apply MarkedCut.eq_of_word_index source target sameWord
  by_cases before : source.before.length < target.before.length
  · exact False.elim (targetFirst ⟨source, sameWord, before, sourceSupported⟩)
  · by_cases after : target.before.length < source.before.length
    · exact False.elim (sourceFirst ⟨target, sameWord.symm, after, targetSupported⟩)
    · omega

end OMA.AntidirectedDensity

-- StateEnumeration

namespace OMA.AntidirectedDensity

universe u

variable {Vertex : Type u}

def wordsOfLength (alphabet : List Vertex) : Nat → List (List Vertex)
  | 0 => [[]]
  | length + 1 => alphabet.flatMap (fun head =>
      (wordsOfLength alphabet length).map (fun tail => head :: tail))
theorem wordsOfLength_complete (alphabet word : List Vertex)
    (contained : ∀ vertex ∈ word, vertex ∈ alphabet) :
    word ∈ wordsOfLength alphabet word.length := by
  induction word with
  | nil => simp [wordsOfLength]
  | cons head tail inductionHypothesis =>
    apply List.mem_flatMap.mpr
    refine ⟨head, contained head (by simp), ?_⟩
    exact List.mem_map.mpr ⟨tail,
      inductionHypothesis (fun vertex present => contained vertex (by simp [present])), rfl⟩
theorem permutation_in_words (remaining word : List Vertex) (ordering : word.Perm remaining) :
    word ∈ wordsOfLength remaining remaining.length := by
  rw [← ordering.length_eq]
  exact wordsOfLength_complete remaining word (fun _ present => ordering.mem_iff.mp present)

def cutCandidates (remaining : List Vertex) : List (Cut Vertex) :=
  (wordsOfLength remaining remaining.length).flatMap (fun word =>
    (List.range (remaining.length + 1)).map (Cut.ofWord word))
theorem cutCandidates_complete (remaining : List Vertex) (state : Cut Vertex)
    (ordering : state.word.Perm remaining) : state ∈ cutCandidates remaining := by
  apply List.mem_flatMap.mpr
  refine ⟨state.word, permutation_in_words remaining state.word ordering, ?_⟩
  apply List.mem_map.mpr
  refine ⟨state.initialSegment.length, ?_, Cut.ofWord_word state⟩
  apply List.mem_range.mpr
  have lengthEquality := ordering.length_eq
  simp only [Cut.word, List.length_append] at lengthEquality
  omega
def marksOfWord : List Vertex → List (MarkedCut Vertex)
  | [] => []
  | head :: tail => ⟨[], head, tail⟩ ::
      (marksOfWord tail).map (fun state => ⟨head :: state.before, state.marker, state.after⟩)
theorem marksOfWord_complete (state : MarkedCut Vertex) : state ∈ marksOfWord state.word := by
  rcases state with ⟨before, marker, after⟩
  induction before with
  | nil => simp [MarkedCut.word, marksOfWord]
  | cons head tail inductionHypothesis =>
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨⟨tail, marker, after⟩, inductionHypothesis, rfl⟩

def markedCandidates (remaining : List Vertex) : List (MarkedCut Vertex) :=
  (wordsOfLength remaining remaining.length).flatMap marksOfWord
theorem markedCandidates_complete (remaining : List Vertex) (state : MarkedCut Vertex)
    (ordering : state.word.Perm remaining) : state ∈ markedCandidates remaining :=
  List.mem_flatMap.mpr ⟨state.word, permutation_in_words remaining state.word ordering,
    marksOfWord_complete state⟩
noncomputable def cutUniverse (remaining : List Vertex) :
    ListingFor (fun state : Cut Vertex => state.word.Perm remaining) :=
  ListingFor.ofCover (cutCandidates remaining) (fun state => state.word.Perm remaining)
    (cutCandidates_complete remaining)
noncomputable def markedUniverse (remaining : List Vertex) :
    ListingFor (fun state : MarkedCut Vertex => state.word.Perm remaining) :=
  ListingFor.ofCover (markedCandidates remaining) (fun state => state.word.Perm remaining)
    (markedCandidates_complete remaining)
noncomputable def orderingUniverse (remaining : List Vertex) :
    ListingFor (fun word : List Vertex => word.Perm remaining) :=
  ListingFor.ofCover (wordsOfLength remaining remaining.length)
    (fun word => word.Perm remaining) (permutation_in_words remaining)

noncomputable def cutListing (remaining : List Vertex) (support : List Vertex → Prop) :=
  (cutUniverse remaining).restrict (fun state => support state.initialSegment)
noncomputable def markedListing (remaining : List Vertex) (support : MarkedCut Vertex → Prop) :=
  (markedUniverse remaining).restrict support

end OMA.AntidirectedDensity

-- DividerCounts

namespace OMA.AntidirectedDensity

universe u

variable {Vertex : Type u}

def cutEncode (remaining : List Vertex)
    (state : {state : Cut Vertex // state.word.Perm remaining}) :
    {pair : List Vertex × Nat // pair.1.Perm remaining ∧ pair.2 < remaining.length + 1} := by
  refine ⟨(state.val.word, state.val.initialSegment.length), state.property, ?_⟩
  have lengthEquality := state.property.length_eq
  simp only [Cut.word, List.length_append] at lengthEquality
  omega
theorem cutEncode_injective (remaining : List Vertex)
    (first second : {state : Cut Vertex // state.word.Perm remaining})
    (same : cutEncode remaining first = cutEncode remaining second) : first = second := by
  have pairEquality := congrArg Subtype.val same
  apply Subtype.ext
  exact Cut.eq_of_word_and_divider first.val second.val
    (congrArg Prod.fst pairEquality) (congrArg Prod.snd pairEquality)
def cutDecode (remaining : List Vertex)
    (pair : {pair : List Vertex × Nat // pair.1.Perm remaining ∧ pair.2 < remaining.length + 1}) :
    {state : Cut Vertex // state.word.Perm remaining} :=
  ⟨Cut.ofWord pair.val.1 pair.val.2, by rw [Cut.word_ofWord]; exact pair.property.1⟩
theorem cutEncode_decode (remaining : List Vertex)
    (pair : {pair : List Vertex × Nat // pair.1.Perm remaining ∧ pair.2 < remaining.length + 1}) :
    cutEncode remaining (cutDecode remaining pair) = pair := by
  have lengthEquality := pair.property.1.length_eq
  have indexBound := pair.property.2
  apply Subtype.ext
  apply Prod.ext
  · exact Cut.word_ofWord pair.val.1 pair.val.2
  · exact Cut.divider_ofWord pair.val.1 pair.val.2 (by omega)
theorem cutUniverse_card (remaining : List Vertex) :
    (cutUniverse remaining).card = (orderingUniverse remaining).card * (remaining.length + 1) := by
  let pairs := (orderingUniverse remaining).product (rangeListing (remaining.length + 1))
  have forward := (cutUniverse remaining).card_le_of_injection pairs
    (cutEncode remaining) (cutEncode_injective remaining)
  have backward := pairs.card_le_of_injection (cutUniverse remaining) (cutDecode remaining) (by
    intro first second same
    have encoded := congrArg (cutEncode remaining) same
    simpa only [cutEncode_decode] using encoded)
  have countEquality := Nat.le_antisymm forward backward
  simpa only [pairs, ListingFor.product_card, rangeListing_card] using countEquality
end OMA.AntidirectedDensity

-- FactorialCounts

namespace OMA.AntidirectedDensity

universe u v

variable {Vertex : Type u} {Target : Type u} {Host : Type v}

def factorial : Nat → Nat
  | 0 => 1
  | size + 1 => (size + 1) * factorial size

theorem factorial_positive (size : Nat) : 0 < factorial size := by
  induction size with
  | zero => decide
  | succ size inductionHypothesis =>
    exact Nat.mul_pos (by omega) inductionHypothesis
def insertAtCut (marker : Vertex) (remaining : List Vertex)
    (state : {state : Cut Vertex // state.word.Perm remaining}) :
    {word : List Vertex // word.Perm (marker :: remaining)} :=
  ⟨state.val.initialSegment ++ marker :: state.val.suffix,
    List.perm_middle.trans (state.property.cons marker)⟩
theorem insertAtCut_injective (marker : Vertex) (remaining : List Vertex)
    (fresh : marker ∉ remaining)
    (first second : {state : Cut Vertex // state.word.Perm remaining})
    (same : insertAtCut marker remaining first = insertAtCut marker remaining second) :
    first = second := by
  classical
  have firstAbsent : marker ∉ first.val.initialSegment := by
    intro present
    exact fresh (first.property.mem_iff.mp (List.mem_append_left first.val.suffix present))
  have secondAbsent : marker ∉ second.val.initialSegment := by
    intro present
    exact fresh (second.property.mem_iff.mp (List.mem_append_left second.val.suffix present))
  have sameWords := congrArg Subtype.val same
  change first.val.initialSegment ++ marker :: first.val.suffix =
    second.val.initialSegment ++ marker :: second.val.suffix at sameWords
  have sameIndex := congrArg (fun word : List Vertex => word.idxOf marker) sameWords
  simp only [List.idxOf_append, if_neg firstAbsent, if_neg secondAbsent,
    List.idxOf_cons_self, Nat.zero_add] at sameIndex
  have samePrefix := List.append_inj_left sameWords sameIndex
  have sameSuffix := (List.cons.inj (List.append_inj_right sameWords sameIndex)).2
  apply Subtype.ext
  exact Cut.eq_of_word_and_divider first.val second.val
    (by simp only [Cut.word, samePrefix, sameSuffix]) sameIndex
theorem insertAtCut_surjective (marker : Vertex) (remaining : List Vertex)
    (word : {word : List Vertex // word.Perm (marker :: remaining)}) :
    ∃ state, insertAtCut marker remaining state = word := by
  have markerPresent : marker ∈ word.val := word.property.mem_iff.mpr (by simp)
  obtain ⟨before, after, splitWord⟩ := List.mem_iff_append.mp markerPresent
  have ordering := word.property
  rw [splitWord] at ordering
  have removed : (before ++ after).Perm remaining :=
    (List.perm_middle.symm.trans ordering).cons_inv
  exact ⟨⟨⟨before, after⟩, removed⟩, Subtype.ext splitWord.symm⟩
theorem orderingUniverse_cons_card (marker : Vertex) (remaining : List Vertex)
    (fresh : marker ∉ remaining) :
    (orderingUniverse (marker :: remaining)).card = (cutUniverse remaining).card :=
  ((cutUniverse remaining).card_eq_of_bijection (orderingUniverse (marker :: remaining))
    (insertAtCut marker remaining) (insertAtCut_injective marker remaining fresh)
    (insertAtCut_surjective marker remaining)).symm
theorem orderingUniverse_nil_card : (orderingUniverse ([] : List Vertex)).card = 1 := by
  simp [orderingUniverse, wordsOfLength, ListingFor.ofCover, ListingFor.card, uniqueItems]
theorem orderingUniverse_card_factorial (remaining : List Vertex) (distinct : remaining.Nodup) :
    (orderingUniverse remaining).card = factorial remaining.length := by
  induction remaining with
  | nil => exact orderingUniverse_nil_card
  | cons marker remaining inductionHypothesis =>
    rw [orderingUniverse_cons_card marker remaining (List.nodup_cons.mp distinct).1,
      cutUniverse_card, inductionHypothesis (List.nodup_cons.mp distinct).2]
    simp only [List.length_cons, factorial, Nat.mul_comm]
theorem cutUniverse_card_factorial (remaining : List Vertex) (distinct : remaining.Nodup) :
    (cutUniverse remaining).card = factorial (remaining.length + 1) := by
  rw [cutUniverse_card, orderingUniverse_card_factorial remaining distinct]
  simp only [factorial, Nat.mul_comm]

end OMA.AntidirectedDensity

-- FiberCounting

namespace OMA.AntidirectedDensity

universe u v

def sumOn {Item : Type u} (values : List Item) (weight : Item → Nat) : Nat :=
  (values.map weight).sum
theorem sumOn_constant {Item : Type u} (values : List Item) (weight : Item → Nat) (constant : Nat)
    (same : ∀ item ∈ values, weight item = constant) : sumOn values weight = values.length * constant := by
  induction values with
  | nil => simp [sumOn]
  | cons head tail inductionHypothesis =>
    have headSame := same head (by simp)
    have tailSame := inductionHypothesis (fun item present => same item (by simp [present]))
    simp only [sumOn, List.map_cons, List.sum_cons] at *
    rw [headSame, tailSame, List.length_cons, Nat.succ_mul, Nat.add_comm]
def ListingFor.fiber {Base : Type u} {Value : Type v} {basePredicate : Base → Prop}
    {fiberPredicate : Base → Value → Prop} (base : ListingFor basePredicate)
    (fibers : ∀ item, ListingFor (fiberPredicate item)) :
    ListingFor (fun pair : Base × Value => basePredicate pair.1 ∧ fiberPredicate pair.1 pair.2) where
  values := base.values.flatMap (fun item => (fibers item).values.map (fun value => (item, value)))
  distinct := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro item _
      exact nodup_map_injective (fun value => (item, value))
        (fun _ _ same => congrArg Prod.snd same) (fibers item).values (fibers item).distinct
    · apply base.distinct.imp
      intro first second different firstPair inFirst secondPair inSecond same
      obtain ⟨firstValue, _, rfl⟩ := List.mem_map.mp inFirst
      obtain ⟨secondValue, _, rfl⟩ := List.mem_map.mp inSecond
      exact different (congrArg Prod.fst same)
  membership := by
    intro pair
    simp only [List.mem_flatMap, List.mem_map, base.membership]
    constructor
    · rintro ⟨item, present, value, inFiber, same⟩
      cases same
      exact ⟨present, ((fibers item).membership value).mp inFiber⟩
    · intro present
      exact ⟨pair.1, present.1, pair.2, ((fibers pair.1).membership pair.2).mpr present.2, rfl⟩
theorem ListingFor.fiber_card {Base : Type u} {Value : Type v} {basePredicate : Base → Prop}
    {fiberPredicate : Base → Value → Prop} (base : ListingFor basePredicate)
    (fibers : ∀ item, ListingFor (fiberPredicate item)) :
    (base.fiber fibers).card = sumOn base.values (fun item => (fibers item).card) := by
  change (base.values.flatMap (fun item => (fibers item).values.map (fun value => (item, value)))).length = _
  induction base.values with
  | nil => rfl
  | cons head tail inductionHypothesis =>
    simp [List.flatMap_cons, sumOn, ListingFor.card] at *
end OMA.AntidirectedDensity

-- Basic

namespace OMA.AntidirectedDensity

universe u v

/-- Arcs are ordered pairs. Opposite arcs are allowed; loops and repeated arcs are not. -/
structure FiniteDigraph (Vertex : Type u) where
  vertices : List Vertex
  arcs : List (Vertex × Vertex)
  vertices_nodup : vertices.Nodup
  arcs_nodup : arcs.Nodup
  endpoints : ∀ a b, (a, b) ∈ arcs → a ∈ vertices ∧ b ∈ vertices
  loopless : ∀ a, (a, a) ∉ arcs
def FiniteDigraph.Arc {V : Type u} (G : FiniteDigraph V) (a b : V) : Prop :=
  (a, b) ∈ G.arcs

inductive Sign where
  | plus | minus
  deriving DecidableEq, Repr

def Sign.flip : Sign → Sign
  | .plus => .minus
  | .minus => .plus

@[simp] theorem Sign.flip_flip (s : Sign) : s.flip.flip = s := by cases s <;> rfl

def FiniteDigraph.Adj {V : Type u} (G : FiniteDigraph V) (s : Sign) (a b : V) : Prop :=
  match s with
  | .plus => G.Arc a b
  | .minus => G.Arc b a
@[simp] theorem adj_flip {V : Type u} (G : FiniteDigraph V) (s : Sign) (a b : V) :
    G.Adj s.flip a b ↔ G.Adj s b a := by cases s <;> rfl

theorem adj_endpoints {V : Type u} (G : FiniteDigraph V) (s : Sign) {a b : V}
    (h : G.Adj s a b) : a ∈ G.vertices ∧ b ∈ G.vertices := by
  cases s with
  | plus => exact G.endpoints a b h
  | minus => exact (G.endpoints b a h).symm
/-- A source/sink assignment, with no restriction on isolated vertices. -/
def Antidirected {V : Type u} (T : FiniteDigraph V) : Prop :=
  ∃ color : V → Sign, ∀ a b, T.Arc a b → color a = .plus ∧ color b = .minus
/-- Injectivity is across ALL listed target vertices, not separately in each color class. -/
structure Embedding {A : Type u} {B : Type v}
    (T : FiniteDigraph A) (D : FiniteDigraph B) where
  toFun : A → B
  maps_vertices : ∀ a, a ∈ T.vertices → toFun a ∈ D.vertices
  injective : ∀ a, a ∈ T.vertices → ∀ b, b ∈ T.vertices → toFun a = toFun b → a = b
  maps_arcs : ∀ a b, T.Arc a b → D.Arc (toFun a) (toFun b)
def Supports {A : Type u} {B : Type v} (T : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (x : B) (block : List B) : Prop :=
  ∃ f : Embedding T D, f.toFun r = x ∧
    ∀ a, a ∈ T.vertices → f.toFun a ∈ x :: block
theorem nonroot_in_block {A : Type u} {B : Type v} {T : FiniteDigraph A}
    {D : FiniteDigraph B} (f : Embedding T D) (r : A) (hr : r ∈ T.vertices)
    (x : B) (block : List B) (root : f.toFun r = x)
    (inside : ∀ a, a ∈ T.vertices → f.toFun a ∈ x :: block)
    (a : A) (ha : a ∈ T.vertices) (ne : a ≠ r) : f.toFun a ∈ block := by
  rcases List.mem_cons.mp (inside a ha) with eq | mem
  · exact False.elim (ne (f.injective a ha r hr (eq.trans root.symm)))
  · exact mem
/-- The explicit leaf-extension hypothesis records exactly the arcs being added. -/
structure LeafExtension {A : Type u} (S T : FiniteDigraph A) (p l : A) (s : Sign) : Prop where
  old_root : p ∈ S.vertices
  fresh : l ∉ S.vertices
  vertices : ∀ a, a ∈ T.vertices ↔ a ∈ S.vertices ∨ a = l
  arcs : ∀ a b, T.Arc a b ↔ S.Arc a b ∨
    (s = .plus ∧ a = l ∧ b = p) ∨ (s = .minus ∧ a = p ∧ b = l)
theorem extend_leaf_embedding {A : Type u} {B : Type v}
    (S T : FiniteDigraph A) (D : FiniteDigraph B) (p l : A) (s : Sign)
    (ext : LeafExtension S T p l s) (f : Embedding S D) (z : B)
    (fresh : ∀ a, a ∈ S.vertices → f.toFun a ≠ z)
    (mark : D.Adj s z (f.toFun p)) :
    ∃ g : Embedding T D, g.toFun l = z ∧
      ∀ a, a ∈ S.vertices → g.toFun a = f.toFun a := by
  classical
  let combined := fun a => if a = l then z else f.toFun a
  have onNew : combined l = z := by simp [combined]
  have onOld : ∀ a, a ∈ S.vertices → combined a = f.toFun a := by
    intro a ha
    have ne : a ≠ l := fun eq => ext.fresh (eq ▸ ha)
    simp [combined, ne]
  refine ⟨{ toFun := combined, maps_vertices := ?_, injective := ?_, maps_arcs := ?_ },
    onNew, onOld⟩
  · intro a ha
    rcases (ext.vertices a).mp ha with old | new
    · rw [onOld a old]; exact f.maps_vertices a old
    · rw [new, onNew]; exact (adj_endpoints D s mark).1
  · intro a ha b hb eq
    rcases (ext.vertices a).mp ha with oldA | newA <;>
      rcases (ext.vertices b).mp hb with oldB | newB
    · exact f.injective a oldA b oldB ((onOld a oldA).symm.trans (eq.trans (onOld b oldB)))
    · exact False.elim (fresh a oldA (by simpa [onOld a oldA, newB, onNew] using eq))
    · exact False.elim (fresh b oldB (by simpa [onOld b oldB, newA, onNew] using eq.symm))
    · exact newA.trans newB.symm
  · intro a b hab
    rcases (ext.arcs a b).mp hab with old | ⟨sign, rfl, rfl⟩ | ⟨sign, rfl, rfl⟩
    · rw [onOld a (S.endpoints a b old).1, onOld b (S.endpoints a b old).2]
      exact f.maps_arcs a b old
    · rw [onNew, onOld _ ext.old_root]; simpa [sign, FiniteDigraph.Adj] using mark
    · rw [onOld _ ext.old_root, onNew]; simpa [sign, FiniteDigraph.Adj] using mark
end OMA.AntidirectedDensity

-- SignedStates

namespace OMA.AntidirectedDensity

universe u v
variable {A : Type u} {B : Type v}

structure State (B : Type v) where
  root : B
  cut : MarkedCut B
  deriving DecidableEq, Repr

def State.word (q : State B) : List B := q.root :: q.cut.word

theorem State.ext (q t : State B) (root : q.root = t.root) (cut : q.cut = t.cut) : q = t := by
  cases q; cases t; simp_all

def State.swap (q : State B) : State B :=
  ⟨q.cut.marker, ⟨q.cut.before, q.root, q.cut.after⟩⟩
@[simp] theorem State.swap_swap (q : State B) : q.swap.swap = q := by cases q; rfl

theorem State.swap_injective (q t : State B) (h : q.swap = t.swap) : q = t := by
  have h' := congrArg State.swap h
  simpa using h'

theorem State.swap_word_perm (q : State B) : q.swap.word.Perm q.word := by
  exact List.cons_append_cons_perm

def Valid (D : FiniteDigraph B) (s : Sign) (q : State B) : Prop :=
  q.word.Perm D.vertices ∧ D.Adj s q.root q.cut.marker
theorem valid_swap (D : FiniteDigraph B) (s : Sign) (q : State B) (h : Valid D s q) :
    Valid D s.flip q.swap :=
  ⟨q.swap_word_perm.trans h.1, (adj_flip D s _ _).mpr h.2⟩

def Good (T : FiniteDigraph A) (D : FiniteDigraph B) (r : A) (s : Sign)
    (q : State B) : Prop := Valid D s q ∧ Supports T D r q.root q.cut.prefixList

def statesOfWord : List B → List (State B)
  | [] => []
  | x :: rest => (marksOfWord rest).map (fun cut => ⟨x, cut⟩)
def stateCandidates (vertices : List B) : List (State B) :=
  (wordsOfLength vertices vertices.length).flatMap statesOfWord

theorem stateCandidates_complete (vertices : List B) (q : State B)
    (h : q.word.Perm vertices) : q ∈ stateCandidates vertices := by
  apply List.mem_flatMap.mpr
  refine ⟨q.word, permutation_in_words vertices q.word h, ?_⟩
  exact List.mem_map.mpr ⟨q.cut, marksOfWord_complete q.cut, rfl⟩
noncomputable def validListing (D : FiniteDigraph B) (s : Sign) : ListingFor (Valid D s) :=
  ListingFor.ofCover (stateCandidates D.vertices) (Valid D s)
    (fun q h => stateCandidates_complete D.vertices q h.1)

noncomputable def goodListing (T : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (s : Sign) : ListingFor (Good T D r s) :=
  (validListing D s).restrict (fun q => Supports T D r q.root q.cut.prefixList)
noncomputable def M (D : FiniteDigraph B) (s : Sign) : Nat := (validListing D s).card
noncomputable def R (T : FiniteDigraph A) (D : FiniteDigraph B) (r : A) (s : Sign) : Nat :=
  (goodListing T D r s).card
noncomputable def Q (D : FiniteDigraph B) : Nat := (orderingUniverse D.vertices).card
/-- The positive and negative marked-state populations agree, even with opposite arcs. -/
theorem signed_population_eq (D : FiniteDigraph B) (s : Sign) : M D s = M D s.flip := by
  apply ListingFor.card_eq_of_bijection (validListing D s) (validListing D s.flip)
    (fun q => ⟨q.val.swap, valid_swap D s q.val q.property⟩)
  · intro q t h
    exact Subtype.ext (State.swap_injective _ _ (congrArg Subtype.val h))
  · intro t
    refine ⟨⟨t.val.swap, ?_⟩, ?_⟩
    · simpa using valid_swap D s.flip t.val t.property
    · exact Subtype.ext t.val.swap_swap
theorem free_support_empty (T : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (s : Sign) (free : ¬ Nonempty (Embedding T D)) : R T D r s = 0 := by
  have noGood : ∀ q, ¬ Good T D r s q := by
    intro q h
    obtain ⟨f, _, _⟩ := h.2
    exact free ⟨f⟩
  have empty : (goodListing T D r s).values = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q h
    exact noGood q (((goodListing T D r s).membership q).mp h)
  unfold R ListingFor.card
  rw [empty]
  rfl

end OMA.AntidirectedDensity

-- SignedLeaf

namespace OMA.AntidirectedDensity

universe u v
variable {A : Type u} {B : Type v}

def TailGood (S : FiniteDigraph A) (D : FiniteDigraph B) (p : A) (s : Sign)
    (x : B) (cut : MarkedCut B) : Prop :=
  D.Adj s x cut.marker ∧ Supports S D p x cut.prefixList
/-- Swapping the two endpoints of a later mark replaces initialSegment reversal.
It has the same initialSegment vertex set and is an involution retaining the cut index. -/
theorem leaf_swap_good (S T : FiniteDigraph A) (D : FiniteDigraph B)
    (p l : A) (s : Sign) (ext : LeafExtension S T p l s)
    (q : State B) (valid : Valid D s.flip q)
    (earlier : EarlierSupported (TailGood S D p s.flip q.root) q.cut) :
    Good T D l s q.swap := by
  obtain ⟨old, sameWord, earlierIndex, oldMark, f, root, inside⟩ := earlier
  have distinct : ([q.root] ++ q.cut.word).Nodup :=
    valid.1.nodup_iff.mpr D.vertices_nodup
  have avoided := MarkedCut.marker_not_earlier [q.root] old q.cut sameWord earlierIndex distinct
  have fresh : ∀ a, a ∈ S.vertices → f.toFun a ≠ q.cut.marker := by
    intro a ha eq
    apply avoided
    rw [← eq]
    exact inside a ha
  have marking : D.Adj s q.cut.marker (f.toFun p) := by
    rw [root]
    exact (adj_flip D s _ _).mp valid.2
  obtain ⟨g, atNew, onOld⟩ := extend_leaf_embedding S T D p l s ext f q.cut.marker fresh marking
  refine ⟨?_, g, atNew, ?_⟩
  · simpa using valid_swap D s.flip q valid
  · intro a ha
    rcases (ext.vertices a).mp ha with oldVertex | newVertex
    · rw [onOld a oldVertex]
      rcases List.mem_cons.mp (inside a oldVertex) with atRoot | inOld
      · simp [State.swap, MarkedCut.prefixList, atRoot]
      · have inBefore := MarkedCut.earlier_prefix_subset old q.cut sameWord earlierIndex _ inOld
        simp [State.swap, MarkedCut.prefixList, inBefore]
    · simp [newVertex, atNew, State.swap]
noncomputable def leafMap (S T : FiniteDigraph A) (D : FiniteDigraph B)
    (p l : A) (s : Sign) (ext : LeafExtension S T p l s)
    (q : {q // Good S D p s.flip q}) :
    Sum {q // Good T D l s q} {word : List B // word.Perm D.vertices} := by
  classical
  exact if earlier : EarlierSupported (TailGood S D p s.flip q.val.root) q.val.cut then
    Sum.inl ⟨q.val.swap, leaf_swap_good S T D p l s ext q.val q.property.1 earlier⟩
  else Sum.inr ⟨q.val.word, q.property.1.1⟩
theorem leafMap_injective (S T : FiniteDigraph A) (D : FiniteDigraph B)
    (p l : A) (s : Sign) (ext : LeafExtension S T p l s)
    (q t : {q // Good S D p s.flip q})
    (same : leafMap S T D p l s ext q = leafMap S T D p l s ext t) : q = t := by
  classical
  by_cases qe : EarlierSupported (TailGood S D p s.flip q.val.root) q.val.cut <;>
    by_cases te : EarlierSupported (TailGood S D p s.flip t.val.root) t.val.cut
  · simp only [leafMap, dif_pos qe, dif_pos te] at same
    exact Subtype.ext (State.swap_injective _ _ (congrArg Subtype.val (Sum.inl.inj same)))
  · simp [leafMap, qe, te] at same
  · simp [leafMap, qe, te] at same
  · simp only [leafMap, dif_neg qe, dif_neg te] at same
    have words := congrArg Subtype.val (Sum.inr.inj same)
    have roots := (List.cons.inj words).1
    have tails := (List.cons.inj words).2
    have cutEq := first_exception_word_injective
      (TailGood S D p s.flip q.val.root) q.val.cut t.val.cut
      ⟨q.property.1.2, q.property.2⟩
      (by simpa only [roots, TailGood] using And.intro t.property.1.2 t.property.2)
      qe (by simpa [roots] using te) tails
    exact Subtype.ext (State.ext _ _ roots cutEq)
/-- The signed leaf inequality with the actual finite populations, not assumed counts. -/
theorem signed_leaf_count (S T : FiniteDigraph A) (D : FiniteDigraph B)
    (p l : A) (s : Sign) (ext : LeafExtension S T p l s) :
    R S D p s.flip ≤ R T D l s + Q D :=
  ListingFor.card_le_add_of_injection (goodListing S D p s.flip)
    (goodListing T D l s) (orderingUniverse D.vertices)
    (leafMap S T D p l s ext) (leafMap_injective S T D p l s ext)

end OMA.AntidirectedDensity

-- BranchSupport

namespace OMA.AntidirectedDensity

universe u v
variable {A : Type u} {B : Type v}

structure RootAmalgam (S U T : FiniteDigraph A) (r : A) : Prop where
  first_root : r ∈ S.vertices
  second_root : r ∈ U.vertices
  vertices_union : ∀ a, a ∈ T.vertices ↔ a ∈ S.vertices ∨ a ∈ U.vertices
  vertices_intersection : ∀ a, (a ∈ S.vertices ∧ a ∈ U.vertices) ↔ a = r
  arcs_union : ∀ a b, T.Arc a b ↔ S.Arc a b ∨ U.Arc a b
theorem supports_restrict (S T : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (x : B) (block : List B)
    (vertices : ∀ a, a ∈ S.vertices → a ∈ T.vertices)
    (arcs : ∀ a b, S.Arc a b → T.Arc a b)
    (h : Supports T D r x block) : Supports S D r x block := by
  obtain ⟨f, root, inside⟩ := h
  let g : Embedding S D := {
    toFun := f.toFun
    maps_vertices := fun a ha => f.maps_vertices a (vertices a ha)
    injective := fun a ha b hb eq => f.injective a (vertices a ha) b (vertices b hb) eq
    maps_arcs := fun a b h => f.maps_arcs a b (arcs a b h)
  }
  exact ⟨g, root, fun a ha => inside a (vertices a ha)⟩
theorem supports_glue (S U T : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (am : RootAmalgam S U T r) (x : B) (a b : List B)
    (distinct : (a ++ b).Nodup) (hs : Supports S D r x a) (hu : Supports U D r x b) :
    Supports T D r x (a ++ b) := by
  classical
  obtain ⟨f, fr, fi⟩ := hs
  obtain ⟨g, gr, gi⟩ := hu
  let combined := fun y => if y ∈ S.vertices then f.toFun y else g.toFun y
  have onS : ∀ y, y ∈ S.vertices → combined y = f.toFun y := by
    intro y hy; simp [combined, hy]
  have onU : ∀ y, y ∈ U.vertices → combined y = g.toFun y := by
    intro y hy
    by_cases h : y ∈ S.vertices
    · have eq := (am.vertices_intersection y).mp ⟨h, hy⟩
      simp [combined, eq, fr, gr]
    · simp [combined, h]
  have cross : ∀ y, y ∈ S.vertices → ∀ z, z ∈ U.vertices →
      combined y = combined z → y = z := by
    intro y hy z hz eq
    by_cases yu : y ∈ U.vertices
    · apply g.injective y yu z hz
      simpa only [onU y yu, onU z hz] using eq
    · by_cases zs : z ∈ S.vertices
      · apply f.injective y hy z zs
        simpa only [onS y hy, onS z zs] using eq
      · have yr : y ≠ r := fun h => yu (h ▸ am.second_root)
        have zr : z ≠ r := fun h => zs (h ▸ am.first_root)
        have fy := nonroot_in_block f r am.first_root x a fr fi y hy yr
        have gz := nonroot_in_block g r am.second_root x b gr gi z hz zr
        have disj := (List.pairwise_append.mp distinct).2.2
        exact False.elim (disj _ fy _ gz (by simpa only [onS y hy, onU z hz] using eq))
  have inj : ∀ y, y ∈ T.vertices → ∀ z, z ∈ T.vertices →
      combined y = combined z → y = z := by
    intro y hy z hz eq
    rcases (am.vertices_union y).mp hy with sy | uy <;>
      rcases (am.vertices_union z).mp hz with sz | uz
    · apply f.injective y sy z sz
      simpa only [onS y sy, onS z sz] using eq
    · exact cross y sy z uz eq
    · exact (cross z sz y uy eq.symm).symm
    · apply g.injective y uy z uz
      simpa only [onU y uy, onU z uz] using eq
  refine ⟨{ toFun := combined, maps_vertices := ?_, injective := inj, maps_arcs := ?_ }, ?_, ?_⟩
  · intro y hy
    rcases (am.vertices_union y).mp hy with sy | uy
    · rw [onS y sy]; exact f.maps_vertices y sy
    · rw [onU y uy]; exact g.maps_vertices y uy
  · intro y z h
    rcases (am.arcs_union y z).mp h with sh | uh
    · rw [onS y (S.endpoints y z sh).1, onS z (S.endpoints y z sh).2]
      exact f.maps_arcs y z sh
    · rw [onU y (U.endpoints y z uh).1, onU z (U.endpoints y z uh).2]
      exact g.maps_arcs y z uh
  · exact (onS r am.first_root).trans fr
  · intro y hy
    change combined y ∈ x :: (a ++ b)
    rcases (am.vertices_union y).mp hy with sy | uy
    · rw [onS y sy]
      rcases List.mem_cons.mp (fi y sy) with eq | mem
      · simp [eq]
      · simp [mem]
    · rw [onU y uy]
      rcases List.mem_cons.mp (gi y uy) with eq | mem
      · simp [eq]
      · simp [mem]
end OMA.AntidirectedDensity

-- SignedBranch

namespace OMA.AntidirectedDensity

universe u v
variable {A : Type u} {B : Type v}

def State.asCut (q : State B) : Cut B := ⟨q.cut.prefixList, q.cut.after⟩

@[simp] theorem State.asCut_word (q : State B) : q.asCut.word = q.cut.word := by
  simp [State.asCut, Cut.word, MarkedCut.prefixList, MarkedCut.word, List.append_assoc]

def EndMark (D : FiniteDigraph B) (s : Sign) (x : B) (block : List B) : Prop :=
  ∃ before z, block = before ++ [z] ∧ D.Adj s x z
def MarkedBlock (S : FiniteDigraph A) (D : FiniteDigraph B) (r : A) (s : Sign)
    (x : B) (block : List B) : Prop := EndMark D s x block ∧ Supports S D r x block
theorem endMark_suffix (D : FiniteDigraph B) (s : Sign) (x : B) (a b : List B)
    (mark : EndMark D s x (a ++ b)) (nonempty : b ≠ []) : EndMark D s x b := by
  obtain ⟨before, z, eq, adj⟩ := mark
  rcases List.eq_nil_or_concat b with empty | ⟨rest, last, hb⟩
  · exact False.elim (nonempty empty)
  · have lastEq : last = z := by
      apply List.last_eq_of_concat_eq (l₁ := a ++ rest) (l₂ := before)
      simpa [hb, List.concat_eq_append, List.append_assoc] using eq
    exact ⟨rest, last, by simpa only [List.concat_eq_append] using hb, lastEq ▸ adj⟩
def fromCut (x : B) (c : Cut B) (h : c.initialSegment ≠ []) : State B :=
  ⟨x, ⟨c.initialSegment.dropLast, c.initialSegment.getLast h, c.suffix⟩⟩

@[simp] theorem fromCut_asCut (x : B) (c : Cut B) (h : c.initialSegment ≠ []) :
    (fromCut x c h).asCut = c := by
  cases c
  simp [fromCut, State.asCut, MarkedCut.prefixList, List.dropLast_concat_getLast]

@[simp] theorem fromCut_prefix (x : B) (c : Cut B) (h : c.initialSegment ≠ []) :
    (fromCut x c h).cut.prefixList = c.initialSegment :=
  congrArg Cut.initialSegment (fromCut_asCut x c h)
@[simp] theorem fromCut_word (x : B) (c : Cut B) (h : c.initialSegment ≠ []) :
    (fromCut x c h).word = x :: c.word := by
  have eq := congrArg Cut.word (fromCut_asCut x c h)
  change x :: (fromCut x c h).cut.word = x :: c.word
  simpa only [State.asCut_word] using congrArg (List.cons x) eq
theorem State.asCut_injective (q t : State B) (root : q.root = t.root)
    (cut : q.asCut = t.asCut) : q = t := by
  apply State.ext q t root
  apply MarkedCut.eq_of_word_index
  · simpa using congrArg Cut.word cut
  · have h := congrArg (fun c : Cut B => c.initialSegment.length) cut
    simp only [State.asCut, MarkedCut.prefixList, List.length_append, List.length_singleton] at h
    omega

def RootCut (B : Type v) := B × Cut B
noncomputable def encode (q : RootCut B) : Sum (State B) (List B) := by
  classical
  exact if empty : q.2.initialSegment = [] then Sum.inr (q.1 :: q.2.word)
    else Sum.inl (fromCut q.1 q.2 empty)

def decode : Sum (State B) (List B) → Option (RootCut B)
  | .inl q => some (q.root, q.asCut)
  | .inr [] => none
  | .inr (x :: rest) => some (x, ⟨[], rest⟩)
theorem decode_encode (q : RootCut B) : decode (encode q) = some q := by
  classical
  rcases q with ⟨x, c⟩
  by_cases h : c.initialSegment = []
  · simp only [encode, decode, Cut.word, h, List.nil_append]
    cases c with
    | mk a b => change a = [] at h; subst a; rfl
  · simp only [encode, dif_neg h, decode]
    rw [fromCut_asCut]
    rfl
theorem encode_injective (q t : RootCut B) (h : encode q = encode t) : q = t := by
  have eq := congrArg decode h
  simpa only [decode_encode, Option.some.injEq] using eq

noncomputable def branchRotate (S : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (s : Sign) (q : State B) : RootCut B :=
  (q.root, rotate (MarkedBlock S D r s q.root) q.asCut)
theorem branchRotate_spec (S U T : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (s : Sign) (am : RootAmalgam S U T r) (q : State B)
    (good : Good S D r s q) (bad : ¬ Supports T D r q.root q.cut.prefixList) :
    let out := branchRotate S D r s q
    (out.1 :: out.2.word).Perm D.vertices ∧
    ¬ Supports U D r out.1 out.2.initialSegment ∧
    (out.2.initialSegment ≠ [] → EndMark D s out.1 out.2.initialSegment) := by
  let P := MarkedBlock S D r s q.root
  have supported : P q.asCut.initialSegment := ⟨⟨q.cut.before, q.cut.marker, rfl, good.1.2⟩, good.2⟩
  have tailDistinct : q.cut.word.Nodup :=
    (List.nodup_cons.mp (good.1.1.nodup_iff.mpr D.vertices_nodup)).2
  have preDistinct : q.asCut.initialSegment.Nodup :=
    List.Sublist.nodup (List.sublist_append_left q.asCut.initialSegment q.asCut.suffix)
      (by change q.asCut.word.Nodup; simpa using tailDistinct)
  have comp : GluingCompatible P (Supports U D r q.root) (Supports T D r q.root) := by
    intro a b distinct hs hu
    exact supports_glue S U T D r am q.root a b distinct hs.2 hu
  refine ⟨?_, rotate_avoids_second P _ _ comp q.asCut preDistinct supported bad, ?_⟩
  · exact ((rotate_word_perm P q.asCut).cons q.root).trans
      (by simpa only [State.word, State.asCut_word] using good.1.1)
  · intro nonempty
    have mark : EndMark D s q.root
        (q.asCut.initialSegment.take (firstIndex P q.asCut.initialSegment) ++
          q.asCut.initialSegment.drop (firstIndex P q.asCut.initialSegment)) := by
      simpa only [List.take_append_drop] using supported.1
    exact endMark_suffix D s q.root _ _ mark nonempty
def BranchSource (S T : FiniteDigraph A) (D : FiniteDigraph B) (r : A) (s : Sign) :=
  {q // Good S D r s q ∧ ¬ Supports T D r q.root q.cut.prefixList}

def BranchTarget (U : FiniteDigraph A) (D : FiniteDigraph B) (r : A) (s : Sign) :=
  Sum {q // Valid D s q ∧ ¬ Supports U D r q.root q.cut.prefixList}
    {word : List B // word.Perm D.vertices}
noncomputable def branchMap (S U T : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (s : Sign) (am : RootAmalgam S U T r) (q : BranchSource S T D r s) :
    BranchTarget U D r s := by
  classical
  let out := branchRotate S D r s q.val
  have spec := branchRotate_spec S U T D r s am q.val q.property.1 q.property.2
  exact if empty : out.2.initialSegment = [] then
    Sum.inr ⟨out.1 :: out.2.word, spec.1⟩
  else Sum.inl ⟨fromCut out.1 out.2 empty, by
    have mark := spec.2.2 empty
    obtain ⟨before, z, hz, adj⟩ := mark
    have last_aux : ∀ (block : List B) (hn : block ≠ []), block = before ++ [z] →
        block.getLast hn = z := by
      intro block hn h; subst block; exact List.getLast_concat
    have last : out.2.initialSegment.getLast empty = z := last_aux _ empty hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa only [fromCut_word] using spec.1
    · change D.Adj s out.1 (out.2.initialSegment.getLast empty)
      rw [last]; exact adj
    · change ¬ Supports U D r out.1 (fromCut out.1 out.2 empty).cut.prefixList
      rw [fromCut_prefix]; exact spec.2.1⟩
theorem branchMap_encode (S U T : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (s : Sign) (am : RootAmalgam S U T r) (q : BranchSource S T D r s) :
    Sum.map Subtype.val Subtype.val (branchMap S U T D r s am q) =
      encode (branchRotate S D r s q.val) := by
  classical
  unfold branchMap encode
  split <;> simp_all
theorem branchMap_injective (S U T : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (s : Sign) (am : RootAmalgam S U T r) (q t : BranchSource S T D r s)
    (same : branchMap S U T D r s am q = branchMap S U T D r s am t) : q = t := by
  have enc := congrArg (Sum.map Subtype.val Subtype.val) same
  rw [branchMap_encode, branchMap_encode] at enc
  have eq := encode_injective _ _ enc
  have roots : q.val.root = t.val.root := congrArg Prod.fst eq
  have cuts := congrArg Prod.snd eq
  have qs : MarkedBlock S D r s q.val.root q.val.asCut.initialSegment :=
    ⟨⟨q.val.cut.before, q.val.cut.marker, rfl, q.property.1.1.2⟩, q.property.1.2⟩
  have ts : MarkedBlock S D r s q.val.root t.val.asCut.initialSegment := by
    rw [roots]
    exact ⟨⟨t.val.cut.before, t.val.cut.marker, rfl, t.property.1.1.2⟩, t.property.1.2⟩
  have sameCuts := rotate_injective_on_support (MarkedBlock S D r s q.val.root)
    q.val.asCut t.val.asCut qs ts (by simpa only [branchRotate, roots] using cuts)
  exact Subtype.ext (State.asCut_injective q.val t.val roots sameCuts)
theorem signed_branch_count (S U T : FiniteDigraph A) (D : FiniteDigraph B)
    (r : A) (s : Sign) (am : RootAmalgam S U T r) :
    R S D r s + R U D r s ≤ M D s + Q D + R T D r s := by
  let base := validListing D s
  let ps := fun q : State B => Supports S D r q.root q.cut.prefixList
  let pu := fun q : State B => Supports U D r q.root q.cut.prefixList
  let pt := fun q : State B => Supports T D r q.root q.cut.prefixList
  have incl : ∀ q, Valid D s q → pt q → ps q := by
    intro q _ h
    exact supports_restrict S T D r q.root q.cut.prefixList
      (fun a ha => (am.vertices_union a).mpr (Or.inl ha))
      (fun a b h => (am.arcs_union a b).mpr (Or.inl h)) h
  have split := base.restrict_card_split ps pt incl
  have complement := base.restrict_card_complement pu
  have bound := ListingFor.card_le_add_of_injection
    ((goodListing S D r s).restrict (fun q => ¬ pt q))
    (base.restrict (fun q => ¬ pu q)) (orderingUniverse D.vertices)
    (branchMap S U T D r s am) (branchMap_injective S U T D r s am)
  have sameCount : ((goodListing S D r s).restrict (fun q => ¬ pt q)).card =
      (base.restrict (fun q => ps q ∧ ¬ pt q)).card := by
    apply ListingFor.card_eq_of_iff
    intro q; change ((Valid D s q ∧ ps q) ∧ ¬ pt q) ↔ (Valid D s q ∧ ps q ∧ ¬ pt q)
    exact and_assoc
  rw [sameCount] at bound
  change (base.restrict ps).card + (base.restrict pu).card ≤
    base.card + (orderingUniverse D.vertices).card + (base.restrict pt).card
  omega
end OMA.AntidirectedDensity

-- Normalization

namespace OMA.AntidirectedDensity

universe u
variable {B : Type u}

noncomputable def remaining (D : FiniteDigraph B) (e : B × B) : List B := by
  classical
  exact (D.vertices.erase e.1).erase e.2
theorem arc_frame (D : FiniteDigraph B) (e : B × B) (he : e ∈ D.arcs) :
    (e.1 :: e.2 :: remaining D e).Perm D.vertices := by
  classical
  have endpoints := D.endpoints e.1 e.2 he
  have different : e.2 ≠ e.1 := by
    intro eq
    exact D.loopless e.1 (by simpa only [eq] using (show (e.1, e.2) ∈ D.arcs from he))
  have second : e.2 ∈ D.vertices.erase e.1 :=
    (List.mem_erase_of_ne different).mpr endpoints.2
  exact ((List.perm_cons_erase second).symm.cons e.1).trans
    (List.perm_cons_erase endpoints.1).symm
theorem remaining_nodup (D : FiniteDigraph B) (e : B × B) : (remaining D e).Nodup := by
  classical
  exact (D.vertices_nodup.erase _).erase _

theorem remaining_length (D : FiniteDigraph B) (e : B × B) (he : e ∈ D.arcs) :
    (remaining D e).length + 2 = D.vertices.length := by
  have h := (arc_frame D e he).length_eq
  simp only [List.length_cons] at h
  omega

def arcListing (D : FiniteDigraph B) : ListingFor (fun e => e ∈ D.arcs) :=
  ⟨D.arcs, D.arcs_nodup, fun _ => Iff.rfl⟩
noncomputable def arcCuts (D : FiniteDigraph B) :=
  (arcListing D).fiber (fun e => cutUniverse (remaining D e))
noncomputable def populationEncode (D : FiniteDigraph B) (q : {q // Valid D .plus q}) :
    {p : (B × B) × Cut B // p.1 ∈ D.arcs ∧ p.2.word.Perm (remaining D p.1)} := by
  let e := (q.val.root, q.val.cut.marker)
  let cut : Cut B := ⟨q.val.cut.before, q.val.cut.after⟩
  have moved : (e.1 :: e.2 :: cut.word).Perm D.vertices :=
    (List.perm_middle.symm.cons q.val.root).trans q.property.1
  have compare := moved.trans (arc_frame D e q.property.2).symm
  exact ⟨(e, cut), q.property.2, compare.cons_inv.cons_inv⟩
def populationDecode (D : FiniteDigraph B)
    (p : {p : (B × B) × Cut B // p.1 ∈ D.arcs ∧ p.2.word.Perm (remaining D p.1)}) :
    {q // Valid D .plus q} := by
  let q : State B := ⟨p.val.1.1, ⟨p.val.2.initialSegment, p.val.1.2, p.val.2.suffix⟩⟩
  refine ⟨q, ?_, p.property.1⟩
  exact (List.perm_middle.cons p.val.1.1).trans
    ((p.property.2.cons p.val.1.2).cons p.val.1.1 |>.trans (arc_frame D p.val.1 p.property.1))
theorem populationDecode_encode (D : FiniteDigraph B) (q : {q // Valid D .plus q}) :
    populationDecode D (populationEncode D q) = q := by
  apply Subtype.ext
  rfl

theorem populationEncode_decode (D : FiniteDigraph B)
    (p : {p : (B × B) × Cut B // p.1 ∈ D.arcs ∧ p.2.word.Perm (remaining D p.1)}) :
    populationEncode D (populationDecode D p) = p := by
  apply Subtype.ext
  rfl
/-- There is exactly one marked state for each arc, ordering of its other vertices,
and insertion cut. No division or positive-density assumption enters this count. -/
theorem population_normalization (D : FiniteDigraph B) (s : Sign) :
    M D s = D.arcs.length * factorial (D.vertices.length - 1) := by
  have plus : M D .plus = D.arcs.length * factorial (D.vertices.length - 1) := by
    have eq := (validListing D .plus).card_eq_of_bijection (arcCuts D)
      (populationEncode D)
      (fun q t h => by
        have h' := congrArg (populationDecode D) h
        simpa only [populationDecode_encode] using h')
      (fun p => ⟨populationDecode D p, populationEncode_decode D p⟩)
    rw [arcCuts, ListingFor.fiber_card] at eq
    have count := sumOn_constant D.arcs
      (fun e => (cutUniverse (remaining D e)).card) (factorial (D.vertices.length - 1)) (by
        intro e he
        rw [cutUniverse_card_factorial _ (remaining_nodup D e)]
        have h := remaining_length D e he
        congr 1
        omega)
    exact eq.trans count
  cases s with
  | plus => exact plus
  | minus => exact (signed_population_eq D .minus).trans plus
theorem order_normalization (D : FiniteDigraph B) : Q D = factorial D.vertices.length :=
  orderingUniverse_card_factorial D.vertices D.vertices_nodup
theorem population_density_cancel (D : FiniteDigraph B) (s : Sign) (k : Nat)
    (bound : M D s ≤ k * Q D) : D.arcs.length ≤ k * D.vertices.length := by
  by_cases empty : D.vertices.length = 0
  · have noArc : D.arcs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      have present := (D.endpoints e.1 e.2 he).1
      have pos := List.length_pos_of_mem present
      omega
    simp [noArc]
  · have size : D.vertices.length = (D.vertices.length - 1) + 1 := by omega
    rw [population_normalization, order_normalization, size, factorial] at bound
    have bound' : D.arcs.length * factorial (D.vertices.length - 1) ≤
        (k * D.vertices.length) * factorial (D.vertices.length - 1) := by
      simpa only [Nat.add_sub_cancel, ← size, Nat.mul_assoc] using bound
    exact Nat.le_of_mul_le_mul_right bound' (factorial_positive (D.vertices.length - 1))
end OMA.AntidirectedDensity

-- RootedTree

namespace OMA.AntidirectedDensity

universe u v
variable {A : Type u} {B : Type v}

structure SingleArc (T : FiniteDigraph A) (r p : A) (s : Sign) : Prop where
  different : r ≠ p
  vertices : ∀ a, a ∈ T.vertices ↔ a = r ∨ a = p
  arcs : ∀ a b, T.Arc a b ↔
    (s = .plus ∧ a = r ∧ b = p) ∨ (s = .minus ∧ a = p ∧ b = r)
theorem singleArc_good (T : FiniteDigraph A) (D : FiniteDigraph B)
    (r p : A) (s : Sign) (one : SingleArc T r p s)
    (q : State B) (valid : Valid D s q) : Good T D r s q := by
  classical
  let f := fun a => if a = r then q.root else q.cut.marker
  have atRoot : f r = q.root := by simp [f]
  have atOther : f p = q.cut.marker := by simp [f, Ne.symm one.different]
  have different : q.root ≠ q.cut.marker := by
    intro eq
    have h : D.Adj s q.root q.root := by simpa only [← eq] using valid.2
    cases s <;> exact D.loopless q.root h
  refine ⟨valid, { toFun := f, maps_vertices := ?_, injective := ?_, maps_arcs := ?_ }, atRoot, ?_⟩
  · intro a ha
    rcases (one.vertices a).mp ha with eq | eq
    · rw [eq, atRoot]; exact (adj_endpoints D s valid.2).1
    · rw [eq, atOther]; exact (adj_endpoints D s valid.2).2
  · intro a ha b hb eq
    rcases (one.vertices a).mp ha with ar | ap <;>
      rcases (one.vertices b).mp hb with br | bp
    · exact ar.trans br.symm
    · exact False.elim (different (by simpa only [ar, bp, atRoot, atOther] using eq))
    · exact False.elim (different (by simpa only [ap, br, atRoot, atOther] using eq.symm))
    · exact ap.trans bp.symm
  · intro a b hab
    rcases (one.arcs a b).mp hab with ⟨sign, ar, bp⟩ | ⟨sign, ap, br⟩
    · rw [ar, bp, atRoot, atOther]; simpa only [sign, FiniteDigraph.Adj] using valid.2
    · rw [ap, br, atOther, atRoot]; simpa only [sign, FiniteDigraph.Adj] using valid.2
  · intro a ha
    change f a ∈ q.root :: q.cut.prefixList
    rcases (one.vertices a).mp ha with eq | eq
    · simp [eq, atRoot]
    · simp [eq, atOther, MarkedCut.prefixList]
theorem singleArc_count (T : FiniteDigraph A) (D : FiniteDigraph B)
    (r p : A) (s : Sign) (one : SingleArc T r p s) : R T D r s = M D s :=
  ListingFor.card_eq_of_iff (goodListing T D r s) (validListing D s)
    (fun q => ⟨fun h => h.1, singleArc_good T D r p s one q⟩)
/-- A rooted, nontrivial antidirected tree, constructed from an edge by
adding a new leaf root or identifying roots of disjoint rooted branches.
The index is the number of vertices minus two, not an assumed density bound. -/
inductive RootedTree : FiniteDigraph A → A → Sign → Nat → Prop where
  | edge (T : FiniteDigraph A) (r p : A) (s : Sign) (one : SingleArc T r p s) :
      RootedTree T r s 0
  | leaf (S T : FiniteDigraph A) (p l : A) (s : Sign) (k : Nat)
      (built : RootedTree S p s.flip k) (ext : LeafExtension S T p l s) :
      RootedTree T l s (k + 1)
  | branch (S U T : FiniteDigraph A) (r : A) (s : Sign) (i j : Nat)
      (first : RootedTree S r s i) (second : RootedTree U r s j)
      (am : RootAmalgam S U T r) : RootedTree T r s (i + j + 1)
theorem length_eq_of_membership (a b : List A) (ha : a.Nodup) (hb : b.Nodup)
    (same : ∀ x, x ∈ a ↔ x ∈ b) : a.length = b.length :=
  Nat.le_antisymm (nodup_length_le_of_subset a b ha (fun x h => (same x).mp h))
    (nodup_length_le_of_subset b a hb (fun x h => (same x).mpr h))
theorem leaf_vertex_count (S T : FiniteDigraph A) (p l : A) (s : Sign)
    (ext : LeafExtension S T p l s) : T.vertices.length = S.vertices.length + 1 := by
  have h := length_eq_of_membership T.vertices (l :: S.vertices) T.vertices_nodup
    (List.nodup_cons.mpr ⟨ext.fresh, S.vertices_nodup⟩) (by
      intro a; simp only [ext.vertices a, List.mem_cons, or_comm])
  simpa using h
theorem branch_vertex_count (S U T : FiniteDigraph A) (r : A) (am : RootAmalgam S U T r) :
    T.vertices.length + 1 = S.vertices.length + U.vertices.length := by
  classical
  have nd : (S.vertices ++ U.vertices.erase r).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨S.vertices_nodup, U.vertices_nodup.erase r, ?_⟩
    intro a ha b hb eq
    have ub := U.vertices_nodup.mem_erase_iff.mp hb
    have root := (am.vertices_intersection b).mp ⟨eq ▸ ha, ub.2⟩
    exact ub.1 root
  have count := length_eq_of_membership T.vertices (S.vertices ++ U.vertices.erase r)
    T.vertices_nodup nd (by
      intro a
      rw [am.vertices_union, List.mem_append, U.vertices_nodup.mem_erase_iff]
      constructor
      · rintro (hs | hu)
        · exact Or.inl hs
        · by_cases h : a = r
          · exact Or.inl (h ▸ am.first_root)
          · exact Or.inr ⟨h, hu⟩
      · rintro (hs | ⟨_, hu⟩)
        · exact Or.inl hs
        · exact Or.inr hu)
  have erased := List.length_erase_of_mem am.second_root
  have positive := List.length_pos_of_mem am.second_root
  simp only [List.length_append] at count
  omega
theorem RootedTree.vertex_count {T : FiniteDigraph A} {r : A} {s : Sign} {k : Nat}
    (tree : RootedTree T r s k) : T.vertices.length = k + 2 := by
  induction tree with
  | edge T r p s one =>
    have h := length_eq_of_membership T.vertices [r, p] T.vertices_nodup
      (by simp [one.different]) (by intro a; simp [one.vertices])
    simpa using h
  | leaf S T p l s k built ext ih => rw [leaf_vertex_count S T p l s ext, ih]
  | branch S U T r s i j first second am ihs ihu =>
    have count := branch_vertex_count S U T r am
    omega
theorem rooted_master {T : FiniteDigraph A} {r : A} {s : Sign} {k : Nat}
    (tree : RootedTree T r s k) (D : FiniteDigraph B) : M D s ≤ R T D r s + k * Q D := by
  induction tree with
  | edge T r p s one => rw [singleArc_count T D r p s one]; simp
  | leaf S T p l s k built ext ih =>
    have transfer := signed_leaf_count S T D p l s ext
    have same := signed_population_eq D s
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | branch S U T r s i j first second am ihs ihu =>
    have transfer := signed_branch_count S U T D r s am
    simp only [Nat.add_mul, Nat.one_mul]
    omega
/-- Density bound for the explicit rooted-tree construction above. -/
theorem antidirected_density {T : FiniteDigraph A} {r : A} {s : Sign} {k : Nat}
    (tree : RootedTree T r s k) (D : FiniteDigraph B)
    (free : ¬ Nonempty (Embedding T D)) :
    D.arcs.length ≤ (T.vertices.length - 2) * D.vertices.length := by
  have bound := rooted_master tree D
  rw [free_support_empty T D r s free, Nat.zero_add] at bound
  have result := population_density_cancel D s k bound
  simpa only [tree.vertex_count, Nat.add_sub_cancel] using result
theorem antidirected_contains_tree {T : FiniteDigraph A} {r : A} {s : Sign} {k : Nat}
    (tree : RootedTree T r s k) (D : FiniteDigraph B)
    (dense : (T.vertices.length - 2) * D.vertices.length < D.arcs.length) :
    Nonempty (Embedding T D) := by
  classical
  by_cases existsCopy : Nonempty (Embedding T D)
  · exact existsCopy
  · have bound := antidirected_density tree D existsCopy
    omega

end OMA.AntidirectedDensity

-- GraphStructure

namespace OMA.AntidirectedDensity
universe u
variable {A : Type u}

/-- The ordinary undirected adjacency relation, forgetting arc directions. -/
def FiniteDigraph.UAdj (G : FiniteDigraph A) (a b : A) : Prop :=
  G.Arc a b ∨ G.Arc b a
instance [DecidableEq A] (G : FiniteDigraph A) (a b : A) : Decidable (G.UAdj a b) :=
  inferInstanceAs (Decidable ((a,b) ∈ G.arcs ∨ (b,a) ∈ G.arcs))



theorem uadj_symm (G : FiniteDigraph A) {a b : A} (h : G.UAdj a b) : G.UAdj b a := h.elim Or.inr Or.inl
theorem uadj_mem (G : FiniteDigraph A) {a b : A} (h : G.UAdj a b) :
    a ∈ G.vertices ∧ b ∈ G.vertices := by
  rcases h with h | h
  · exact G.endpoints a b h
  · exact (G.endpoints b a h).symm

theorem uadj_ne (G : FiniteDigraph A) {a b : A} (h : G.UAdj a b) : a ≠ b := by
  intro eq; subst b; rcases h with h | h <;> exact G.loopless a h
/-- Existence of a finite walk, with zero-edge walks allowed. -/
inductive Reach (E : A → A → Prop) : A → A → Prop where
  | refl (a) : Reach E a a
  | tail {a b c} : Reach E a b → E b c → Reach E a c

theorem Reach.trans {E : A → A → Prop} {a b c : A}
    (h : Reach E a b) (g : Reach E b c) : Reach E a c := by
  induction g with
  | refl => exact h
  | tail _ edge ih => exact .tail ih edge
theorem Reach.mono {E F : A → A → Prop} {a b : A}
    (h : Reach E a b) (sub : ∀ x y, E x y → F x y) : Reach F a b := by
  induction h with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih (sub _ _ edge)

theorem Reach.symm {E : A → A → Prop} (sym : ∀ x y, E x y → E y x)
    {a b : A} (h : Reach E a b) : Reach E b a := by
  induction h with
  | refl => exact .refl _
  | tail _ edge ih => exact (Reach.tail (.refl _) (sym _ _ edge)).trans ih
/-- Delete one undirected edge, in both directions, from adjacency. -/
def WithoutEdge (G : FiniteDigraph A) (r p a b : A) : Prop :=
  G.UAdj a b ∧ ¬ ((a = r ∧ b = p) ∨ (a = p ∧ b = r))

theorem withoutEdge_symm (G : FiniteDigraph A) (r p a b : A)
    (h : WithoutEdge G r p a b) : WithoutEdge G r p b a := by
  refine ⟨uadj_symm G h.1, ?_⟩
  rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
  · exact h.2 (Or.inr ⟨h₂,h₁⟩)
  · exact h.2 (Or.inl ⟨h₂,h₁⟩)
/-- Ordinary connectedness on the listed vertex set. -/
def UnderlyingConnected (G : FiniteDigraph A) : Prop :=
  ∀ a, a ∈ G.vertices → ∀ b, b ∈ G.vertices → Reach G.UAdj a b

/-- Cycle exclusion in edge-bypass form: no edge has an alternate walk
between its endpoints after that edge is removed. This is independent of
any tree construction, vertex-count identity, or density inequality. -/
def UnderlyingAcyclic (G : FiniteDigraph A) : Prop :=
  ∀ a b, G.UAdj a b → ¬ Reach (WithoutEdge G a b) a b
/-- A nontrivial conventional antidirected tree, not a recursive certificate. -/
structure ConventionalTree (G : FiniteDigraph A) : Prop where
  nontrivial : 2 ≤ G.vertices.length
  antidirected : Antidirected G
  connected : UnderlyingConnected G
  acyclic : UnderlyingAcyclic G
noncomputable def induced (G : FiniteDigraph A) (P : A → Prop) : FiniteDigraph A := by
  classical
  exact {
    vertices := G.vertices.filter (fun a => decide (P a))
    arcs := G.arcs.filter (fun ab => decide (P ab.1 ∧ P ab.2))
    vertices_nodup := G.vertices_nodup.filter _
    arcs_nodup := G.arcs_nodup.filter _
    endpoints := by
      intro a b h
      have z : (a,b) ∈ G.arcs ∧ P a ∧ P b := by simpa using h
      have m := G.endpoints a b z.1
      simpa using And.intro (And.intro m.1 z.2.1) (And.intro m.2 z.2.2)
    loopless := by intro a h; exact G.loopless a (List.mem_filter.mp h).1 }
@[simp] theorem induced_mem (G : FiniteDigraph A) (P : A → Prop) (a : A) :
    a ∈ (induced G P).vertices ↔ a ∈ G.vertices ∧ P a := by
  classical
  simp [induced]

@[simp] theorem induced_arc (G : FiniteDigraph A) (P : A → Prop) (a b : A) :
    (induced G P).Arc a b ↔ G.Arc a b ∧ P a ∧ P b := by
  classical
  simp [induced, FiniteDigraph.Arc]
@[simp] theorem induced_uadj (G : FiniteDigraph A) (P : A → Prop) (a b : A) :
    (induced G P).UAdj a b ↔ G.UAdj a b ∧ P a ∧ P b := by
  simp only [FiniteDigraph.UAdj, induced_arc]
  constructor
  · rintro (⟨h,ha,hb⟩ | ⟨h,hb,ha⟩)
    · exact ⟨Or.inl h,ha,hb⟩
    · exact ⟨Or.inr h,ha,hb⟩
  · rintro ⟨h,ha,hb⟩; exact h.elim (fun h => Or.inl ⟨h,ha,hb⟩) (fun h => Or.inr ⟨h,hb,ha⟩)
theorem induced_acyclic (G : FiniteDigraph A) (P : A → Prop)
    (acyclic : UnderlyingAcyclic G) : UnderlyingAcyclic (induced G P) := by
  intro a b hab path
  apply acyclic a b ((induced_uadj G P a b).mp hab).1
  exact path.mono (fun x y h => ⟨((induced_uadj G P x y).mp h.1).1, h.2⟩)
theorem induced_shorter (G : FiniteDigraph A) (P : A → Prop) (v : A)
    (mem : v ∈ G.vertices) (excluded : ¬ P v) : (induced G P).vertices.length < G.vertices.length := by
  classical
  have sub : List.Sublist (induced G P).vertices G.vertices := List.filter_sublist
  have le := sub.length_le
  by_cases lt : (induced G P).vertices.length < G.vertices.length
  · exact lt
  · have eq := sub.eq_of_length (by omega)
    have m : v ∈ (induced G P).vertices := eq.symm ▸ mem
    exact False.elim (excluded ((induced_mem G P v).mp m).2)
/-- The two endpoints of an edge separate its two walk-components. -/
theorem cut_disjoint (G : FiniteDigraph A) (r p : A) (edge : G.UAdj r p)
    (acyclic : UnderlyingAcyclic G) (x : A)
    (left : Reach (WithoutEdge G r p) r x) (right : Reach (WithoutEdge G r p) p x) : False :=
  acyclic r p edge (left.trans (right.symm (withoutEdge_symm G r p)))
theorem cut_cover (G : FiniteDigraph A) (r p : A) {x : A}
    (path : Reach G.UAdj r x) :
    Reach (WithoutEdge G r p) r x ∨ Reach (WithoutEdge G r p) p x := by
  classical
  induction path with
  | refl => exact Or.inl (.refl _)
  | @tail b c h adj ih =>
    by_cases removed : (b = r ∧ c = p) ∨ (b = p ∧ c = r)
    · rcases removed with ⟨_,eq⟩ | ⟨_,eq⟩
      · subst c; exact Or.inr (.refl _)
      · subst c; exact Or.inl (.refl _)
    · exact ih.elim (fun z => Or.inl (.tail z ⟨adj,removed⟩)) (fun z => Or.inr (.tail z ⟨adj,removed⟩))
theorem component_path (G : FiniteDigraph A) (r p v : A) {x : A}
    (path : Reach (WithoutEdge G r p) v x) :
    Reach (induced G (Reach (WithoutEdge G r p) v)).UAdj v x := by
  induction path with
  | refl => exact .refl _
  | @tail b c h adj ih =>
    exact .tail ih ((induced_uadj _ _ _ _).mpr ⟨adj.1,h,.tail h adj⟩)
theorem component_connected (G : FiniteDigraph A) (r p v : A) :
    UnderlyingConnected (induced G (Reach (WithoutEdge G r p) v)) := by
  intro a ha b hb
  have pa := component_path G r p v ((induced_mem _ _ _).mp ha).2
  have pb := component_path G r p v ((induced_mem _ _ _).mp hb).2
  exact (pa.symm (fun _ _ h => uadj_symm _ h)).trans pb
theorem connected_neighbor (G : FiniteDigraph A) (conn : UnderlyingConnected G)
    (size : 2 ≤ G.vertices.length) (r : A) (hr : r ∈ G.vertices) : ∃ p, G.UAdj r p := by
  classical
  by_cases existsEdge : ∃ p, G.UAdj r p
  · exact existsEdge
  · have all : ∀ x, x ∈ G.vertices → x = r := by
      intro x hx
      have path := conn r hr x hx
      induction path with
      | refl => rfl
      | @tail b c h edge ih =>
        exact False.elim (existsEdge ⟨c, (ih (uadj_mem G edge).1) ▸ edge⟩)
    have bound := nodup_length_le_of_subset G.vertices [r] G.vertices_nodup
      (fun x hx => by simp [all x hx])
    simp only [List.length_singleton] at bound
    omega
theorem colored_edge (G : FiniteDigraph A) (c : A → Sign)
    (color : ∀ a b, G.Arc a b → c a = .plus ∧ c b = .minus)
    {a b : A} (h : G.UAdj a b) : G.Adj (c a) a b ∧ c b = (c a).flip := by
  rcases h with h | h
  · obtain ⟨ha,hb⟩ := color a b h
    simp only [ha, hb, FiniteDigraph.Adj, Sign.flip]
    exact ⟨h,True.intro⟩
  · obtain ⟨hb,ha⟩ := color b a h
    simp only [ha, hb, FiniteDigraph.Adj, Sign.flip]
    exact ⟨h,True.intro⟩
theorem single_of_two (G : FiniteDigraph A) (r p : A) (c : A → Sign)
    (color : ∀ a b, G.Arc a b → c a = .plus ∧ c b = .minus)
    (edge : G.UAdj r p) (vertices : ∀ a, a ∈ G.vertices ↔ a = r ∨ a = p) :
    SingleArc G r p (c r) := by
  have directed := (colored_edge G c color edge).1
  refine ⟨uadj_ne G edge, vertices, ?_⟩
  intro a b
  constructor
  · intro h
    rcases (vertices a).mp (G.endpoints a b h).1 with ar | ap <;>
      rcases (vertices b).mp (G.endpoints a b h).2 with br | bp
    · exact False.elim (G.loopless r (by simpa [FiniteDigraph.Arc, ar, br] using h))
    · exact Or.inl ⟨by simpa [ar] using (color a b h).1,ar,bp⟩
    · exact Or.inr ⟨by simpa [br] using (color a b h).2,ap,br⟩
    · exact False.elim (G.loopless p (by simpa [FiniteDigraph.Arc, ap, bp] using h))
  · rintro (⟨sign,rfl,rfl⟩ | ⟨sign,rfl,rfl⟩)
    · simpa [sign, FiniteDigraph.Adj] using directed
    · simpa [sign, FiniteDigraph.Adj] using directed
theorem RootedTree.transport {G : FiniteDigraph A} {r : A} {s : Sign} {k : Nat}
    (built : RootedTree G r s k) (H : FiniteDigraph A)
    (vertices : ∀ a, a ∈ H.vertices ↔ a ∈ G.vertices)
    (arcs : ∀ a b, H.Arc a b ↔ G.Arc a b) : RootedTree H r s k := by
  cases built with
  | edge G r p s one =>
    exact .edge H r p s ⟨one.different, fun a => (vertices a).trans (one.vertices a),
      fun a b => (arcs a b).trans (one.arcs a b)⟩
  | leaf S G p l s k old ext =>
    exact .leaf S H p _ s k old ⟨ext.old_root, ext.fresh,
      fun a => (vertices a).trans (ext.vertices a), fun a b => (arcs a b).trans (ext.arcs a b)⟩
  | branch S U G r s i j first second am =>
    exact .branch S U H r s i j first second ⟨am.first_root, am.second_root,
      fun a => (vertices a).trans (am.vertices_union a), am.vertices_intersection,
      fun a b => (arcs a b).trans (am.arcs_union a b)⟩
theorem cut_cross (G : FiniteDigraph A) (r p : A) (edge : G.UAdj r p)
    (acyclic : UnderlyingAcyclic G) {a b : A}
    (left : Reach (WithoutEdge G r p) r a) (right : Reach (WithoutEdge G r p) p b)
    (adj : G.UAdj a b) : a = r ∧ b = p := by
  classical
  by_cases removed : (a = r ∧ b = p) ∨ (a = p ∧ b = r)
  · rcases removed with h | ⟨eq,_⟩
    · exact h
    · exact False.elim (cut_disjoint G r p edge acyclic p (eq ▸ left) (.refl _))
  · exact False.elim (cut_disjoint G r p edge acyclic b (.tail left ⟨adj,removed⟩) right)
theorem cut_leaf_extension (G : FiniteDigraph A) (r p : A) (c : A → Sign)
    (color : ∀ a b, G.Arc a b → c a = .plus ∧ c b = .minus)
    (edge : G.UAdj r p) (acyclic : UnderlyingAcyclic G) :
    LeafExtension (induced G (Reach (WithoutEdge G r p) p))
      (induced G (fun x => x = r ∨ Reach (WithoutEdge G r p) p x)) p r (c r) := by
  have hr := (uadj_mem G edge).1
  have hp := (uadj_mem G edge).2
  have directed := (colored_edge G c color edge).1
  have notRight : ¬ Reach (WithoutEdge G r p) p r :=
    fun h => cut_disjoint G r p edge acyclic r (.refl _) h
  constructor
  · exact (induced_mem _ _ _).mpr ⟨hp,.refl _⟩
  · intro h; exact notRight ((induced_mem _ _ _).mp h).2
  · intro a
    simp only [induced_mem]
    constructor
    · rintro ⟨h,eq | right⟩
      · exact Or.inr eq
      · exact Or.inl ⟨h,right⟩
    · rintro (⟨h,right⟩ | rfl)
      · exact ⟨h,Or.inr right⟩
      · exact ⟨hr,Or.inl rfl⟩
  · intro a b
    simp only [induced_arc]
    constructor
    · rintro ⟨hab,(ar | ha),(br | hb)⟩
      · exact False.elim (G.loopless r (by simpa [FiniteDigraph.Arc, ar, br] using hab))
      · have eq := (cut_cross G r p edge acyclic (ar.symm ▸ Reach.refl r) hb (Or.inl hab)).2
        exact Or.inr (Or.inl ⟨by simpa [ar] using (color a b hab).1,ar,eq⟩)
      · have eq := (cut_cross G r p edge acyclic (br.symm ▸ Reach.refl r) ha (Or.inr hab)).2
        exact Or.inr (Or.inr ⟨by simpa [br] using (color a b hab).2,eq,br⟩)
      · exact Or.inl ⟨hab,ha,hb⟩
    · rintro (⟨hab,ha,hb⟩ | ⟨sign,rfl,rfl⟩ | ⟨sign,rfl,rfl⟩)
      · exact ⟨hab,Or.inr ha,Or.inr hb⟩
      · exact ⟨by simpa [sign, FiniteDigraph.Adj] using directed, Or.inl rfl, Or.inr (.refl _)⟩
      · exact ⟨by simpa [sign, FiniteDigraph.Adj] using directed, Or.inr (.refl _), Or.inl rfl⟩
theorem cut_amalgam (G : FiniteDigraph A) (r p : A) (edge : G.UAdj r p)
    (conn : UnderlyingConnected G) (acyclic : UnderlyingAcyclic G) :
    RootAmalgam (induced G (Reach (WithoutEdge G r p) r))
      (induced G (fun x => x = r ∨ Reach (WithoutEdge G r p) p x)) G r := by
  classical
  have hr := (uadj_mem G edge).1
  have cover : ∀ x, x ∈ G.vertices →
      Reach (WithoutEdge G r p) r x ∨ Reach (WithoutEdge G r p) p x :=
    fun x hx => cut_cover G r p (conn r hr x hx)
  constructor
  · exact (induced_mem _ _ _).mpr ⟨hr,.refl _⟩
  · exact (induced_mem _ _ _).mpr ⟨hr,Or.inl rfl⟩
  · intro a
    simp only [induced_mem]
    constructor
    · intro ha
      exact (cover a ha).elim (fun h => Or.inl ⟨ha,h⟩) (fun h => Or.inr ⟨ha,Or.inr h⟩)
    · rintro (h | h) <;> exact h.1
  · intro a
    simp only [induced_mem]
    constructor
    · rintro ⟨⟨_,left⟩,⟨_,eq | right⟩⟩
      · exact eq
      · exact False.elim (cut_disjoint G r p edge acyclic a left right)
    · rintro rfl; exact ⟨⟨hr,.refl _⟩,⟨hr,Or.inl rfl⟩⟩
  · intro a b
    simp only [induced_arc]
    constructor
    · intro hab
      rcases cover a (G.endpoints a b hab).1 with la | ra <;>
        rcases cover b (G.endpoints a b hab).2 with lb | rb
      · exact Or.inl ⟨hab,la,lb⟩
      · have eq := (cut_cross G r p edge acyclic la rb (Or.inl hab)).1
        exact Or.inr ⟨hab,Or.inl eq,Or.inr rb⟩
      · have eq := (cut_cross G r p edge acyclic lb ra (Or.inr hab)).1
        exact Or.inr ⟨hab,Or.inr ra,Or.inl eq⟩
      · exact Or.inr ⟨hab,Or.inr ra,Or.inr rb⟩
    · rintro (h | h) <;> exact h.1
end OMA.AntidirectedDensity

-- TreeBridge

namespace OMA.AntidirectedDensity
universe u v
variable {A : Type u} {B : Type v}

theorem unique_mem_of_short (xs : List A) (size : xs.length ≤ 1) (p : A) (hp : p ∈ xs)
    (a : A) (ha : a ∈ xs) : a = p := by
  cases xs with
  | nil => simp at hp
  | cons x rest =>
    cases rest with
    | nil => simp only [List.mem_singleton] at hp ha; exact ha.trans hp.symm
    | cons y rest => simp only [List.length_cons] at size; omega
/-- Every listed vertex can be used as root, with its actual source/sink sign.
The only graph hypotheses are connectedness, cycle exclusion and coloring. -/
theorem conventional_rooted (G : FiniteDigraph A) (c : A → Sign)
    (color : ∀ a b, G.Arc a b → c a = .plus ∧ c b = .minus)
    (conn : UnderlyingConnected G) (acyclic : UnderlyingAcyclic G)
    (size : 2 ≤ G.vertices.length) (r : A) (hr : r ∈ G.vertices) :
    ∃ k, RootedTree G r (c r) k := by
  have build : ∀ n, ∀ H : FiniteDigraph A, H.vertices.length = n →
      (∀ a b, H.Arc a b → c a = .plus ∧ c b = .minus) →
      UnderlyingConnected H → UnderlyingAcyclic H → 2 ≤ n →
      ∀ r, r ∈ H.vertices → ∃ k, RootedTree H r (c r) k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro H hn colored connected acyc large r root
      obtain ⟨p,edge⟩ := connected_neighbor H connected (hn ▸ large) r root
      let L := induced H (Reach (WithoutEdge H r p) r)
      let R := induced H (Reach (WithoutEdge H r p) p)
      let U := induced H (fun x => x = r ∨ Reach (WithoutEdge H r p) p x)
      have am : RootAmalgam L U H r := cut_amalgam H r p edge connected acyc
      have ext : LeafExtension R U p r (c r) := cut_leaf_extension H r p c colored edge acyc
      have colorL : ∀ a b, L.Arc a b → c a = .plus ∧ c b = .minus :=
        fun a b h => colored a b ((induced_arc _ _ _ _).mp h).1
      have colorR : ∀ a b, R.Arc a b → c a = .plus ∧ c b = .minus :=
        fun a b h => colored a b ((induced_arc _ _ _ _).mp h).1
      have colorU : ∀ a b, U.Arc a b → c a = .plus ∧ c b = .minus :=
        fun a b h => colored a b ((induced_arc _ _ _ _).mp h).1
      have shorterL : L.vertices.length < n := by
        rw [← hn]
        exact induced_shorter H _ p (uadj_mem H edge).2 (acyc r p edge)
      have shorterR : R.vertices.length < n := by
        rw [← hn]
        exact induced_shorter H _ r root
          (fun h => cut_disjoint H r p edge acyc r (.refl _) h)
      have rootedU : ∃ k, RootedTree U r (c r) k := by
        by_cases bigR : 2 ≤ R.vertices.length
        · obtain ⟨j,old⟩ := ih R.vertices.length shorterR R rfl colorR
            (component_connected H r p p) (induced_acyclic H _ acyc) bigR p ext.old_root
          have flip := (colored_edge H c colored edge).2
          rw [flip] at old
          exact ⟨j+1, .leaf R U p r (c r) j old ext⟩
        · have singleton : ∀ a, a ∈ R.vertices → a = p :=
            unique_mem_of_short R.vertices (by omega) p ext.old_root
          have vertices : ∀ a, a ∈ U.vertices ↔ a = r ∨ a = p := by
            intro a; rw [ext.vertices]
            constructor
            · rintro (h | eq)
              · exact Or.inr (singleton a h)
              · exact Or.inl eq
            · rintro (rfl | rfl)
              · exact Or.inr rfl
              · exact Or.inl ext.old_root
          have edgeU : U.UAdj r p := (induced_uadj _ _ _ _).mpr
            ⟨edge,Or.inl rfl,Or.inr (.refl _)⟩
          exact ⟨0,.edge U r p (c r) (single_of_two U r p c colorU edgeU vertices)⟩
      obtain ⟨j,other⟩ := rootedU
      by_cases bigL : 2 ≤ L.vertices.length
      · obtain ⟨i,first⟩ := ih L.vertices.length shorterL L rfl colorL
          (component_connected H r p r) (induced_acyclic H _ acyc) bigL r am.first_root
        exact ⟨i+j+1,.branch L U H r (c r) i j first other am⟩
      · have singleton : ∀ a, a ∈ L.vertices → a = r :=
          unique_mem_of_short L.vertices (by omega) r am.first_root
        have vertices : ∀ a, a ∈ H.vertices ↔ a ∈ U.vertices := by
          intro a; rw [am.vertices_union]
          constructor
          · rintro (h | h)
            · exact (singleton a h).symm ▸ am.second_root
            · exact h
          · exact Or.inr
        have arcs : ∀ a b, H.Arc a b ↔ U.Arc a b := by
          intro a b; rw [am.arcs_union]
          constructor
          · rintro (h | h)
            · have ar := singleton a (L.endpoints a b h).1
              have br := singleton b (L.endpoints a b h).2
              exact False.elim (L.loopless r (by simpa [FiniteDigraph.Arc, ar, br] using h))
            · exact h
          · exact Or.inr
        exact ⟨j,other.transport H vertices arcs⟩
  exact build G.vertices.length G rfl color conn acyclic size r hr
/-- The representation bridge: conventional tree data produces the old certificate. -/
theorem ConventionalTree.to_recursive {G : FiniteDigraph A} (tree : ConventionalTree G) :
    ∃ r s k, RootedTree G r s k := by
  obtain ⟨c,color⟩ := tree.antidirected
  obtain ⟨r,hr⟩ := List.exists_mem_of_length_pos (l := G.vertices) (by have h := tree.nontrivial; omega)
  obtain ⟨k,built⟩ := conventional_rooted G c color tree.connected tree.acyclic tree.nontrivial r hr
  exact ⟨r,c r,k,built⟩

end OMA.AntidirectedDensity

namespace OMA.AntidirectedDensity

private noncomputable def ofDigraph {V : Type} [Fintype V]
    (D : _root_.Digraph V) [DecidableRel D.Adj] (h : ∀ v, ¬ D.Adj v v) :
    FiniteDigraph V where
  vertices := Finset.univ.toList
  arcs := (Finset.univ.filter (fun p : V × V => D.Adj p.1 p.2)).toList
  vertices_nodup := Finset.nodup_toList _
  arcs_nodup := Finset.nodup_toList _
  endpoints := by simp
  loopless := by simpa using h

private theorem ofDigraph_arc {V : Type} [Fintype V]
    (D : _root_.Digraph V) [DecidableRel D.Adj] (h : ∀ v, ¬ D.Adj v v) (a b : V) :
    (ofDigraph D h).Arc a b ↔ D.Adj a b := by
  simp [ofDigraph, FiniteDigraph.Arc]

private theorem Reach.of_reachable {V : Type} {G : SimpleGraph V}
    {E : V → V → Prop} (hE : ∀ x y, G.Adj x y → E x y)
    {a b : V} (h : G.Reachable a b) : Reach E a b := by
  have walk := (G.reachable_iff_reflTransGen a b).mp h
  clear h
  induction walk with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih (hE _ _ edge)

private theorem Reach.to_reachable {V : Type} {G : SimpleGraph V}
    {E : V → V → Prop} (hE : ∀ x y, E x y → G.Adj x y)
    {a b : V} (h : Reach E a b) : G.Reachable a b := by
  induction h with
  | refl => exact .rfl
  | tail _ edge ih => exact ih.trans (hE _ _ edge).reachable

private theorem ofDigraph_tree {k : ℕ} (T : _root_.Digraph (Fin k)) [DecidableRel T.Adj]
    (hloop : ∀ v, ¬ T.Adj v v) (hk : 2 ≤ k)
    (h : OMA.S_opg_antidirected_trees_in_digraphs.IsAntidirectedTree T) :
    ConventionalTree (ofDigraph T hloop) := by
  classical
  have hadj (a b : Fin k) :
      (ofDigraph T hloop).UAdj a b ↔ (SimpleGraph.fromRel T.Adj).Adj a b := by
    simp only [FiniteDigraph.UAdj, ofDigraph_arc, SimpleGraph.fromRel_adj]
    refine ⟨fun hab => ⟨?_, hab⟩, And.right⟩
    rintro rfl
    exact hab.elim (hloop a) (hloop a)
  refine ⟨by simpa [ofDigraph] using hk, ?_, ?_, ?_⟩
  · refine ⟨fun v => if ∃ w, T.Adj v w then .plus else .minus, ?_⟩
    intro a b hab
    have hab' := (ofDigraph_arc T hloop a b).mp hab
    have hb : ¬ ∃ w, T.Adj b w := by
      rcases h.2.2 b with hin | hout
      · exact (hin a hab').elim
      · rintro ⟨w, hw⟩
        exact hout w hw
    simp [show ∃ w, T.Adj a w from ⟨b, hab'⟩, hb]
  · intro a _ b _
    exact Reach.of_reachable (fun x y => (hadj x y).mpr) (h.2.1.connected.preconnected a b)
  · intro a b hab walk
    have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h.2.1.isAcyclic
      ((hadj a b).mp hab)
    apply SimpleGraph.isBridge_iff.mp hb
    apply Reach.to_reachable _ walk
    intro x y hxy
    exact SimpleGraph.deleteEdges_adj.mpr
      ⟨(hadj x y).mp hxy.1, fun he => hxy.2 (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he))⟩

end OMA.AntidirectedDensity

open OMA.AntidirectedDensity in
theorem OMA.solution : OMA.R_opg_antidirected_trees_in_digraphs_R1.H2 := by
  intro V _ _ D _ k hk hloop hcount _ T hT
  classical
  have hTloop (v : Fin k) : ¬ T.Adj v v := fun hv => hT.1 v v hv hv
  let D' := ofDigraph D hloop
  let T' := ofDigraph T hTloop
  have hdense : (T'.vertices.length - 2) * D'.vertices.length < D'.arcs.length := by
    simp [T', D', ofDigraph, hcount]
  obtain ⟨r, s, i, tree⟩ := (ofDigraph_tree T hTloop hk hT).to_recursive
  obtain ⟨f⟩ := antidirected_contains_tree tree D' hdense
  refine ⟨f.toFun, fun a b hab => f.injective a (by simp [ofDigraph]) b
    (by simp [ofDigraph]) hab, ?_⟩
  intro a b hab
  exact (ofDigraph_arc D hloop _ _).mp (f.maps_arcs a b ((ofDigraph_arc T hTloop a b).mpr hab))
