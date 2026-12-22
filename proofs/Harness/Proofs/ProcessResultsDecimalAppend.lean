import Harness.Proofs.ProcessResultsDecimalCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)

variable {b : Copy} {s t a v : CPU} {xs bs : Bytes} {src : Word} {pc : Nat}

def used (xs : Bytes) := min xs.length 16384
def clipped (xs bs : Bytes) := bs.take (16384 - used xs)
def dest (xs : Bytes) := bump replyBufferAddr (used xs)
def updates (j : Nat) :=
  SpanAt replyBufferAddr 16384 j ∨ SpanAt 0x10000c008 8 j ∨ SpanAt 0x10000c018 4 j

theorem current (old : Accum s xs) :
    memLoad s.external 0x10000c008 64 = word (used xs) := by
  unfold used
  cases old with
  | fit p => rw [Nat.min_eq_left p.bound,p.count]
  | full _ n _ over =>
    change 16384 < xs.length at over
    rw [Nat.min_eq_right (by omega),n]
    rfl

theorem length_eq (xs bs : Bytes) :
    (clipped xs bs).length = min bs.length (16384 - used xs) := by
  rw [clipped,List.length_take,Nat.min_comm]

theorem saturation (xs bs : Bytes) :
    used xs + (clipped xs bs).length = used (xs ++ bs) := by
  rw [length_eq]
  unfold used
  rw [List.length_append]
  omega

theorem maxUsed (xs : Bytes) : used xs ≤ 16384 := Nat.min_le_right ..

theorem dest_nat (xs : Bytes) : (dest xs).toNat = 0x10002c200 + used xs := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have := maxUsed xs
  rw [dest,bump_nat _ _ (by omega),base]

structure Marked (s a : CPU) (xs bs : Bytes) : Prop where
  frame : Changed s.external a.external (SpanAt 0x10000c018 4)
  fits : xs.length + bs.length ≤ 16384 → a.external = s.external
  over : 16384 < xs.length + bs.length → memLoad a.external 0x10000c018 32 ≠ 0

theorem Marked.clear (eq : a.external = s.external)
    (bound : xs.length + bs.length ≤ 16384) : Marked s a xs bs :=
  ⟨by rw [eq]; exact .refl,fun _ => eq,by intro; omega⟩

theorem Marked.set (mem : Loaded s.external)
    (eq : a.external = memStore s.external 0x10000c018 (1#32))
    (over : 16384 < xs.length + bs.length) : Marked s a xs bs := by
  refine ⟨?_,by intro; omega,?_⟩
  · rw [eq]; exact change _ 0x10000c018 (1#32) (by decide)
  · intro _
    rw [eq,mem.self _ _ (by unfold Area; decide) (by decide) (by decide)]
    decide

theorem Marked.currentCount (m : Marked s a xs bs) (old : Accum s xs)
    (ch : Changed a.external v.external (SpanAt (dest xs) (clipped xs bs).length)) :
    memLoad v.external 0x10000c008 64 = word (used xs) := by
  have n : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have f : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have d := dest_nat xs
  rw [ch.load _ _ (by decide) (by unfold SpanAt; intros; omega),
    m.frame.load _ _ (by decide) (by unfold SpanAt; intros; omega),current old]

theorem complete (old : Accum s xs) (m : Marked s a xs bs)
    (ch : Changed a.external v.external (SpanAt (dest xs) (clipped xs bs).length))
    (data : Resident v.external (dest xs) (clipped xs bs))
    (w : ToolsTrace.PutBlock v t pc 0x10000c008 (word (used (xs ++ bs)))) :
    Accum t (xs ++ bs) ∧ Changed s.external t.external updates := by
  have mem := old.descriptor
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have n : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have f : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have p : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have d := dest_nat xs
  have sat := saturation xs bs
  have bound := maxUsed (xs ++ bs)
  obtain ⟨delta,value,size⟩ := afterCount (ch.live (m.frame.live mem.image)) w bound
  have frame : Changed s.external t.external updates :=
    (m.frame.widen (fun _ hit => Or.inr (Or.inr hit))).trans
      ((ch.widen (by unfold SpanAt; intros; omega)).trans
        (delta.widen (fun _ hit => Or.inr (Or.inl hit))))
  have desc : Descriptor t :=
    ⟨frame.live mem.image,
      by rw [frame.load _ _ (by decide) (by unfold updates SpanAt; intros; omega),mem.ptr],
      by rw [frame.load _ _ (by decide) (by unfold updates SpanAt; intros; omega),mem.cap]⟩
  refine ⟨?_,frame⟩
  by_cases fits : xs.length + bs.length ≤ 16384
  · have before := old.partial (by change xs.length ≤ 16384; omega)
    have orig := before.same (m.fits fits)
    have eq : used (xs ++ bs) = (xs ++ bs).length :=
      Nat.min_eq_left (by rw [List.length_append]; exact fits)
    rw [eq] at value size
    have off : used xs = xs.length := Nat.min_eq_left (by omega)
    have pre := ch.bytes orig.data (by omega) (by unfold SpanAt; intros; omega)
    have clip : clipped xs bs = bs := by
      rw [clipped,off,List.take_of_length_le (by omega)]
    rw [dest,off,clip] at data
    refine .fit ⟨desc.image,desc.ptr,value,size,desc.cap,?_,?_,by rw [List.length_append]; exact fits⟩
    · rw [delta.load _ _ (by decide) (by unfold SpanAt; intros; omega),
        ch.load _ _ (by decide) (by unfold SpanAt; intros; omega),orig.clear]
    · exact delta.bytes (pre.append data) (by rw [List.length_append]; omega)
        (by unfold SpanAt; intros; omega)
  · have eq : used (xs ++ bs) = 16384 := Nat.min_eq_right (by rw [List.length_append]; omega)
    rw [eq] at value
    refine .full desc value ?_ (by change 16384 < (xs ++ bs).length; rw [List.length_append]; omega)
    rw [delta.load _ _ (by decide) (by unfold SpanAt; intros; omega),
      ch.load _ _ (by decide) (by unfold SpanAt; intros; omega)]
    exact m.over (by omega)

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
