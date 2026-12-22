import Harness.Proofs.ProcessResultsOverflowCommon

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Overflow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (charPutCode charPutFound)
open Controller (word natWord)
variable {s a t u origin : CPU} {bs xs : Bytes} {off : Nat}

open ToolsElf (putCode putFound strCode strFound)

theorem available {src : Word} {n : Nat} (live : Loaded s.external) (area : Area src n) :
    ∃ ys : Bytes, Resident s.external src ys ∧ ys.length = n := by
  let b : Fin n → UInt8 := fun i => memByte s.external (bump src i.val)
  refine ⟨List.ofFn b,?_,List.length_ofFn⟩
  intro i lt
  rw [List.getElem_ofFn]
  have valid := (live.area _ _ area).2 i (by rw [List.length_ofFn] at lt; exact lt)
  change (PhysicalMemory.read s.external (bump src i)).isSome at valid
  change PhysicalMemory.read s.external (bump src i) = some (memByte s.external (bump src i))
  unfold memByte
  cases eq : PhysicalMemory.read s.external (bump src i) <;> simp [eq] at valid ⊢

structure Flagged (c : Region) (s t : CPU) (off : Nat) : Prop where
  path : ToolsTrace.LocalPath c s t
  frame : Changed s.external t.external (SpanAt 0x10000c018 4)
  desc : Descriptor t
  len : memLoad t.external 0x10000c008 64 = word off
  flag : memLoad t.external 0x10000c018 32 ≠ 0
  regs : gpr t = gpr s

theorem flagWritten {c : Region} {pc : Nat} (member : Member c s) (h : Descriptor s)
    (len : memLoad s.external 0x10000c008 64 = word off)
    (store : ToolsTrace.PutBlock s t pc 0x10000c018 (1#32)) : Flagged c s t off := by
  have delta : Changed s.external t.external (SpanAt 0x10000c018 4) := by
    rw [store.mem]
    exact change _ 0x10000c018 (1#32) (by decide)
  have addr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have size : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  refine ⟨.cons member store.trace (.nil _),delta,⟨delta.live h.image,?_,?_⟩,?_,?_,store.regs⟩
  · rw [delta.load _ _ (by decide) (by unfold SpanAt; intros; omega),h.ptr]
  · rw [delta.load _ _ (by decide) (by unfold SpanAt; intros; omega),h.cap]
  · rw [delta.load _ _ (by decide) (by unfold SpanAt; intros; omega),len]
  · rw [store.mem,h.image.self 0x10000c018 (1#32) (by unfold Area; decide) (by decide) (by decide)]
    decide

private theorem store1238 (h : Binary.Site charPutCode s 0x1238)
    (w : DataWritable s (gpr s 7 + 0x18) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x123f (gpr s 7 + 0x18) (1#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x123f w (1#32)
    (mov_m32_imm32_effect_step_data 0x100001238 (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x100001238 (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

theorem charPutFlag (p : Binary.Site charPutCode s 0x1238) (h : Descriptor s)
    (len : memLoad s.external 0x10000c008 64 = word off) (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, Binary.Site charPutCode t 0x123f ∧ Flagged charPutCode s t off := by
  obtain ⟨t,w⟩ := store1238 p (h.image.write (by rw [ptr]; unfold Area; decide))
  rw [ptr] at w
  have marked := flagWritten (c := charPutCode) (by rw [Member,p.rip]; decide) h len w
  exact ⟨t,⟨w.ready,w.rip,wide,marked.desc.image.code charPutFound⟩,marked⟩

private theorem store11d1 (h : Binary.Site strCode s 0x11d1)
    (w : DataWritable s (gpr s 7 + 0x18) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x11d8 (gpr s 7 + 0x18) (1#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x11d8 w (1#32)
    (mov_m32_imm32_effect_step_data 0x1000011d1 (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x1)
    (mov_m32_imm32_effect_exact_data 0x1000011d1 (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x1)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

theorem strFlag (p : Binary.Site strCode s 0x11d1) (h : Descriptor s)
    (len : memLoad s.external 0x10000c008 64 = word off) (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, Binary.Site strCode t 0x11d8 ∧ Flagged strCode s t off := by
  obtain ⟨t,w⟩ := store11d1 p (h.image.write (by rw [ptr]; unfold Area; decide))
  rw [ptr] at w
  have marked := flagWritten (c := strCode) (by rw [Member,p.rip]; decide) h len w
  exact ⟨t,⟨w.ready,w.rip,wide,marked.desc.image.code strFound⟩,marked⟩

theorem capped {ys : Bytes} (h : Descriptor s)
    (flag : memLoad s.external 0x10000c018 32 ≠ 0)
    (over : 16384 < ys.length) (room : stack s)
    (d : Changed s.external t.external (putChanges s))
    (n : memLoad t.external 0x10000c008 64 = 16384) : Accum t ys := by
  have addr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have size : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  unfold stack at room
  refine .full ⟨d.live h.image,?_,?_⟩ n ?_ over
  · rw [d.load _ _ (by decide) (by unfold putChanges SpanAt; intros; omega),h.ptr]
  · rw [d.load _ _ (by decide) (by unfold putChanges SpanAt; intros; omega),h.cap]
  · rw [d.load _ _ (by decide) (by unfold putChanges SpanAt; intros; omega)]
    exact flag

theorem emptyAppend (h : Accum s xs) (sat : 16384 ≤ xs.length)
    (d : Changed s.external t.external (SpanAt 0x10000c008 8))
    (n : memLoad t.external 0x10000c008 64 = 16384)
    (size : Resident t.external 0x10000c008 (le32 16384)) : Accum t xs := by
  have addr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have field : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have desc : Descriptor t := by
    refine ⟨d.live h.descriptor.image,?_,?_⟩
    · rw [d.load _ _ (by decide) (by unfold SpanAt; intros; omega),h.descriptor.ptr]
    · rw [d.load _ _ (by decide) (by unfold SpanAt; intros; omega),h.descriptor.cap]
  have same := d.load 0x10000c018 32 (by decide) (by unfold SpanAt; intros; omega)
  cases h with
  | full _ _ flag over => exact .full desc n (by rw [same]; exact flag) over
  | fit buf =>
    have eq := Nat.le_antisymm buf.bound sat
    refine .fit ⟨desc.image,desc.ptr,?_,?_,desc.cap,same.trans buf.clear,?_,buf.bound⟩
    · rw [eq]; exact n
    · rw [eq]; exact size
    · exact d.bytes buf.data (by omega) (by unfold SpanAt; intros; omega)

end JobChannel.HTTPS.Agent.ProcessResults.Overflow
