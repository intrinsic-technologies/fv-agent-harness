import Harness.Proofs.ProcessResultsPut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
variable {s t u origin : CPU}
open ToolsElf (resetCode resetFound)

private theorem saveBase (h : ToolsTrace.Cursor resetCode origin s 0x1011) :
    ∃ t, ToolsTrace.Cursor resetCode origin t 0x1014 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1014
    (mov_r64_r64_effect_step 0x100001011 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001011 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem store1014 (h : Binary.Site resetCode s 0x1014)
    (w : DataWritable s (gpr s 7 + 0x8) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x101c (gpr s 7 + 0x8) (0#64) := by
  refine ToolsTrace.putBlock (n := 64) h 0x101c w (0#64)
    (mov_m64_imm32_effect_step_data 0x100001014 0x48 (by decide) (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide) 0x0)
    (mov_m64_imm32_effect_exact_data 0x100001014 0x48 (by decide) (.base 7 (.d8 0x8)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64Imm32Effect]) rfl)

private theorem store101c (h : Binary.Site resetCode s 0x101c)
    (w : DataWritable s (gpr s 7 + 0x18) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x1023 (gpr s 7 + 0x18) (0#32) := by
  refine ToolsTrace.putBlock (n := 32) h 0x1023 w (0#32)
    (mov_m32_imm32_effect_step_data 0x10000101c (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0)
    (mov_m32_imm32_effect_exact_data 0x10000101c (.base 7 (.d8 0x18)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32Imm32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32Imm32Effect]) rfl)

def resetFields (i : Nat) := SpanAt 0x10000c008 8 i ∨ SpanAt 0x10000c018 4 i

structure Descriptor (s : CPU) : Prop where
  image : Loaded s.external
  ptr : memLoad s.external 0x10000c000 64 = replyBufferAddr
  cap : memLoad s.external 0x10000c010 64 = 0x4001

theorem PartialReply.descriptor {xs : Bytes} (h : PartialReply s xs) : Descriptor s :=
  ⟨h.image,h.pointer,h.cap⟩

theorem Descriptor.move {P : Nat → Prop} (h : Descriptor s) (delta : Changed s.external t.external P)
    (lo : ∀ j, P j → 0x10000c020 ≤ j) : Descriptor t := by
  have ptr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  refine ⟨delta.live h.image,?_,?_⟩
  · rw [delta.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega),h.ptr]
  · rw [delta.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega),h.cap]

theorem clearFields (p : Binary.Site resetCode s 0x1011) (h : Descriptor s)
    (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, ToolsTrace.LocalPath resetCode s t ∧ Binary.Site resetCode t 0x1023 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) ∧ Changed s.external t.external resetFields ∧
      PartialReply t [] := by
  obtain ⟨b,pb,eb⟩ := saveBase p.tracked
  have image : Loaded b.external := by rw [pb.mem]; exact h.image
  have dst : gpr b 7 = 0x10000c000 := by rw [eb]; exact ptr
  obtain ⟨a,len⟩ := store1014 pb.toSite (image.write (by rw [dst]; unfold Area; decide))
  rw [dst] at len
  have first : Changed b.external a.external (SpanAt 0x10000c008 8) := by
    rw [len.mem]
    exact change _ 0x10000c008 (0#64) (by decide)
  have la := first.live image
  have mid : Binary.Site resetCode a 0x101c := ⟨len.ready,len.rip,wide,la.code resetFound⟩
  obtain ⟨t,flag⟩ := store101c mid (la.write (by rw [len.regs,dst]; unfold Area; decide))
  rw [len.regs,dst] at flag
  have last : Changed a.external t.external (SpanAt 0x10000c018 4) := by
    rw [flag.mem]
    exact change _ 0x10000c018 (0#32) (by decide)
  have delta : Changed s.external t.external resetFields := by
    rw [pb.mem] at first
    exact (first.widen (fun _ h => Or.inl h)).trans (last.widen (fun _ h => Or.inr h))
  have live := last.live la
  have addr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have size : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  refine ⟨t,(len.path pb).join (flag.path mid.tracked),⟨flag.ready,flag.rip,wide,live.code resetFound⟩,
    flag.regs.trans (len.regs.trans eb),delta,live,?_,?_,?_,?_,?_,Resident.nil,by decide⟩
  · rw [delta.load _ _ (by decide) (by unfold resetFields SpanAt; intros; omega),h.ptr]
  · rw [last.load _ _ (by decide) (by unfold SpanAt; intros; omega),len.mem]
    exact image.self 0x10000c008 (0#64) (by unfold Area; decide) (by decide) (by decide)
  · have bytes : Resident a.external 0x10000c008 (le32 0) := by
      rw [len.mem]; exact storedLength image (0#64)
    exact last.bytes bytes (by decide) (by unfold SpanAt; change ∀ j, _ → j < _ + 4 → _; intros; omega)
  · rw [delta.load _ _ (by decide) (by unfold resetFields SpanAt; intros; omega),h.cap]
  · rw [flag.mem]
    exact la.self 0x10000c018 (0#32) (by unfold Area; decide) (by decide) (by decide)

end JobChannel.HTTPS.Agent.ProcessResults
