import Harness.Proofs.ProcessResultsStatHexOps
import Harness.Proofs.ProcessResultsPut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat.Hex
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word)

variable {s t : CPU} {xs : Bytes} {ch : UInt8}

theorem store (h : Binary.Site region s 0x1590)
    (w : DataWritable s (gpr s 1 + (gpr s 3 <<< 0) + 0x0) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x1594 (gpr s 1 + (gpr s 3 <<< 0) + 0x0) (octet s 10) := by
  refine ToolsTrace.putBlock h 0x1594 w (octet s 10)
    (mov_m8_r8_rex_effect_step_data 0x100001590 0x44 (by decide) 2 (.sib 1 (some 3) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100001590 0x44 (by decide) 2 (.sib 1 (some 3) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

theorem increment (h : Binary.Site region s 0x1510) (mem : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, ToolsTrace.PutBlock s t 0x1514 0x10000c008
      (memLoad s.external 0x10000c008 64 + gpr s 11) := by
  let am := AddrMode.base 7 (.d8 8)
  have area : Area (gpr s 7 + 8) 8 := by rw [ptr]; unfold Area; decide
  have pre : DataRmwPre (pcAt 0x1510) (fun s => am.addr s (pcAt 0x1510 + 4)) 8 s :=
    ⟨h.rip,mem.write area,mem.area _ _ area⟩
  have code := h.part (0x4c :: 0x01 :: am.modrm 3 :: am.tail) rfl (by unfold am; decide +kernel)
  obtain ⟨t,step,ready,e⟩ :=
    add_m64_r64_effect_step_data 0x100001510 0x4c (by decide) 3 am
      (by decide) (by decide) (by decide) s h.ready code pre
  have m := add_m64_r64_effect_exact_data 0x100001510 0x4c (by decide) 3 am
    (by decide) (by decide) (by decide) s h.ready code pre t step
  have ip : t.RIP = pcAt 0x1514 := e.rip
  have path := ToolsTrace.record h
    (add_m64_r64_effect_step_data 0x100001510 0x4c (by decide) 3 am
      (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x100001510 0x4c (by decide) 3 am
      (by decide) (by decide) (by decide)) pre rfl (by unfold am; decide +kernel)
    step (by unfold ToolsTrace.EncodingAt am; kernel_rfl)
    (ToolsTrace.writeAccess (mem.write area))
    (by rw [ip]; unfold ToolsTrace.Enough; kernel_rfl)
  dsimp only [am] at m e
  have regs : gpr t = gpr s := funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.mem _ _,.flags,.rip]; simp) rfl
  simp only [applyWrites,addMREffect,List.foldl_cons,List.foldl_nil,Write.apply] at m
  have addrEq : (AddrMode.base 7 (.d8 8)).addr s (0x100001510 +
      BitVec.ofNat 64 (3 + (AddrMode.base 7 (.d8 8)).tail.length)) = gpr s 7 + 8 := rfl
  rw [addrEq] at m
  change t.external = memStore s.external (gpr s 7 + 8)
    (memLoad s.external (gpr s 7 + 8) 64 + gpr s 11) at m
  rw [ptr] at m
  exact ⟨t,⟨step,ready,ip,regs,m,mem.write (by unfold Area; decide)⟩,path⟩

def updates (i : Nat) : Prop :=
  SpanAt replyBufferAddr 16384 i ∨ SpanAt 0x10000c008 8 i

structure Copy (s : CPU) (xs : Bytes) (ch : UInt8) : Prop where
  site : Binary.Site region s 0x1590
  buf : PartialReply s xs
  small : xs.length < 16384
  ptr : gpr s 7 = 0x10000c000
  dst : gpr s 1 = bump replyBufferAddr xs.length
  index : gpr s 3 = 0
  count : gpr s 11 = 1
  width : gpr s 0 = 1
  byte : octet s 10 = ch.toBitVec

structure Copied (s t : CPU) (xs : Bytes) : Prop where
  path : ToolsTrace.LocalPath region s t
  site : Binary.Site region t 0x15a1
  buf : PartialReply t xs
  frame : Changed s.external t.external updates
  keep : Keep s t [0,3]

private theorem copyByte (h : Copy s xs ch) :
    ∃ t, ToolsTrace.LocalPath region s t ∧ Binary.Site region t 0x1510 ∧
      t.external = memStore s.external (bump replyBufferAddr xs.length) ch.toBitVec ∧
      gpr t = setReg (gpr s) 3 1 := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have small := h.small
  have start := bump_nat replyBufferAddr xs.length (by omega)
  have addr : gpr s 1 + (gpr s 3 <<< 0) + 0 = bump replyBufferAddr xs.length := by
    rw [h.dst,h.index,BitVec.shiftLeft_zero]
    simp
  obtain ⟨a,w⟩ := store h.site (h.buf.image.write (by rw [addr]; exact .inl (by omega)))
  have mem := w.mem
  rw [addr,h.byte] at mem
  have live : Loaded a.external := by
    rw [mem]
    exact (change _ _ ch.toBitVec (by omega)).live h.buf.image
  have next : Binary.Site region a 0x1594 := ⟨w.ready,w.rip,wide,live.code found⟩
  obtain ⟨b,pb,gb⟩ := pc1594 next.tracked
  obtain ⟨c,pc,gc,ne⟩ := pc1597 pb
  have exit : cond c 5 = false := by
    rw [ne,gb,w.regs,h.index]
    change (!(gpr s 11 == (0#64 + 1))) = false
    rw [h.count]; rfl
  obtain ⟨d,pd,gd⟩ := pc159a pc exit
  obtain ⟨t,pt,gt⟩ := pc159c pd
  refine ⟨t,(w.path h.site.tracked).join pt.route,pt.toSite,pt.mem.trans mem,?_⟩
  rw [gt,gd,gc,gb,w.regs,h.index]; rfl

private theorem afterIncrement (h : Binary.Site region s 0x1514) (one : gpr s 0 = 1) :
    ∃ t, ToolsTrace.Cursor region s t 0x15a1 ∧ gpr t = setReg (gpr s) 0 (gpr s 9) := by
  obtain ⟨a,pa,ga,done⟩ := pc1514 h.tracked
  obtain ⟨b,pb,gb,same⟩ := pc1518 pa
  obtain ⟨t,pt,gt⟩ := pc151b pb (by rw [same,done,one]; decide)
  exact ⟨t,pt,by rw [gt,gb,ga]⟩

theorem copy (h : Copy s xs ch) : ∃ t, Copied s t (xs ++ [ch]) := by
  obtain ⟨a,path,site,mem,ga⟩ := copyByte h
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have ptr : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have cap : (0x10000c010 : Word).toNat = 0x10000c010 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have small := h.small
  have start := bump_nat replyBufferAddr xs.length (by omega)
  have write : Changed s.external a.external (SpanAt (bump replyBufferAddr xs.length) 1) := by
    rw [mem]; exact change _ _ _ (by omega)
  have live := write.live h.buf.image
  have data : Resident a.external replyBufferAddr (xs ++ [ch]) := by
    rw [mem]
    exact h.buf.image.snoc h.buf.data (.inl (by omega)) (by omega)
  obtain ⟨b,w⟩ := increment site live (by rw [ga]; exact h.ptr)
  have value : memLoad a.external 0x10000c008 64 + gpr a 11 = word (xs.length + 1) := by
    rw [write.load _ _ (by decide) (by unfold SpanAt; intros; omega),h.buf.count]
    have count : gpr a 11 = 1 := by rw [ga]; exact h.count
    rw [count]; exact Controller.successor _
  rw [value] at w
  obtain ⟨delta,count,size⟩ := afterCount live w (by omega)
  have next : Binary.Site region b 0x1514 :=
    ⟨w.ready,w.rip,wide,(delta.live live).code found⟩
  obtain ⟨t,pt,gt⟩ := afterIncrement next (by rw [w.regs,ga]; exact h.width)
  have frame : Changed s.external b.external updates :=
    (write.widen (Q := updates) (by unfold updates SpanAt; intros; omega)).trans
      (delta.widen (fun _ hi => Or.inr hi))
  have buf : PartialReply b (xs ++ [ch]) := by
    refine ⟨frame.live h.buf.image,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [frame.load _ _ (by decide) (by unfold updates SpanAt; intros; omega),h.buf.pointer]
    · rw [List.length_append]; exact count
    · rw [List.length_append]; exact size
    · rw [frame.load _ _ (by decide) (by unfold updates SpanAt; intros; omega),h.buf.cap]
    · rw [frame.load _ _ (by decide) (by unfold updates SpanAt; intros; omega),h.buf.clear]
    · exact delta.bytes data (by rw [List.length_append,List.length_singleton]; omega)
        (by unfold SpanAt; rw [List.length_append,List.length_singleton]; intros; omega)
    · rw [List.length_append,List.length_singleton]; omega
  refine ⟨t,(path.join (w.path site.tracked)).join pt.route,pt.toSite,buf.same pt.mem,
    by rw [pt.mem]; exact frame,?_⟩
  intro j ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  rw [gt,w.regs,ga,setReg,ite_eq_right ne.1,setReg,ite_eq_right ne.2]

end JobChannel.HTTPS.Agent.ProcessResults.Stat.Hex
