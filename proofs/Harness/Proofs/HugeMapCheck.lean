import Harness.Proofs.HugeCapacity
import Harness.Proofs.HugeOffsets
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

theorem hugeMapSub (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x29,0xca]) :
    Changed r k root (p+3) 2 (reg (stage r k) 2 - reg (stage r k) 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p 0x48 0xca (by decide) rfl)
    (sub_r64_r64_effect_exact p 0x48 0xca (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

theorem op20799d (o : Ordinary r) (h : Here r k root 0x20799d) :
    Put r k root 0x2079a3 0 (R r k 0 + 0xfffffffffc000000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x2079a3
    (add_rax_imm32_effect_step 0x20799d 0x48 0xfc000000 (by decide))
    (add_rax_imm32_effect_exact 0x20799d 0x48 0xfc000000 (by decide))
    h.dest.pc bytes20799d rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem hugeMapCmp (o : Ordinary r) (h : Here r k root p)
    (imm : BitVec 32) (part : Slice p (0x48 :: 0x3d :: immBytes 32 imm)) :
    Keep r k root (p+6) ∧ flags (stage r (k+1)) = cmpSpec (R r k 0) (imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h.dest (p+6)
    (cmp_rax_imm32_effect_step p 0x48 imm (by decide))
    (cmp_rax_imm32_effect_exact p 0x48 imm (by decide))
    h.dest.pc part rfl rfl
  refine ⟨keep h.bank (Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

structure HugeMapIndex (r : KernelRun) (k : Nat) (s : Fin 16) (i : Nat) (sp : Word) : Prop where
  ptr : R r k 4 = sp
  cx : R r k 1 = num s.val
  bx : R r k 3 = num i
  si : R r k 6 = hugeVaAt i + 0xfffffffe00000000
  di : R r k 7 = proc s

theorem hugeMapSize (o : Ordinary r) (h : Here r k root 0x207960) (hi : i ≤ 16384)
    (di : R r k 7 = proc slot) (si : R r k 6 = hugeVaAt i) (row : HugeData slot (M r k)) :
    Walk r k (k+10) root 0x207991 noWrite ∧ R r (k+10) 0 = num (c6iMetalLayout.slotSize slot) ∧
    HugeMapIndex r (k+10) slot i (R r k 4) := by
  have a : Put r k root 0x20796a 0 0xfffffffe00000000 :=
    put h.bank (Dispatch.mov64Imm64Step o h.dest 0x48 0xb8 (by decide)
      (by unfold MovImmOpcode; decide) 0xfffffffe00000000 bytes207960)
  have b : Put r (k+1) root 0x20796f 1 0x20d210 := put a.atEnd.bank
    (Channel.mov32Imm32Step o a.atEnd.dest 0xb9 (by unfold MovImmOpcode; decide) 0x20d210 bytes20796a)
  have c : Put r (k+2) root 0x207972 2 (R r (k+2) 7) := put b.atEnd.bank
    (Channel.mov64RRStep o b.atEnd.dest 0x48 0xfa (by decide) rfl bytes20796f)
  have d : Put r (k+3) root 0x207975 2 (R r (k+3) 2 - R r (k+3) 1) := put c.atEnd.bank
    (hugeMapSub o c.atEnd.dest bytes207972)
  have e : Put r (k+4) root 0x207979 2 (R r (k+4) 2 >>> 4) :=
    put d.atEnd.bank (Trap.shr64Imm8Step o d.atEnd.dest 0x48 0xea 4 (by decide) rfl rfl bytes207975).1
  have f : Put r (k+5) root 0x20797f 1
      ((BitVec.ofInt 32 (((R r (k+5) 2).setWidth 32).toInt * (0xb823ee09#32).toInt)).setWidth 64) :=
    put e.atEnd.bank (hugeSlotProduct o e.atEnd.dest 0xca rfl bytes207979)
  have g : Put r (k+6) root 0x207982 6 (R r (k+6) 6 + R r (k+6) 0) :=
    put f.atEnd.bank (hugeAdd o f.atEnd.dest 0x48 0xc6 (by decide) rfl bytes20797f)
  have m : Put r (k+7) root 0x207985 3 (R r (k+7) 6) := put g.atEnd.bank
    (Channel.mov64RRStep o g.atEnd.dest 0x48 0xf3 (by decide) rfl bytes207982)
  have n : Put r (k+8) root 0x207989 3 (R r (k+8) 3 >>> 21) :=
    put m.atEnd.bank (Trap.shr64Imm8Step o m.atEnd.dest 0x48 0xeb 21 (by decide) rfl rfl bytes207985).1
  have cx : R r (k+9) 1 = num slot.val := by
    rw [n.other 1 (by decide),m.other 1 (by decide),g.other 1 (by decide),f.val,e.val,d.val,c.val,
      c.other 1 (by decide),b.val,b.other 7 (by decide),a.other 7 (by decide),di]
    exact hugeSlot32 slot
  have off : R r (k+7) 6 = hugeVaAt i + 0xfffffffe00000000 := by
    rw [g.val,f.other 6 (by decide),e.other 6 (by decide),d.other 6 (by decide),c.other 6 (by decide),
      b.other 6 (by decide),a.other 6 (by decide),si,f.other 0 (by decide),e.other 0 (by decide),
      d.other 0 (by decide),c.other 0 (by decide),b.other 0 (by decide),a.val]
  have tr := (((a.trail.trans b.trail).trans c.trail).trans d.trail).trans
    ((((e.trail.trans f.trail).trans g.trail).trans m.trail).trans n.trail)
  have tab := row.preserve (mem' := M r (k+9)) (fun x hx => tr.below x (by omega))
  have u : Put r (k+9) root 0x207991 0 (num (c6iMetalLayout.slotSize slot)) := by
    rw [←tab.slotSize]
    exact put n.atEnd.bank (Dispatch.load64Step o n.atEnd.dest 0x48 (by decide) 0
      (.abs (some 1) 3 0x20d0a0) (by decide) rfl rfl bytes207989
      (by change (R r (k+9) 1 <<< 3) + 0x20d0a0 = _; rw [cx]) tab.sizeRead)
  refine ⟨⟨u.atEnd,tr.trans u.trail⟩,u.val,?_,(u.other 1 (by decide)).trans cx,?_,?_,?_⟩
  · rw [u.other 4 (by decide),n.other 4 (by decide),m.other 4 (by decide),g.other 4 (by decide),
      f.other 4 (by decide),e.other 4 (by decide),d.other 4 (by decide),c.other 4 (by decide),
      b.other 4 (by decide),a.other 4 (by decide)]
  · rw [u.other 3 (by decide),n.val,m.val,off]; exact (hugeVaOffset hi).2.2
  · rw [u.other 6 (by decide),n.other 6 (by decide),m.other 6 (by decide),off]
  · rw [u.other 7 (by decide),n.other 7 (by decide),m.other 7 (by decide),g.other 7 (by decide),
      f.other 7 (by decide),e.other 7 (by decide),d.other 7 (by decide),c.other 7 (by decide),
      b.other 7 (by decide),a.other 7 (by decide),di]

theorem hugeMapCheck (o : Ordinary r) (h : Here r k root 0x207991)
    (lt : i < Hybrid.hugePages slot) (size : R r k 0 = num (c6iMetalLayout.slotSize slot))
    (regs : HugeMapIndex r k slot i sp) :
    Walk r k (k+10) root 0x2079c6 noWrite ∧ HugeMapIndex r (k+10) slot i sp := by
  obtain ⟨a,hf⟩ := hugeMapCmp o h 0x4000001 bytes207991
  have flag : cc (stage r (k+1)) 3 = true := by
    rw [cc,hf,size]; exact hugeSizeBranch slot
  have b : Keep r (k+1) root 0x20799d := keep a.atEnd.bank
    (cond8 o a.atEnd.dest 3 4 true flag bytes207997 (by decide))
  have c := op20799d o b.atEnd
  have d : Put r (k+3) root 0x2079a7 0 (R r (k+3) 0 >>> 21) :=
    put c.atEnd.bank (Trap.shr64Imm8Step o c.atEnd.dest 0x48 0xe8 21 (by decide) rfl rfl bytes2079a3).1
  have pages : R r (k+4) 0 = availablePages (num (c6iMetalLayout.slotSize slot)) := by
    rw [d.val,c.val,b.regs,a.regs,size]; rfl
  obtain ⟨e,fl⟩ := hugeMapCmp o d.atEnd 0x4000 bytes2079a7
  obtain ⟨mov,stable⟩ := hugeMov32 o e.atEnd.dest 0xba (by unfold MovImmOpcode; decide) 0x4000 bytes2079ad
  have f : Put r (k+5) root 0x2079b2 2 0x4000 := put e.atEnd.bank mov
  have g : Put r (k+6) root 0x2079b6 2
      (if cc (stage r (k+6)) 2 then R r (k+6) 0 else R r (k+6) 2) :=
    put f.atEnd.bank (hugeCmov o f.atEnd.dest 2 0x48 0xd0 (by decide) rfl bytes2079b2)
  have picked : R r (k+7) 2 = num (Hybrid.hugePages slot) := by
    change flags (stage r (k+6)) = flags (stage r (k+5)) at stable
    rw [g.val,cc,stable,fl,f.val,f.other 0 (by decide),e.regs,pages]
    exact hugeMin slot
  have m : Put r (k+7) root 0x2079bd 0 0xfffffffffffffff4 := put g.atEnd.bank
    (Trap.mov64Imm32Step o g.atEnd.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff4 bytes2079b6)
  have save (j : BitVec 5) (ax : j ≠ 0) (dx : j ≠ 2) : R r (k+8) j = R r k j := by
    rw [m.other j ax,g.other j dx,f.other j dx,e.regs,d.other j ax,c.other j ax,b.regs,a.regs]
  obtain ⟨cmp,last⟩ := Channel.cmp64RRStep o m.atEnd.dest 0x48 0xd3 (by decide) rfl bytes2079bd
  have n : Keep r (k+8) root 0x2079c0 := keep m.atEnd.bank cmp
  have below : cc (stage r (k+9)) 3 = false := by
    change flags _ = cmpSpec (R r (k+8) 3) (R r (k+8) 2) at last
    have := Hybrid.hugePages_le slot
    rw [cc,last,save 3 (by decide) (by decide),regs.bx,m.other 2 (by decide),picked,condHolds_3,
      Refine.cmpSpec_CF,Transfer.wordNat (by omega),Transfer.wordNat (by omega),decide_eq_true lt]
    rfl
  have u : Keep r (k+9) root 0x2079c6 := keep n.atEnd.bank
    (cond32 o n.atEnd.dest 3 0x92 false below bytes2079c0 (by decide))
  have hd := (((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail
  have tl := (((f.trail.trans g.trail).trans m.trail).trans n.trail).trans u.trail
  refine ⟨⟨u.atEnd,hd.trans tl⟩,?_,?_,?_,?_,?_⟩
  · rw [u.regs,n.regs,save 4 (by decide) (by decide),regs.ptr]
  · rw [u.regs,n.regs,save 1 (by decide) (by decide),regs.cx]
  · rw [u.regs,n.regs,save 3 (by decide) (by decide),regs.bx]
  · rw [u.regs,n.regs,save 6 (by decide) (by decide),regs.si]
  · rw [u.regs,n.regs,save 7 (by decide) (by decide),regs.di]

end VmClock
end JobChannel.HTTPS.Agent.Low
