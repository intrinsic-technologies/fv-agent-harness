import Harness.Proofs.HugeCapacity
import Harness.Proofs.HugeOffsets
import Harness.Proofs.VmRemove
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RR.Triple

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

private theorem hugeSubProc (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x49,0x29,0xc8]) :
    Changed r k root (p+3) 8 (R r k 8 - R r k 1) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p 0x49 0xc8 (by decide) rfl)
    (sub_r64_r64_effect_exact p 0x49 0xc8 (by decide) rfl) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

private theorem hugeScaleDown (o : Ordinary r) (h : Reached r k root 0x207a85) :
    Changed r k root 0x207a89 8 ((R r k 8).sshiftRight 4) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x207a89
    (sar_r64_imm8_effect_step 0x207a85 0x49 0xf8 4 (by decide) rfl rfl)
    (sar_r64_imm8_effect_exact 0x207a85 0x49 0xf8 4 (by decide) rfl rfl) h.pc bytes207a85 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

private theorem hugeRecoverSlot (o : Ordinary r) (h : Reached r k root 0x207a93) :
    Changed r k root 0x207a97 1 (BitVec.ofInt 64 ((R r k 1).toInt * (R r k 8).toInt)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x207a97
    (imul_r64_r64_effect_step 0x207a93 0x49 (by decide) 0xc8 rfl)
    (imul_r64_r64_effect_exact 0x207a93 0x49 (by decide) 0xc8 rfl) h.pc bytes207a93 rfl rfl
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem hugeMulIndex (slot : Fin 16) :
    BitVec.ofInt 64 ((0x823ee08fb823ee09#64).toInt *
      ((Sched.proc slot - 0x20d210).sshiftRight 4).toInt) = idx slot := by
  revert slot; decide +kernel

private theorem hugeLimitMove (o : Ordinary r) (h : Here r k root 0x207ac0) :
    Put r k root 0x207ac6 9 0x4000 ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h.dest 0x207ac6
    (mov_r32_imm32_rex_effect_step 0x207ac0 0x41 0xb9 (by decide) (by decide) 0x4000)
    (mov_r32_imm32_rex_effect_exact 0x207ac0 0x41 0xb9 (by decide) (by decide) 0x4000)
    h.dest.pc bytes207ac0 rfl rfl
  refine ⟨put h.bank (Fetched.change step o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

theorem hugeUnmapSlot (o : Ordinary r) (h : Here r k root 0x207a70)
    (di : R r k 7 = proc slot) (data : HugeData slot (M r k)) :
    Walk r k (k+12) root 0x207aae noWrite ∧ R r (k+12) 0 = 0x200000000 ∧
    R r (k+12) 1 = idx slot ∧ R r (k+12) 8 = idx slot ∧
    R r (k+12) 10 = num (c6iMetalLayout.slotSize slot) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 8 → j ≠ 9 → j ≠ 10 → R r (k+12) j = R r k j := by
  have a : Put r k root 0x207a7a 0 0x200000000 := put h.bank
    (Dispatch.mov64Imm64Step o h.dest 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide)
      0x200000000 bytes207a70)
  have b : Put r (k+1) root 0x207a7f 1 0x20d210 := put a.atEnd.bank
    (Channel.mov32Imm32Step o a.atEnd.dest 0xb9 (by unfold MovImmOpcode; decide) 0x20d210 bytes207a7a)
  have c : Put r (k+2) root 0x207a82 8 (R r (k+2) 7) := put b.atEnd.bank
    (Channel.mov64RRStep o b.atEnd.dest 0x49 0xf8 (by decide) rfl bytes207a7f)
  have d := put c.atEnd.bank (hugeSubProc o c.atEnd.dest bytes207a82)
  have e := put d.atEnd.bank (hugeScaleDown o d.atEnd.dest)
  have f : Put r (k+5) root 0x207a93 1 0x823ee08fb823ee09 :=
    put e.atEnd.bank (Dispatch.mov64Imm64Step o e.atEnd.dest 0x48 0xb9 (by decide)
      (by unfold MovImmOpcode; decide) 0x823ee08fb823ee09 bytes207a89)
  have g := put f.atEnd.bank (hugeRecoverSlot o f.atEnd.dest)
  have index : R r (k+7) 1 = idx slot := by
    rw [g.val,f.val,f.other 8 (by decide),e.val,d.val,c.val,c.other 1 (by decide),b.val,
      b.other 7 (by decide),a.other 7 (by decide),di]
    exact hugeMulIndex slot
  have t : Put r (k+7) root 0x207a9a 8 (((R r (k+7) 1).setWidth 32).setWidth 64) :=
    put g.atEnd.bank (Channel.mov32RRRexStep o g.atEnd.dest 0x41 0xc8 (by decide) rfl bytes207a97)
  have num8 : R r (k+8) 8 = idx slot := by
    rw [t.val,index]
    exact (show ∀ s : Fin 16, ((idx s).setWidth 32).setWidth 64 = idx s from by decide +kernel) slot
  have tr₁ := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  have tr₂ := ((e.trail.trans f.trail).trans g.trail).trans t.trail
  have pre := tr₁.trans tr₂
  have tab := data.preserve (mem' := M r (k+8)) (fun x hx => pre.below x (by omega))
  have v : Put r (k+8) root 0x207aa2 10 (num (c6iMetalLayout.slotSize slot)) := by
    rw [←tab.slotSize]
    exact put t.atEnd.bank (Dispatch.load64Step o t.atEnd.dest 0x4e (by decide) 2
      (.abs (some 8) 3 0x20d0a0) (by decide) rfl rfl bytes207a9a
      (by change (R r (k+8) 8 <<< 3) + 0x20d0a0 = _; rw [num8]; rfl) tab.sizeRead)
  have w : Put r (k+9) root 0x207aa5 9 (R r (k+9) 0) :=
    put v.atEnd.bank (Channel.mov64RRStep o v.atEnd.dest 0x49 0xc1 (by decide) rfl bytes207aa2)
  obtain ⟨cmp,hf⟩ := Channel.cmp64Imm32Step o w.atEnd.dest 0x49 0xfa 0x4000001
    (by decide) rfl rfl bytes207aa5
  have x : Keep r (k+10) root 0x207aac := keep w.atEnd.bank cmp
  have z : cc (stage r (k+11)) 2 = false := by
    change flags _ = cmpSpec (R r (k+10) 10) (0x4000001 : Word) at hf
    rw [cc,hf,w.other 10 (by decide),v.val,condHolds_2,Refine.cmpSpec_CF]
    exact decide_eq_false (Nat.not_lt_of_ge (hugeSize slot).1)
  have y : Keep r (k+11) root 0x207aae :=
    keep x.atEnd.bank (cond8 o x.atEnd.dest 2 0x23 false z bytes207aac (by decide))
  refine ⟨⟨y.atEnd,(((pre.trans v.trail).trans w.trail).trans x.trail).trans y.trail⟩,
    ?_,?_,?_,?_,fun j ax cx j8 j9 j10 => ?_⟩
  · rw [y.regs,x.regs,w.other 0 (by decide),v.other 0 (by decide),t.other 0 (by decide),
      g.other 0 (by decide),f.other 0 (by decide),e.other 0 (by decide),d.other 0 (by decide),
      c.other 0 (by decide),b.other 0 (by decide),a.val]
  · rw [y.regs,x.regs,w.other 1 (by decide),v.other 1 (by decide),t.other 1 (by decide),index]
  · rw [y.regs,x.regs,w.other 8 (by decide),v.other 8 (by decide),num8]
  · rw [y.regs,x.regs,w.other 10 (by decide),v.val]
  · rw [y.regs,x.regs,w.other j j9,v.other j j10,t.other j j8,g.other j cx,f.other j cx,
      e.other j j8,d.other j j8,c.other j j8,b.other j cx,a.other j ax]

theorem hugeUnmapBound (o : Ordinary r) (h : Here r k root 0x207aae)
    (ax : R r k 0 = 0x200000000) (size : R r k 10 = num (c6iMetalLayout.slotSize slot)) :
    Walk r k (k+7) root 0x207ad1 noWrite ∧
    R r (k+7) 9 = hugeVaAt (Hybrid.hugePages slot) ∧
    ∀ j, j ≠ 9 → j ≠ 10 → R r (k+7) j = R r k j := by
  have a : Put r k root 0x207ab5 10 (R r k 10 + 0xfffffffffc000000) :=
    put h.bank (hugeAddImm o h.dest 0x49 0xc2 0xfc000000 (by decide) rfl rfl bytes207aae)
  have b : Put r (k+1) root 0x207ab9 10 (R r (k+1) 10 >>> 21) :=
    put a.atEnd.bank (Trap.shr64Imm8Step o a.atEnd.dest 0x49 0xea 21 (by decide) rfl rfl bytes207ab5).1
  have pages : R r (k+2) 10 = availablePages (num (c6iMetalLayout.slotSize slot)) := by
    rw [b.val,a.val,size]
    rfl
  obtain ⟨cmp,hf⟩ := Channel.cmp64Imm32Step o b.atEnd.dest 0x49 0xfa 0x4000
    (by decide) rfl rfl bytes207ab9
  have c : Keep r (k+2) root 0x207ac0 := keep b.atEnd.bank cmp
  obtain ⟨d,stable⟩ := hugeLimitMove o c.atEnd
  have e : Put r (k+4) root 0x207aca 9
      (if cc (stage r (k+4)) 2 then R r (k+4) 10 else R r (k+4) 9) :=
    put d.atEnd.bank (hugeCmov o d.atEnd.dest 2 0x4d 0xca (by decide) rfl bytes207ac6)
  have picked : R r (k+5) 9 = num (Hybrid.hugePages slot) := by
    change flags (stage r (k+3)) = cmpSpec (R r (k+2) 10) (0x4000 : Word) at hf
    rw [e.val,cc,stable,hf,d.val,d.other 10 (by decide),c.regs,pages]
    exact hugeMin slot
  have f : Put r (k+5) root 0x207ace 9 (R r (k+5) 9 <<< 21) :=
    put e.atEnd.bank (hugeShl o e.atEnd.dest 0x49 0xe1 21 (by decide) rfl rfl bytes207aca)
  have g : Put r (k+6) root 0x207ad1 9 (R r (k+6) 9 + R r (k+6) 0) :=
    put f.atEnd.bank (hugeAdd o f.atEnd.dest 0x49 0xc1 (by decide) rfl bytes207ace)
  have tr := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  refine ⟨⟨g.atEnd,((tr.trans e.trail).trans f.trail).trans g.trail⟩,?_,fun j j9 j10 => ?_⟩
  · have bytes : R r (k+6) 9 = num (hugeBytes slot) := by
      rw [f.val,picked]
      exact (hugeSize slot).2.2
    rw [g.val,bytes,f.other 0 (by decide),e.other 0 (by decide),d.other 0 (by decide),c.regs,
      b.other 0 (by decide),a.other 0 (by decide),ax]
    exact hugeVaStop slot
  · rw [g.other j j9,f.other j j9,e.other j j9,d.other j j9,c.regs,b.other j j10,a.other j j10]

end VmClock
end JobChannel.HTTPS.Agent.Low
