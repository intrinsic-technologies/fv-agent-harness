import Harness.Proofs.HugeOffsets
import Harness.Proofs.VmMunmapHugeCheck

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

theorem hugeMapAlign (o : Ordinary r) (h : Here r k root 0x207946) :
    Put r k root 0x20794c 1 (((R r k 1).setWidth 32 &&& 0x1fffff).setWidth 64) ∧
    cc (stage r (k+1)) 4 = decide (((R r k 1).setWidth 32 &&& 0x1fffff) = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x20794c
    (and_r32_imm32_effect_step 0x207946 0xe1 0x1fffff rfl rfl)
    (and_r32_imm32_effect_exact 0x207946 0xe1 0x1fffff rfl rfl)
    h.dest.pc bytes207946 rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl
  · rw [cc,(Fetched.result edge o).next o]
    exact Channel.testFlags_zf (v := ((R r k 1).setWidth 32 &&& 0x1fffff)) e.flags

theorem hugeMapGuard (o : Ordinary r) (h : Here r k root 0x207930)
    (si : R r k 6 = hugeVaAt i) (hi : i ≤ 16384) :
    Walk r k (k+7) root 0x207952 noWrite ∧ ∀ j, j ≠ 0 → j ≠ 1 → R r (k+7) j = R r k j := by
  have a : Put r k root 0x207933 0 (R r k 6) := put h.bank
    (Channel.mov64RRStep o h.dest 0x48 0xf0 (by decide) rfl bytes207930)
  obtain ⟨shift,nz⟩ := Trap.shr64Imm8Step o a.atEnd.dest 0x48 0xe8 33 (by decide) rfl rfl bytes207933
  have b : Put r (k+1) root 0x207937 0 (R r (k+1) 0 >>> 33) := put a.atEnd.bank shift
  obtain ⟨c,flagsEq⟩ := anonInvalid o b.atEnd bytes207937
  have above : cc (stage r (k+3)) 4 = false := by
    have ne : cc (stage r (k+2)) 5 = !((R r (k+1) 0 >>> 33) == 0) := nz (by decide)
    rw [a.val,si,cc,condHolds_5] at ne
    have eq := congrArg Bool.not ne
    simp only [Bool.not_not] at eq
    rw [cc,flagsEq,condHolds_4,eq,Bool.eq_false_iff,Ne,beq_iff_eq,hugeBaseTest,hugeVaNat hi]
    omega
  have d : Keep r (k+3) root 0x207944 := keep c.atEnd.bank
    (cond32 o c.atEnd.dest 4 0x122 false above bytes20793e (by decide))
  have e : Put r (k+4) root 0x207946 1 (((R r (k+4) 6).setWidth 32).setWidth 64) := put d.atEnd.bank
    (Channel.mov32RRStep o d.atEnd.dest 0xf1 rfl bytes207944)
  obtain ⟨f,z⟩ := hugeMapAlign o e.atEnd
  have align : cc (stage r (k+6)) 5 = false := by
    rw [neBit,Z,z,e.val,d.regs,c.other 6 (by decide),b.other 6 (by decide),a.other 6 (by decide),
      si,BitVec.setWidth_setWidth (by decide),BitVec.setWidth_eq,hugeVaAlign hi]
    rfl
  have g : Keep r (k+6) root 0x207952 := keep f.atEnd.bank
    (cond32 o f.atEnd.dest 5 0x114 false align bytes20794c (by decide))
  have pre := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  refine ⟨⟨g.atEnd,pre.trans ((e.trail.trans f.trail).trans g.trail)⟩,fun j ax cx => ?_⟩
  rw [g.regs,f.other j cx,e.other j cx,d.regs,c.other j ax,b.other j ax,a.other j ax]

theorem hugeMapPush (o : Ordinary r) (h : Here r k root 0x207952)
    (room : Room sp 56) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) :
    Walk r k (k+8) root 0x207960 (localStack sp) ∧ R r (k+8) 4 = down sp 56 ∧
    R r (k+8) 6 = R r k 6 ∧ R r (k+8) 7 = R r k 7 ∧
    Words (M r (k+8)) (down sp 48) (pickWords r k ret) := by
  obtain ⟨s,ps,_,regs,words⟩ := framePush o h bytes207952 bytes207953 bytes207956
    bytes207958 bytes20795a bytes20795c bytes20795e (room.weaken (by decide)) ptr top
  have u : Pushed r (k+7) root 0x207960 (down sp 56) (R r (k+7) 0) :=
    push o s.atEnd.dest (by change R r (k+7) 4 - 8 = _; rw [ps]; exact downSub sp 48 8)
      (room.push s.atEnd.bank 56 (by decide)) 0x50 (by unfold PushOpcode; decide) bytes20795f
  have a := pushed s.atEnd.bank u
  have bot := room.lo
  refine ⟨⟨a.atEnd,s.trail.trans (a.trail.widen ?_)⟩,a.ptr,
    (a.other 6 (by decide)).trans (regs 6 (by decide) (by decide)),
    (a.other 7 (by decide)).trans (regs 7 (by decide) (by decide)),words.above ?_⟩
  · unfold area localStack; rw [room.downNat 56 (by decide)]; omega
  · intro x lo hi
    apply a.trail.byte x (.inl hi)
    rw [room.downNat 48 (by decide)] at lo
    unfold area
    rw [room.downNat 56 (by decide)]
    omega

theorem hugeMapReturn (o : Ordinary r) (h : Here r k root 0x207a56)
    (ptr : R r k 4 = down sp 56) (entry : Nat)
    (words : Words (M r k) (down sp 48) (pickWords r entry ret)) (low : ret.toNat < 2^32) :
    Returned r k (k+9) root ret sp 0 noWrite ∧
    ∀ j, callee j → j ≠ 4 → R r (k+9) j = R r entry j := by
  have a : Put r k root 0x207a58 0 0 := put h.bank
    (Channel.xor32SelfStep o h.dest 0xc0 rfl rfl bytes207a56)
  have b : Put r (k+1) root 0x207a5c 4 (R r (k+1) 4 + 8) := put a.atEnd.bank
    (Channel.add64Imm8Step o a.atEnd.dest 0x48 0xc4 8 (by decide) rfl rfl bytes207a58)
  have ps : R r (k+2) 4 = down sp 48 := by
    rw [b.val,a.other 4 (by decide),ptr,←show down sp 48 - 8 = down sp 56 from downSub sp 48 8]
    exact BitVec.sub_add_cancel _ _
  have tr := a.trail.trans b.trail
  obtain ⟨t,stk,res,saved⟩ := framePop o b.atEnd bytes207a5c bytes207a5d bytes207a5f
    bytes207a61 bytes207a63 bytes207a65 bytes207a66 ps entry (words.above (Above.plain tr.below)) low
  exact ⟨⟨⟨t.atEnd,tr.trans t.trail⟩,stk,res.trans ((b.other 0 (by decide)).trans a.val)⟩,saved⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
