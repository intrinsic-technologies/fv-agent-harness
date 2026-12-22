import Harness.Proofs.VmMmap
import Harness.Proofs.VmHugeRange
import Harness.Proofs.HugeOps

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

theorem saveProcess (o : Ordinary r) (h : Here r k root 0x20b72a)
    (addr : R r k 5 + 0xffffffffffffffd0 = a) (ok : loc a 8) :
    Write r k root 0x20b72e a (R r k 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 5 (.d8 0xd0))
  have eq : am.addr (stage r k) 0x20b72e = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x20b72e a (R r k 7) := by
    rw [←eq]
    exact store h.dest 0x20b72e (R r k 7) wr
      (mov_m64_r64_effect_step_data 0x20b72a 0x48 (by decide) 7 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x20b72a 0x48 (by decide) 7 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes20b72a) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem mmapReturn (o : Ordinary r) (h : Here r l root 0x20ba75)
    {A : Nat → Prop} (tr : Trail r k l A) (ptr : R r l 4 = down sp 88)
    (words : Words (M r l) (down sp 48) (pickWords r k ret)) (low : ret.toNat < 2^32)
    (ax : R r l 0 = w) :
    Returned r k (l+8) root ret sp w A := by
  have a : Put r l root 0x20ba79 4 (R r l 4 + 40) := put h.bank
    (Channel.add64Imm8Step o h.dest 0x48 0xc4 40 (by decide) rfl rfl bytes20ba75)
  have ps : R r (l+1) 4 = down sp 48 := by
    rw [a.val,ptr,←show down sp 48 - 40 = down sp 88 from downSub sp 48 40]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨t,stk,res,_⟩ := framePop o a.atEnd bytes20ba79 bytes20ba7a bytes20ba7c
    bytes20ba7e bytes20ba80 bytes20ba82 bytes20ba83 ps k (words.above (Above.plain a.trail.below)) low
  exact ⟨⟨t.atEnd,tr.after (a.trail.trans t.trail)⟩,stk,res.trans ((a.other 0 (by decide)).trans ax)⟩

theorem fixedTest (o : Ordinary r) (h : Here r k root p)
    (part : Slice p [0x45,0x85,0xe4]) :
    Keep r k root (p+3) ∧ cc (stage r (k+1)) 4 = decide ((R r k 12).setWidth 32 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest (p+3)
    (test_r32_r32_rex_effect_step p 0x45 0xe4 (by decide) rfl)
    (test_r32_r32_rex_effect_exact p 0x45 0xe4 (by decide) rfl) h.dest.pc part rfl rfl
  have hf := e.flags
  change (testFlags ((R r k 12).setWidth 32 &&& (R r k 12).setWidth 32)).Allows (flags t) at hf
  rw [BitVec.and_self] at hf
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  rw [cc,(Fetched.result edge o).next o]
  exact Channel.testFlags_zf hf

theorem alignError (o : Ordinary r) (h : Here r k root p)
    (b : Slice p [0x48,0xc7,0xc0,0xea,0xff,0xff,0xff]) :
    Put r k root (p+7) 0 invalid ∧ cc (stage r (k+1)) 5 = cc (stage r k) 5 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest (p+7)
    (mov_r64_imm32_effect_step p 0x48 0xc0 (by decide) rfl rfl 0xffffffea)
    (mov_r64_imm32_effect_exact p 0x48 0xc0 (by decide) rfl rfl 0xffffffea)
    h.dest.pc b rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · rw [cc,cc,(Fetched.result edge o).next o]
    exact congrArg (condHolds 5) (e.agrees.agree .flags (by simp) rfl)

theorem mmapSub (o : Ordinary r) (h : Here r k root p) (rex modrm : UInt8)
    (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (part : Slice p [rex,0x29,modrm]) :
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    Put r k root (p+3) dst (R r k dst - R r k src) ∧
    flags (stage r (k+1)) = cmpSpec (R r k dst) (R r k src) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest (p+3)
    (sub_r64_r64_effect_step p rex modrm hr hm)
    (sub_r64_r64_effect_exact p rex modrm hr hm)
    h.dest.pc part rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.flags,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result edge o).next o]
    exact exactFlags e.flags

theorem fixedNop (o : Ordinary r) (h : Here r k root 0x20b7c2) :
    Keep r k root 0x20b7d0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  let pre : List UInt8 := [0x66,0x66,0x66,0x66,0x66,0x2e]
  have hlen : nopMemLen pre am = 14 := by decide
  obtain ⟨t,step,e⟩ := plain h.dest 0x20b7d0
    (nop_m_effect_step 0x20b7c2 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x20b7c2 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.dest.pc (by rw [show encodeNopM pre am = [0x66,0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] by decide]; exact bytes20b7c2) (by rw [hlen]; rfl) rfl
  exact keep h.bank (Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl))

end VmClock
end JobChannel.HTTPS.Agent.Low
