import Harness.Proofs.VmHugeFinish
import Harness.Proofs.VmHugeFixedReset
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
open Kernel.Spec.PageTable

variable {j u m : Nat}

theorem hugeFixedNop (o : Ordinary r) (h : Here r k root 0x20b965) :
    Keep r k root 0x20b970 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  let pre : List UInt8 := [0x66,0x66,0x2e]
  have hlen : nopMemLen pre am = 11 := by decide
  obtain ⟨t,step,e⟩ := plain h.dest 0x20b970
    (nop_m_effect_step 0x20b965 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x20b965 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.dest.pc (by rw [show encodeNopM pre am = [0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] by decide]; exact bytes20b965) (by rw [hlen]; rfl) rfl
  exact keep h.bank (Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl))

theorem op20b98a (o : Ordinary r) (h : Here r k root 0x20b98a) :
    Put r k root 0x20b990 0 (R r k 0 + 0x200000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x20b990
    (add_rax_imm32_effect_step 0x20b98a 0x48 0x200000 (by decide))
    (add_rax_imm32_effect_exact 0x20b98a 0x48 0x200000 (by decide))
    h.dest.pc bytes20b98a rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem hugeFixedInit (o : Ordinary r) (h : Here r k root 0x20b95a)
    (f : MmapFrame r u k slot sp ret) (first : R r k 14 = hugeVaAt i)
    (size : R r k 13 = num (0x200000*n)) (pos : 0 < n) (bd : i+n ≤ 16384) :
    Walk r k (k+5) root 0x20b970 noWrite ∧ MmapFrame r u (k+5) slot sp ret ∧
    R r (k+5) 12 = 0 ∧ R r (k+5) 13 = hugeVaAt (i+n) ∧ R r (k+5) 14 = hugeVaAt i := by
  have a : Put r k root 0x20b95d 13 (R r k 13 + R r k 14) := put h.bank
    (hugeAdd o h.dest 0x4d 0xf5 (by decide) rfl bytes20b95a)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o a.atEnd.dest 0x4d 0xf5 (by decide) rfl bytes20b95d
  have b : Keep r (k+1) root 0x20b960 := keep a.atEnd.bank cmp
  have last : R r (k+1) 13 = hugeVaAt (i+n) := by rw [a.val,size,first]; exact hugeVaStep i n
  have start : R r (k+1) 14 = hugeVaAt i := (a.other 14 (by decide)).trans first
  have flag : cc (stage r (k+2)) 6 = false := by
    change flags _ = cmpSpec (R r (k+1) 13) (R r (k+1) 14) at hf
    rw [cc,hf,last,start,belowOrEqual,hugeVaNat bd,hugeVaNat (by omega)]
    unfold hugePageSize
    exact decide_eq_false (by omega)
  have c : Keep r (k+2) root 0x20b962 := keep b.atEnd.bank
    (cond8 o b.atEnd.dest 6 0x3a false flag bytes20b960 (by decide))
  have d : Put r (k+3) root 0x20b965 12 0 := put c.atEnd.bank
    (Channel.xor32SelfRexStep o c.atEnd.dest 0x45 0xe4 (by decide) rfl rfl bytes20b962)
  have e := hugeFixedNop o d.atEnd
  have tr := (((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail
  exact ⟨⟨e.atEnd,tr⟩,f.move tr (by rw [e.regs,d.other 4 (by decide),c.regs,b.regs,a.other 4 (by decide)])
    (by rw [e.regs,d.other 5 (by decide),c.regs,b.regs,a.other 5 (by decide)]),
    by rw [e.regs,d.val],by rw [e.regs,d.other 13 (by decide),c.regs,b.regs,last],
    by rw [e.regs,d.other 14 (by decide),c.regs,b.regs,start]⟩

theorem hugeFixedCall (o : Ordinary r) (h : Here r l root 0x20b970) (room : Room sp 168)
    (f : MmapFrame r u l slot sp ret) (data : HugeGrowData r k root slot i n)
    (maps : HugeMaps r k l root slot (down sp 88) i j) (ge : i ≤ j) (lt : j < n)
    (cur : R r l 14 + R r l 12 = hugeVaAt j) :
    ∃ m, Here r m root 0x20b986 ∧ HugeMaps r k m root slot (down sp 88) i (j+1) ∧
      MmapFrame r u m slot sp ret ∧ (∀ x, callee x → x ≠ 4 → R r m x = R r l x) := by
  have a : Put r l root 0x20b974 6 (R r l 14 + (R r l 12 <<< 0) + 0) := put h.bank
    (Channel.lea64Step o h.dest 0x4b (by decide) 6 (.sib 14 (some 12) 0 .none) (by decide) rfl rfl bytes20b970)
  have b := (f.move a.trail (a.other 4 (by decide)) (a.other 5 (by decide))).arg o a.atEnd bytes20b974
  have pre := a.trail.trans b.trail
  obtain ⟨m,atTest,run,ptr,ok,regs⟩ := hugeMapNext o b.atEnd (room.more 88 (by decide))
    (by rw [b.other 4 (by decide),a.other 4 (by decide),f.ptr]) b.val
    (by rw [b.other 6 (by decide),a.val,BitVec.shiftLeft_zero,show ∀ w : Word, w + 0 = w from fun w => BitVec.add_zero w,cur])
    0xffffbfb3 bytes20b978 (by decide) (by decide) data (maps.post pre) ge lt
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o atTest.dest 0x48 0xc0 (by decide) rfl rfl bytes20b97d
  have c : Keep r m root 0x20b980 := keep atTest.bank test
  change cc _ 4 = decide (R r m 0 = 0) at hz
  have flag : cc (stage r (m+1)) 5 = false := by
    rw [cc,condHolds_5,←condHolds_4,←cc,hz,decide_eq_true ok]; rfl
  have t : Keep r (m+1) root 0x20b986 := keep c.atEnd.bank
    (cond32 o c.atEnd.dest 5 0xcd false flag bytes20b980 (by decide))
  have post := c.trail.trans t.trail
  have eq (x : BitVec 5) (hx : callee x) (ne : x ≠ 4) : R r (m+2) x = R r l x := by
    have n6 : x ≠ 6 := fun e => absurd (e ▸ hx : callee 6) (by unfold callee; decide)
    have n7 : x ≠ 7 := fun e => absurd (e ▸ hx : callee 7) (by unfold callee; decide)
    rw [t.regs,c.regs,regs x hx ne,b.other x n7,a.other x n6]
  have top := room.downNat 88 (by decide)
  have bot := room.lo
  have earlier := hugeVmAbove maps.trail (show j ≤ Hybrid.hugePages slot from by have := data.bound; omega) (by omega)
  have later := hugeVmAbove (run.post post).trail (show j+1 ≤ Hybrid.hugePages slot from by have := data.bound; omega) (by omega)
  exact ⟨_,t.atEnd,run.post post,f.advance (room.weaken (by decide))
    (fun x lo hi => (later x lo hi).trans (earlier x lo hi).symm)
    (by rw [t.regs,c.regs,ptr]) (eq 5 (by unfold callee; decide) (by decide)),eq⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
