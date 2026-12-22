import Kernel.Proofs.NicExecStart
import Kernel.Proofs.BranchJump

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem ip208ed0 : Site 0x208ed0 (ProcessRun.cmpDword (.rip 0x421b01) 0) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208ed7 : Site 0x208ed7 (Form.jcc 4 0x0c) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208ed9 : Site 0x208ed9 (Form.legacyStoreImm32 (.rip 0x421af9) 5) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208ee3 : Site 0x208ee3 (Form.jmp8 0x28) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip208ee5 : Site 0x208ee5 (Form.load32 0 (.rip 0x421af1)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208eeb : Site 0x208eeb (Form.cmp32 0xf8 4) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208eee : Site 0x208eee (Form.jcc 4 0x16) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208f06 : Site 0x208f06 (Form.xor32 0xff) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

variable {x y : View} {a : Addr}

theorem guardReport (pc : x.pc = 0x208f0d) (sp : x.regs[4] = 0x123fe90) :
    GuardCert 1 x (Called 0x20a130 0x208f12 0x123fe88 x) :=
  guardedCall ip208f0d pc (by decide +kernel) (by decide) (by decide)
    (by rw [sp]; decide) (by direct_guard []) (by decide)

theorem guardStop (pc : x.pc = 0x208f08) (sp : x.regs[4] = 0x123fe90) :
    GuardCert 1 x (Called 0x209420 0x208f0d 0x123fe88 x) :=
  guardedCall ip208f08 pc (by decide +kernel) (by decide) (by decide)
    (by rw [sp]; decide) (by direct_guard []) (by decide)

def dispatchView (x : View) : View :=
  let flag := memLoad x.ram 0x62a9d8 32
  ⟨if flag = 0 then 0x208ee5 else 0x208ed9,x.regs,(cmpSpec flag 0).store x.flags,x.ram⟩

private theorem taken_eq (a b : BitVec 32) :
    condHolds 4 (cmpSpec a b) = (a == b) := cmpSpec_ZF a b

theorem dispatch (pc : x.pc = 0x208ed0) :
    GuardCert 2 x (· = dispatchView x) := by
  refine GuardCert.cmpRipZero (a := 0x62a9d8) (next := 0x208ed7) ip208ed0
    (by decide +kernel) (by decide) pc (by direct_guard []) ?_
  refine GuardCert.jcc ip208ed7 0x208ee5 0x208ed9 (by decide +kernel)
    (by decide) (by decide) rfl ?_
  apply GuardCert.done
  simp only [dispatchView,StatusFlags.ofRFLAGS_store,taken_eq,beq_iff_eq]

def onlineView (x : View) : View :=
  ⟨0x208f0d,x.regs,(dispatchView x).flags,memStore x.ram 0x62a9dc 5#32⟩

theorem online (pc : x.pc = 0x208ed0) (up : memLoad x.ram 0x62a9d8 32 ≠ 0) :
    GuardCert 4 x (· = onlineView x) := by
  apply (dispatch pc).bind (m := 2)
  rintro _ rfl
  refine GuardCert.storeResult (next := 0x208ee3) ip208ed9
    (by decide +kernel) (by decide) (by simp only [dispatchView,ite_eq_right up]) ?_
  refine .issue ip208ee3 rfl ?_ (fun _ => .nil) (fun _ => .done rfl)
  change (0x208f0d#64).toNat < 2^30
  decide

theorem onlineReport (pc : x.pc = 0x208ed0) (sp : x.regs[4] = 0x123fe90)
    (up : memLoad x.ram 0x62a9d8 32 ≠ 0) :
    GuardCert 5 x (Called 0x20a130 0x208f12 0x123fe88 (onlineView x)) :=
  (online pc up).bind (m := 1) fun _ eq => eq.symm ▸ guardReport (x := onlineView x) rfl sp

def resultView (x : View) : View :=
  let code := memLoad x.ram 0x62a9dc 32
  ⟨if code = 4 then 0x208f06 else 0x208ef0,x.put 0 (code.setWidth 64),
    (cmpSpec code 4).store x.flags,x.ram⟩

theorem GuardCert.loadCode {n : Nat} {Q : View → Prop} {pc next : Addr} {d : BitVec 32}
    (site : Site pc (Form.load32 0 (.rip d)))
    (hd : pc+6+d.signExtend 64 = 0x62a9dc) (hf : pc+6 = next)
    (ip : x.pc = pc)
    (cont : GuardCert n ⟨next,x.put 0 ((memLoad x.ram 0x62a9dc 32).setWidth 64),x.flags,x.ram⟩ Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.pc+6+d.signExtend 64) 4
    rw [ip,hd]
    direct_guard []
  · change GuardCert n ⟨x.pc+6,x.put 0
      ((memLoad x.ram (x.pc+6+d.signExtend 64) 32).setWidth 64),x.flags,x.ram⟩ Q
    rw [ip,hd,hf]
    exact cont

theorem checkResult (pc : x.pc = 0x208ee5) :
    GuardCert 3 x (· = resultView x) := by
  let code := memLoad x.ram 0x62a9dc 32
  refine GuardCert.loadCode (next := 0x208eeb) ip208ee5 (by decide +kernel) (by decide) pc ?_
  refine .issue ip208eeb rfl trivial (fun _ => .nil) (fun _ => ?_)
  change GuardCert 1 ⟨0x208eee,x.put 0 (code.setWidth 64),
    (cmpSpec ((x.put 0 (code.setWidth 64))[0].setWidth 32) 4).store x.flags,x.ram⟩ _
  have low : (x.put 0 (code.setWidth 64))[0].setWidth 32 = code := by
    simp [View.put]
  rw [low]
  refine GuardCert.jcc ip208eee 0x208f06 0x208ef0 (by decide +kernel)
    (by decide) (by decide) rfl ?_
  apply GuardCert.done
  simp only [resultView,StatusFlags.ofRFLAGS_store,taken_eq,code,beq_iff_eq]

theorem offline (pc : x.pc = 0x208ed0) (down : memLoad x.ram 0x62a9d8 32 = 0) :
    GuardCert 5 x (· = resultView (dispatchView x)) := by
  apply (dispatch pc).bind (m := 3)
  rintro _ rfl
  exact checkResult (by simp only [dispatchView,ite_eq_left down])

structure StopCall (x y : View) : Prop where
  pc : y.pc = 0x209420
  sp : y.regs[4] = 0x123fe88
  arg : y.regs[7] = 0
  ram : y.ram = memStore x.ram 0x123fe88 0x208f0d#64
  read : memLoad y.ram 0x123fe88 64 = 0x208f0d

theorem stopCall (pc : x.pc = 0x208f06) (sp : x.regs[4] = 0x123fe90) :
    GuardCert 2 x (StopCall x) := by
  apply GuardCert.atPc pc
  guard_step ip208f06 with [Form.xor32]
  refine GuardCert.weaken (guardStop rfl (by simp [sp])) ?_
  intro y call
  refine ⟨call.pc,call.sp,?_,call.ram,call.read⟩
  rw [call.keep 7 (by decide) (by decide)]
  simp

end Kernel.Proofs.Direct.NicExec
