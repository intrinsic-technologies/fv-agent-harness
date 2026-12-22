import Kernel.Proofs.NicAdminWait
import Kernel.Proofs.NicExecStart
import Kernel.Proofs.PrepMapRegs

namespace Kernel.Proofs.Direct.NicAdmin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip208d66 : Site 0x208d66 (Form.imm32 0xbf 1) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208d6b : Site 0x208d6b (Form.imm32 0xbe 1) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208d70 : Site 0x208d70 (Form.call 0xebb) :=
  ⟨Form.call_ok _,Form.call_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208d75 : Site 0x208d75 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208d77 : Site 0x208d77 (Form.jcc32 4 0x153) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208d95 : Site 0x208d95 (Form.imm32 0xbf 8) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208d9a : Site 0x208d9a (Form.imm32 0xbe 8) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208d9f : Site 0x208d9f (Form.call 0xe8c) :=
  ⟨Form.call_ok _,Form.call_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208da4 : Site 0x208da4 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208da6 : Site 0x208da6 (Form.jcc32 4 0x124) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208db4 : Site 0x208db4 (Form.imm32 0xbf 9) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208db9 : Site 0x208db9 (Form.imm32 0xbe 1) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208dbe : Site 0x208dbe (Form.call 0xe6d) :=
  ⟨Form.call_ok _,Form.call_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip208dc3 : Site 0x208dc3 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208dc5 : Site 0x208dc5 (Form.jcc32 4 0x105) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

namespace ResetPhase

def beforeWait : ResetPhase → Addr
  | .cold => 0x208d66
  | .resetting => 0x208d95
  | .released => 0x208db4

def returnTo : ResetPhase → Addr
  | .cold => 0x208d75
  | .resetting => 0x208da4
  | .released => 0x208dc3

def passed : ResetPhase → Addr
  | .cold => 0x208d7d
  | .resetting => 0x208dac
  | .released => 0x208dcb

theorem return_low (r : ResetPhase) : r.returnTo.toNat < 2^30 := by
  cases r <;> decide

structure Prepared (r : ResetPhase) (x y : View) : Prop where
  pc : y.pc = 0x209c30
  sp : y.regs[4] = 0x123fe88
  args : Expected r y.regs
  regs : KeepsRegs [4,6,7] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fe88 r.returnTo
  back : memLoad y.ram 0x123fe88 64 = r.returnTo

variable {x : View}

theorem prepare (r : ResetPhase) (ip : x.pc = r.beforeWait) (sp : x.regs[4] = 0x123fe90) :
    GuardCert 3 x (Prepared r x) := by
  cases r
  case' cold =>
    apply GuardCert.atPc ip
    guard_step ip208d66 with [sp]
    guard_step ip208d6b with [sp]
    refine GuardCert.weaken (NicExec.guardedCall (dest := 0x209c30)
      (ret := 0x208d75) (stack := 0x123fe88) ip208d70 rfl (by decide +kernel)
      (by decide) (by decide) (by simp [sp]) (by direct_guard []) (by decide)) ?_
  case' resetting =>
    apply GuardCert.atPc ip
    guard_step ip208d95 with [sp]
    guard_step ip208d9a with [sp]
    refine GuardCert.weaken (NicExec.guardedCall (dest := 0x209c30)
      (ret := 0x208da4) (stack := 0x123fe88) ip208d9f rfl (by decide +kernel)
      (by decide) (by decide) (by simp [sp]) (by direct_guard []) (by decide)) ?_
  case' released =>
    apply GuardCert.atPc ip
    guard_step ip208db4 with [sp]
    guard_step ip208db9 with [sp]
    refine GuardCert.weaken (NicExec.guardedCall (dest := 0x209c30)
      (ret := 0x208dc3) (stack := 0x123fe88) ip208dbe rfl (by decide +kernel)
      (by decide) (by decide) (by simp [sp]) (by direct_guard []) (by decide)) ?_
  all_goals
    intro y call
    refine ⟨call.pc,call.sp,?_,?_,call.ram,call.read⟩
    · unfold Expected
      rw [call.keep 7 (by decide) (by decide),call.keep 6 (by decide) (by decide)]
      simp <;> decide
    · intro j hj ne
      simp at ne
      rw [call.keep j hj (by simp [ne.1])]
      simp [Ne.symm ne.2.1,Ne.symm ne.2.2]

def afterWait (r : ResetPhase) (rs : Regs) : Addr :=
  if rs[0].setWidth 32 = 0 then 0x208ed0 else r.passed

theorem branch (r : ResetPhase) (ip : x.pc = r.returnTo) :
    GuardCert 2 x (Probe.Branch (r.afterWait x.regs) x) := by
  cases r
  case' cold =>
    apply GuardCert.atPc ip
    refine .issue ip208d75 rfl trivial (fun _ => .nil) (fun z => ?_)
    change GuardCert 1 ⟨0x208d77,x.regs,(testSpec (oracleBit z.oracle)
      (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
    refine Probe.near ip208d77 0x208ed0 0x208d7d (by decide) (by decide) (by decide) rfl ?_
  case' resetting =>
    apply GuardCert.atPc ip
    refine .issue ip208da4 rfl trivial (fun _ => .nil) (fun z => ?_)
    change GuardCert 1 ⟨0x208da6,x.regs,(testSpec (oracleBit z.oracle)
      (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
    refine Probe.near ip208da6 0x208ed0 0x208dac (by decide) (by decide) (by decide) rfl ?_
  case' released =>
    apply GuardCert.atPc ip
    refine .issue ip208dc3 rfl trivial (fun _ => .nil) (fun z => ?_)
    change GuardCert 1 ⟨0x208dc5,x.regs,(testSpec (oracleBit z.oracle)
      (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
    refine Probe.near ip208dc5 0x208ed0 0x208dcb (by decide) (by decide) (by decide) rfl ?_
  all_goals
    refine GuardCert.done ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]
    rfl

end ResetPhase
end Kernel.Proofs.Direct.NicAdmin
