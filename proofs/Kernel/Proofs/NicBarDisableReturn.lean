import Kernel.Proofs.NicBarLinkLast
import Kernel.Proofs.NicExecQueueBranch
import Kernel.Proofs.BranchJump

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open LoaderBoundary.Direction (Guard mark)
open EntryRestore.Nic.Link (Output)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip209322 : Site 0x209322 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209324 : Site 0x209324 (Form.jcc32 4 0x88) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20932a : Site 0x20932a (Form.imm32 0xb9 16) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20932f : Site 0x20932f (Form.move32 0xd8) :=
  ⟨Form.move32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2093b2 : Site 0x2093b2 (Form.legacyStoreImm32 (.rip 0x421620) 3) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2093bc : Site 0x2093bc (Form.jmp32 0xfffffb0f) :=
  ⟨Form.jmp32_ok _,Form.jmp32_local _,by decide +kernel,by intro s t; rfl⟩

def copied (r : Regs) := Vector.set (Vector.set r 1 16) 0 ((r[3].setWidth 32).setWidth 64)

variable {v : View} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Nat} {x : PlatformState}

theorem test (ip : v.pc = 0x209322) :
    Guard 2 v (Output (if v.regs[0].setWidth 32 = 0 then 0x2093b2 else 0x20932a)
      v.regs v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite ip209322 (by decide) (by decide))
    (by intro x _; exact dfBit_store _ x.flags)) rfl trivial (fun _ => .nil) fun q => ?_
  let t := testSpec (oracleBit q.oracle) (v.regs[0].setWidth 32) (v.regs[0].setWidth 32)
  change Guard 1 ⟨0x209324,v.regs,t.store v.flags,v.ram⟩ _
  have dest : 0x209324#64 + 6 + (0x88#32).signExtend 64 = 0x2093b2 := by decide +kernel
  refine .issue (mark _ _ _ (payloadSite ip209324 (by decide) (by decide)) (fun _ _ => rfl))
    rfl ?_ (fun _ => .nil) fun _ => .done ⟨?_,rfl,rfl⟩
  · intro _
    change (0x209324#64 + 6 + (0x88#32).signExtend 64).toNat < 2^30
    rw [dest]
    decide
  · change (if condHolds 4 (StatusFlags.ofRFLAGS (t.store v.flags)) then
        0x209324#64 + 6 + (0x88#32).signExtend 64 else 0x20932a) = _
    simp only [dest,t,StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]

theorem accepted (ip : v.pc = 0x20932a) : Guard 2 v (Output 0x209331 (copied v.regs) v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite ip20932a (by decide) (by decide)) (fun _ _ => rfl))
    rfl trivial (fun _ => .nil) fun _ => ?_
  change Guard 1 ⟨0x20932f,Vector.set v.regs 1 16,v.flags,v.ram⟩ _
  refine .issue (mark _ _ _ (payloadSite ip20932f (by decide) (by decide)) (fun _ _ => rfl))
    rfl trivial (fun _ => .nil) fun _ => .done ⟨rfl,?_,rfl⟩
  let r := Vector.set v.regs 1 16
  change Vector.set r 0 ((r[3].setWidth 32).setWidth 64) = copied v.regs
  rw [show r[3] = v.regs[3] by simp [r]]
  rfl

theorem rejected (ip : v.pc = 0x2093b2) :
    Guard 2 v (Output 0x208ed0 v.regs (memStore v.ram 0x62a9dc 3#32)) := by
  refine LoaderBoundary.Direction.Checked.NicExec.GuardCert.storeResult
    (mark _ _ _ (payloadSite ip2093b2 (by decide) (by decide)) (fun _ _ => rfl))
    (next := 0x2093bc) (by decide +kernel) rfl ip ?_
  have dest : 0x2093bc#64 + 5 + (0xfffffb0f#32).signExtend 64 = 0x208ed0 := by decide +kernel
  refine .issue (mark _ _ _ (payloadSite ip2093bc (by decide) (by decide)) (fun _ _ => rfl))
    rfl ?_ (fun _ => .nil) fun _ => ?_
  · change (0x2093bc#64 + 5 + (0xfffffb0f#32).signExtend 64).toNat < 2^30
    rw [dest]
    decide
  · change Guard 0 ⟨0x2093bc#64 + 5 + (0xfffffb0f#32).signExtend 64,v.regs,v.flags,
      memStore v.ram 0x62a9dc 3#32⟩ _
    rw [dest]
    exact .done ⟨rfl,rfl,rfl⟩

variable [Kernel.Proofs.NetworkConfig]

theorem resume (he : EnvValid c6iMetalLayout e) (ready : Ready w e x) (ip : x.cpu.RIP = 0x209322)
    (ok : x.cpu.GPR[0].setWidth 32 ≠ 0) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 4 i x
      (fun j y => GroupSpan w e sig i x j y ∧ y.cpu.RIP = 0x209331 ∧ y.cpu.GPR = copied x.cpu.GPR) := by
  have cert := test (v := view x) ip
  refine (Ack.registers (i := i) (sig := sig) he ready cert).bind (m := 2) ?_
  rintro k z ⟨early,pc,regs⟩
  have next := accepted (v := view z) (pc.trans (ite_eq_right ok))
  apply (Ack.registers (i := k) (sig := sig) he early.ready next).weaken
  rintro j y ⟨last,rip,result⟩
  refine ⟨early.trans last,rip,?_⟩
  change y.cpu.GPR = copied z.cpu.GPR at result
  change z.cpu.GPR = x.cpu.GPR at regs
  rw [result,regs]

theorem fail (he : EnvValid c6iMetalLayout e) (ready : Ready w e x) (ip : x.cpu.RIP = 0x209322)
    (bad : x.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 4 i x
      (fun j y => LinkPoll.Part w e sig i x j y ∧ y.cpu.RIP = 0x208ed0 ∧
        y.cpu.GPR = x.cpu.GPR ∧ memLoad y.cpu.external 0x62a9dc 32 = 3) := by
  have cert := test (v := view x) ip
  refine (Ack.registers (i := i) (sig := sig) he ready cert).bind (m := 2) ?_
  rintro k z ⟨early,pc,regs⟩
  have next := rejected (v := view z) (pc.trans (ite_eq_left bad))
  have fr : Frame (LinkPoll.protectedByte w) z.cpu.external (memStore z.cpu.external 0x62a9dc 3#32) :=
    Frame.afterWrite _ 0x62a9dc 3#32 (.refl _) (by decide) fun _ hp lo hi => hp.2.1 ⟨lo,hi⟩
  apply (LinkPoll.runPart (i := k) (sig := sig) he early.ready next fr).weaken
  rintro j y ⟨last,rip,result,kept⟩
  have first : LinkPoll.Part w e sig i x k z :=
    ⟨early.ready,early.frame.mono fun _ hp => hp.1,early.string,early.path⟩
  have hit : Inside Inputs 0x62a9dc 4 := by direct_guard []
  exact ⟨first.trans last,rip,result.trans regs,
    (kept.load (n := 32) (hit.mono fun _ => Inputs.stable ready.cpu.world)).trans
      (read_back _ 0x62a9dc 3#32 (by decide) (by decide))⟩

end Kernel.Proofs.Direct.NicBar.LinkDisable
