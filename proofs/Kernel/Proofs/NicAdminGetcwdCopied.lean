import Kernel.Proofs.NicAdminGetcwdEpilogue

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

structure GetcwdCopied (rs : Direct.ProcessRun.Regs) (L v : Addr) (y : View) : Prop where
  pc : y.pc = 0x204ff2
  sp : y.regs[4] = 0x123feb0
  value : y.regs[0] = v
  len : y.regs[13] = L
  saves : GetcwdSaves rs y.ram

def copyAnswer (L v : Addr) : Addr := if v = 0 then L else 0xfffffffffffffff2

structure GetcwdAnswered (L v : Addr) (y u : View) : Prop where
  pc : u.pc = 0x205000
  sp : u.regs[4] = 0x123feb0
  value : u.regs[0] = copyAnswer L v
  keep : KeepsRegs [0] y.regs u.regs
  ram : u.ram = y.ram

theorem copyTest (af : Bool) (v : Addr) :
    condHolds (4#4) (testSpec af v v) = (v == 0) := Direct.Form.test_equal af v

theorem getcwdCopiedTail {rs : Direct.ProcessRun.Regs} {L v : Addr} {y : View}
    (h : GetcwdCopied rs L v y) :
    SysTransition.History.Safe.Proof 3 y (GetcwdAnswered L v y) := by
  have sp := h.sp
  have ax := h.value
  have r13 := h.len
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ff2 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ff5 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ffc rfl sameMx) with []
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],?_,?_,rfl⟩
  · simp only [copyTest]
    simp [copyAnswer,ax,r13]
  · intro t ht kt
    simp at kt
    simp [Ne.symm kt]

theorem getcwdCopiedReturn {rs : Direct.ProcessRun.Regs} {L v : Addr} {y : View}
    (h : GetcwdCopied rs L v y) :
    SysTransition.History.Safe.Proof (3 + 8) y
      (fun z => ∃ u, GetcwdAnswered L v y u ∧ GetcwdReturned rs u z) := by
  refine (getcwdCopiedTail h).bind fun u hu => ?_
  have saves : GetcwdSaves rs u.ram := by
    rw [hu.ram]
    exact h.saves
  exact (getcwdUnwind ⟨hu.pc,hu.sp,saves⟩).weaken fun z hz => ⟨u,hu,hz⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
