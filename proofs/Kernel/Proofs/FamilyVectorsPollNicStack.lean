import Kernel.Proofs.FamilyVectorsPollNicCode

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x : View}

theorem pushed_keep {rs : Regs} {v : Addr} : KeepsRegs [0,1,4,5] rs (rs.set 4 v (by decide)) := by
  intro j hj kj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kj
  have k4 : j ≠ 4 := fun e => kj (.inr (.inr (.inl e)))
  simp [Ne.symm k4]

theorem txSpaceK (ip : x.pc = 0x209490) (call : NetRun.Ready.Caller s ret x)
    (lo : 0x1220008 ≤ s.toNat) (hi : s.toNat ≤ 0x1240000) :
    SCert 7 x (NetRun.Ready.Returned s ret x) := by
  have sp : x.regs[4] = s := call.sp
  have off : (s-8).toNat = s.toNat-8 := call.offset
  apply SCert.atPc ip
  s_store NetRun.Ready.ip209490 tame (tame_pc (by decide) mxField_rfl)
    with [sp]
  · exact call.room
  · in_stack [off]
  exact Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.txTail rfl call
    ⟨by simp,pushed_keep,rfl⟩

theorem rxOfflineK (ip : x.pc = 0x209690) (call : NetRun.Ready.Caller s ret x)
    (off : memLoad x.ram 0x62a9d8 32 = 0) : SCert 4 x (NetRun.Ready.Returned s ret x) :=
  Local.Kernel.Proofs.Direct.SlotModel.NetRun.Ready.rxOffline ip call off

theorem rxStartK (ip : x.pc = 0x209690) (call : NetRun.Ready.Caller s ret x)
    (on : memLoad x.ram 0x62a9d8 32 ≠ 0)
    (lo : 0x1220008 ≤ s.toNat) (hi : s.toNat ≤ 0x1240000) :
    SCert 9 x (NetRun.Ready.AtTest s x) := by
  have sp : x.regs[4] = s := call.sp
  have off : (s-8).toNat = s.toNat-8 := call.offset
  refine (Local.Kernel.Proofs.Direct.SlotModel.NetRun.Ready.rxGate ip).bind (m := 7) ?_
  rintro _ rfl
  simp only [Direct.ProcessRun.tested,ite_eq_right on]
  s_store NetRun.Ready.ip209699 tame (tame_pc (by decide) mxField_rfl)
    with [sp]
  · exact call.room
  · in_stack [off]
  exact Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.rxStartTail rfl call
    ⟨by simp,pushed_keep,rfl⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
