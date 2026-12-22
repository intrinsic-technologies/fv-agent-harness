import Kernel.Proofs.NicAdminChdirExits
import Kernel.Proofs.NicAdminGetcwdRoot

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

theorem cmpEq {n : Nat} (a b : BitVec n) : condHolds 4 (cmpSpec a b) = (a == b) := by
  change (a - b == 0) = _
  by_cases h : a = b
  · subst h
    simp
  · have ne : a - b ≠ 0 := fun e => h (by
      have := congrArg (· + b) e
      simp only [BitVec.sub_add_cancel] at this
      simpa using this)
    rw [beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr h]

structure ChdirBack (rs : Direct.ProcessRun.Regs) (y : View) : Prop where
  pc : y.pc = 0x204d4a
  sp : y.regs[4] = 0x123ff00
  bp : y.regs[5] = 0x123ff10
  bx : memLoad y.ram 0x123ff08 64 = rs[3]
  rbp : memLoad y.ram 0x123ff10 64 = rs[5]
  ret : memLoad y.ram 0x123ff18 64 = 0x200cae

theorem chdirUnwindAt {rs : Direct.ProcessRun.Regs} {y : View} {regs : Direct.ProcessRun.Regs}
    {fl : Addr} (h : ChdirBack rs y) (sp : regs[4] = 0x123ff00) :
    SysTransition.History.Safe.Proof 4 ⟨0x204d4f,regs,fl,y.ram⟩
      (fun z => ∃ u, ChdirReturned rs u z ∧ u.regs = regs ∧ u.ram = y.ram) :=
  (chdirUnwind (y := ⟨0x204d4f,regs,fl,y.ram⟩) ⟨rfl,sp,h.bx,h.rbp,h.ret⟩).weaken fun _ hz => ⟨_,hz,rfl,rfl⟩

theorem chdirErr {rs : Direct.ProcessRun.Regs} {y : View} (h : ChdirBack rs y)
    (nz : y.regs[0] ≠ 0) :
    SysTransition.History.Safe.Proof (2+4) y
      (fun z => ∃ u, ChdirReturned rs u z ∧ u.regs = y.regs ∧ u.ram = y.ram) := by
  have cz : (y.regs[0] == 0) = false := beq_eq_false_iff_ne.mpr nz
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d4a rfl sameMx) with []
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204d4d rfl sameMx)
    0x204d5e 0x204d4f (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204d4f) ?ip ?go
  case ip =>
    simp only [StatusFlags.ofRFLAGS_store]
    try simp only [rootTestZ']
    simp
    rw [rootTestZ',BitVec.and_self]
    exact cz
  case go =>
  exact chdirUnwindAt (y := y) h h.sp

end Kernel.Proofs.Direct.SlotModel.ProcessRun
