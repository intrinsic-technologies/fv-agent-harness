import Kernel.Proofs.FsSyscallSeekRun
import Kernel.Proofs.FsSyscallCloseRoute
import Kernel.Proofs.SlotModelRejection

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
slot_history Safe.routeLseek
slot_history Safe.tail2083f8
slot_history Safe.check_seek
end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.SysSeek
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep Reply
  AtSchedule raxCell stateCell state_nat rax_nat rax_field)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.KernelObjects.FdPipe (FdTables)
open Kernel.Proofs.Direct.FsRun (Balanced)
open SysRead.Secure (procBytes)
open Kernel.Proofs.Direct.Schedule (procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x y z u : View}

theorem historyMarker (h : Reply i x) (top : memLoad x.ram 0x123ff48 64 = 0x2070b2)
    (run : memLoad x.ram (stateCell i) 32 = 1)
    (nr : memLoad x.ram (raxCell i) 64 = 6) (eq : x.regs[0] = KernelObjects.Dispatch.kBlock) :
    SysTransition.History.Safe.Proof 16 x
      (fun y => AtSchedule y ∧ y.ram = memStore x.ram (raxCell i) x.regs[0]) := by
  have a := SysTransition.History.Safe.check_runnable h
  rw [ite_eq_left run] at a
  have b := SysTransition.History.Safe.Cert.bind (m := 3) a fun _ post =>
    SysTransition.History.Safe.check_block post
  rw [ite_eq_left eq] at b
  have c := SysTransition.History.Safe.Cert.bind (m := 2) b fun _ post =>
    SysTransition.History.Safe.check_seek post
  rw [ite_eq_left nr] at c
  apply SysTransition.History.Safe.Cert.bind (m := 7)
    (SysTransition.History.Safe.Cert.bind (m := 2) c fun _ post =>
      SysTransition.History.Safe.result_store post)
  intro y post
  apply SysTransition.History.Safe.unwind post
  refine (read_past _ _ _ _ _ ?_).trans top
  have := rax_nat i
  unfold Separate
  simp only [BitVec.reduceToNat]
  omega

theorem historyWriteback (h : Reply i x) (top : memLoad x.ram 0x123ff48 64 = 0x2070b2)
    (run : memLoad x.ram (stateCell i) 32 = 1)
    (nr : memLoad x.ram (raxCell i) 64 = 6) :
    SysTransition.History.Safe.Proof (replyCost x.regs[0]) x
      (fun y => AtSchedule y ∧ y.ram = memStore x.ram (raxCell i) x.regs[0]) := by
  unfold replyCost
  by_cases eq : x.regs[0] = KernelObjects.Dispatch.kBlock
  · rw [ite_eq_left eq]
    exact historyMarker h top run nr eq
  rw [ite_eq_right eq]
  exact SysTransition.History.Safe.Reply.nonblocking h top run eq

theorem handlerAvoid (start : Entry i x y) (tables : FdTables y.ram) (bal : Balanced y.ram) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll
      ((choose y.ram i y.regs[6] y.regs[2] y.regs[1]).steps +
        replyCost (choose y.ram i y.regs[6] y.regs[2] y.regs[1]).result) y
      (fun u => ∃ z, Returned y (choose y.ram i y.regs[6] y.regs[2] y.regs[1]) z ∧
        AtSchedule u ∧ u.ram = memStore z.ram (raxCell i)
          (choose y.ram i y.regs[6] y.regs[2] y.regs[1]).result) := by
  refine (Body.run start.pc start.sp start.proc start.ret tables bal).bind fun z h => ?_
  have rep : Reply i z := ⟨h.pc,h.sp,
    (h.keep 3 (by decide) (by decide)).trans start.bx,
    (h.keep 15 (by decide) (by decide)).trans start.stride⟩
  have state : memLoad z.ram (stateCell i) 32 = 1 := by
    refine (h.process.load (n := 32) ?_).trans start.state
    unfold Inside procBytes
    rw [state_nat]
    exact ⟨by omega,by omega,by intro p lo hi; omega⟩
  have nr : memLoad z.ram (raxCell i) 64 = 6 := by
    rw [rax_field]
    exact ((h.saved start 14 (by decide)).read.trans start.number)
  have back := historyWriteback rep (h.top.trans start.top) state nr
  rw [h.ax] at back
  exact (FsRecovery.SysClose.history_release (U := fun _ => True) back).weaken
    fun u post => ⟨z,h,post.1,post.2⟩

end Kernel.Proofs.Direct.SlotModel.SysSeek
