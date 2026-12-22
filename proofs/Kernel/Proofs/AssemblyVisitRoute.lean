import Kernel.Proofs.AssemblyVisitReply
import Kernel.Proofs.AssemblySeekReplay

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked Safe.routeLseek
slot_driver_framed Safe.routeLseek
slot_driver_checked Safe.tail2083f8
slot_driver_framed Safe.tail2083f8
slot_driver_checked Safe.check_seek
slot_driver_framed Safe.check_seek

namespace Kernel.Proofs.Direct.SlotModel.SysSeek.Replay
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

theorem routedLseek (o : Origin s j i ip x) (nr : regRax (s j).cpu = 6) :
    SysTransition.Driver.Framed.Safe.Proof 185 x (fun u =>
      ∃ y, Fresh i x y ∧ SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae u) := by
  apply AvoidCert.bind (k := 23) (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num := (f.user _ o.regs).1.trans nr
  have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x2083f8 (number y) 12 :=
    num.symm ▸ SysTransition.Driver.Framed.Safe.routeLseek
  apply AvoidCert.bind (k := 2)
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (SysTransition.Driver.Framed.Safe.tail2083f8 h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp := keep 4 (by decide) (by decide)
  have stable (t : Nat) (ht : t < 32) (other : t ∉ [4,5]) : u.regs[t] = z.regs[t] := by
    rw [regs]
    exact popped_keep z t ht other
  refine ⟨y,f,?_,?_,keep,mem.trans h.mem,?_⟩
  · rw [nr]
    exact pc
  · intro low
    refine ⟨keep 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.toArgs.first,
      (stable 2 (by decide) (by decide)).trans h.toArgs.second,
      (stable 1 (by decide) (by decide)).trans h.toArgs.third,?_,sp,rfl⟩
    intro mm
    change number y = 19 at mm
    exact False.elim ((show (6 : Addr) ≠ 19 by decide) (num.symm.trans mm))
  · rw [sp,mem,h.mem,f.toCaller.returnWord]

omit [Kernel.Proofs.NetworkConfig] in
theorem historyMarker (h : Reply i x) (top : memLoad x.ram 0x123ff48 64 = 0x2070b2)
    (run : memLoad x.ram (stateCell i) 32 = 1)
    (nr : memLoad x.ram (raxCell i) 64 = 6) (eq : x.regs[0] = KernelObjects.Dispatch.kBlock) :
    SysTransition.Driver.Framed.Safe.Proof 16 x
      (fun y => AtSchedule y ∧ y.ram = memStore x.ram (raxCell i) x.regs[0]) := by
  have a := ProcessKill.Framed.Safe.check_runnable h
  rw [ite_eq_left run] at a
  have b := SysTransition.Driver.Framed.Safe.Cert.bind (m := 3) a fun _ post =>
    ProcessKill.Framed.Safe.check_block post
  rw [ite_eq_left eq] at b
  have c := SysTransition.Driver.Framed.Safe.Cert.bind (m := 2) b fun _ post =>
    SysTransition.Driver.Framed.Safe.check_seek post
  rw [ite_eq_left nr] at c
  apply SysTransition.Driver.Framed.Safe.Cert.bind (m := 7)
    (SysTransition.Driver.Framed.Safe.Cert.bind (m := 2) c fun _ post =>
      ProcessKill.Framed.Safe.result_store post)
  intro y post
  apply ProcessKill.Framed.Safe.unwind post
  refine (read_past _ _ _ _ _ ?_).trans top
  have := rax_nat i
  unfold Separate
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem historyWriteback (h : Reply i x) (top : memLoad x.ram 0x123ff48 64 = 0x2070b2)
    (run : memLoad x.ram (stateCell i) 32 = 1)
    (nr : memLoad x.ram (raxCell i) 64 = 6) :
    SysTransition.Driver.Framed.Safe.Proof (replyCost x.regs[0]) x
      (fun y => AtSchedule y ∧ y.ram = memStore x.ram (raxCell i) x.regs[0]) := by
  unfold replyCost
  by_cases eq : x.regs[0] = KernelObjects.Dispatch.kBlock
  · rw [ite_eq_left eq]
    exact historyMarker h top run nr eq
  rw [ite_eq_right eq]
  exact ProcessKill.Framed.Safe.Reply.nonblocking h top run eq

omit [Kernel.Proofs.NetworkConfig] in
theorem handlerAvoid (start : Entry i x y) (tables : FdTables y.ram) (bal : Balanced y.ram) :
    Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert ReleaseAll
      ((choose y.ram i y.regs[6] y.regs[2] y.regs[1]).steps +
        replyCost (choose y.ram i y.regs[6] y.regs[2] y.regs[1]).result) y
      (fun u => ∃ z, Returned y (choose y.ram i y.regs[6] y.regs[2] y.regs[1]) z ∧
        AtSchedule u ∧ u.ram = memStore z.ram (raxCell i)
          (choose y.ram i y.regs[6] y.regs[2] y.regs[1]).result) := by
  refine (run start.pc start.sp start.proc start.ret tables bal).bind fun z h => ?_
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
  exact (FsRecovery.SysClose.framedRelease (U := fun _ => True) back).weaken
    fun u post => ⟨z,h,post.1,post.2⟩

end Kernel.Proofs.Direct.SlotModel.SysSeek.Replay
