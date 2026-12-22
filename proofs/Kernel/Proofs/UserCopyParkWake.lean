import Kernel.Proofs.UserCopyScanReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open RunGuardCold (ParkWakeStore ParkWakeTick)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (stateWord retry_rax_free wake_free)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x : PlatformState} {k : Nat} {v : Fin 16}

theorem parkWakeOne (h : SlotModel.Ready w e x)
    (back : UserRun.TrapBacked x.cpu.external) (seg : SlotModel.Trap.Segments x)
    {pc dest : Addr} {op : Form} {d : Write}
    (site : SlotModel.Site pc op) (ip : x.cpu.RIP = pc)
    (g : op.guard (view x))
    (mx : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR)
    (eff : ∀ s, op.eval (view x) s = ⟨dest,x.cpu.GPR,x.cpu.RFLAGS,d⟩)
    (src : ParkWakeStore v pc x.cpu.GPR[0] d)
    (wait : stateWord x.cpu.external v = 2) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (WithNoEntry (ParkWakeTick v w e sig)) 1 k x (fun _ y =>
      SlotModel.Ready w e y ∧ UserRun.TrapBacked y.cpu.external ∧ SlotModel.Trap.Segments y ∧
      SlotModel.Kept x y ∧ SlotModel.DataKept x y ∧ SlotModel.Trap.Caches x y ∧ y.cpu.MXCSR = x.cpu.MXCSR ∧
      y.cpu.RIP = dest ∧ y.cpu.GPR = x.cpu.GPR ∧
      Frame Inputs (d.ram x.cpu.external) y.cpu.external) := by
  have skip : pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ pc ≠ FsRun.lm.rxCopyEntryPc := by
    rcases src with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have other : NoEntry pc := by
    rcases src with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> unfold NoEntry <;> decide
  have safe : NicExec.SafeJournal d.journal := by
    rcases src with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (retry_rax_free v x.cpu.GPR[0]).1
    exact (wake_free v).1
  refine Live.single (G := Resume.Eligible sig)
    (I := fun j a => Span e sig (SlotModel.Trap.Interruption w e sig) k x j a ∧ SlotModel.Ready w e a ∧
        UserRun.TrapBacked a.cpu.external ∧ SlotModel.Trap.Segments a ∧ SlotModel.Kept x a ∧
        SlotModel.DataKept x a ∧ SlotModel.Trap.Caches x a ∧ SlotModel.Trap.Matches (view x) (view a))
    ⟨.zero _ _,h,back,seg,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨path,ha,ba,sa,ka,da,ca,mt⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans ip
    have guard := site.stable mt.ordinary g
    obtain ⟨c,obs,edge,retired,post,bc,res,carry⟩ :=
      SlotModel.Trap.ordinary (op := op) ha ba clear (atSite.symm ▸ SlotModel.Trap.Site.ofSlot site) guard.1
    obtain ⟨_,issue,_⟩ := retired.bus
    rw [guard.2,eff] at issue res
    have mem : Frame Inputs (d.ram a.cpu.external) c.cpu.external := res.ordinary.mem
    have old := (stateWord.frame mt.ordinary.mem v).trans wait
    have value : ParkWakeStore v a.cpu.RIP a.cpu.GPR[0] d := by
      have same : a.cpu.GPR = x.cpu.GPR := mt.regs
      rw [same,atSite]
      exact src
    have ctrl : RunControl a := ⟨fun _ => atSite.symm ▸ site.bytes.1,ha.masked⟩
    refine ⟨c,obs,edge,⟨ParkWakeTick.issued (.inr ⟨_,retired⟩) ctrl old value
      (issue.beforeStore safe) issue.log mem,atSite.symm ▸ other⟩,
      ⟨post,bc,retired.segments sa,ka.trans retired.kept,da.trans retired.data,ca.trans retired.caches,
        (retired.mxcsrOf mx).trans (Schedule.trap_pauses_mxcsr path),res.pc,res.regs,?_⟩,carry⟩
    refine Frame.trans ?_ mem
    cases d with
    | none => exact mt.ordinary.mem
    | store addr val => exact mt.ordinary.mem.storeBoth addr val
  · rintro j a _ _ ⟨path,ha,ba,sa,ka,da,ca,mt⟩ go
    have atSite : a.cpu.RIP = pc := mt.pc.trans ip
    have text : inText a.cpu.RIP := atSite.symm ▸ site.bytes.1
    obtain ⟨_,z,c,r,t,p⟩ := SlotModel.Trap.handler he ha sa text go
    exact ⟨_,c,p.trip.detour
      ⟨ParkWakeTick.pause h.world (.enter p) ⟨fun _ => text,ha.masked⟩
        (fun eq => skip.1 (atSite.symm.trans eq)) (fun eq => skip.2 (atSite.symm.trans eq)),atSite.symm ▸ other⟩
      ⟨ParkWakeTick.pause h.world (.leave p) (SlotModel.FaultDispatch.Journal.mid p)
        (fun eq => absurd (p.trip.delivery.rip.symm.trans eq) (by decide))
        (fun eq => absurd (p.trip.delivery.rip.symm.trans eq) (by decide)),
        by rw [p.trip.delivery.rip]; unfold NoEntry; decide⟩,
      ⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,ka.trans p.kept,
        da.trans p.data,ca.trans p.caches,mt.trans p.matchesView⟩,p.consumes⟩

end Kernel.Proofs.Direct.CopyGuard

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
copy_scan_replay Kernel.Proofs.CopyScan [
  Kernel.Proofs.Direct.RunGuardCold.parkWakeOne => Kernel.Proofs.Direct.CopyGuard.parkWakeOne
] in Kernel.Proofs.Direct.RunGuardCold.ParkFacts.wakeTrace
  Kernel.Proofs.Direct.RunGuardCold.ParkHandler.advanceTrace
