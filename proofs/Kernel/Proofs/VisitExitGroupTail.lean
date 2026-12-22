import Kernel.Proofs.VisitExitGroup
import Kernel.Proofs.RunGuardPhysicalExitCarry
import Kernel.Proofs.RunGuardPhysicalReclaimOccupied
import Kernel.Proofs.FamilyExecCommitOrphan
import Kernel.Proofs.ProcessRunExecService
import Kernel.Proofs.ProcessRunExitCosted
import Kernel.Proofs.ProcessRunPendingKept
import Kernel.Proofs.UserFaultExitPeers
import Kernel.Proofs.NetRunPendingDenialFaultAnswer
import Kernel.Proofs.AssemblyPhysicalFamily
import Kernel.Proofs.AssemblyVisitUses
import Kernel.Proofs.ScheduleRunParkLocal
import Kernel.Proofs.RunGuardPhysicalReapSaved
import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint
import Kernel.Proofs.ProcessDescriptorsSweep

variable [Kernel.Proofs.NetworkConfig]

leaf_journal_in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal SlotModel.ProcessExit.exit_return

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (LaterUser)
open Kernel.Proofs.Direct.RunGuardCold (ExitReapTick ParkLocal ParkSlot ReapMemory)
open SlotModel.FaultDispatch (CleanupStep cleanupCost)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.ProcessRun (OrphanEntry exitStatus releaseCost releasedRam)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule SavedFrame)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a y z u : PlatformState} {i : Fin 16} {ip : Addr} {j k l n start : Nat} {V : Resume.Post}

theorem reapPlanOrigin (cut : AtCut VisitInvariant w e sig b start j a)
    (seen : ∃ t ≤ j, (traceWith e sig b t).cpu.CPL = 3)
    (origin : ServiceOrigin w e sig b j a)
    (roles : ProcessRun.Roles (traceWith e sig b) j)
    (path : Resume.PlanCost e sig (ExitReapTick w e sig) n j a V) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n j a V := by
  have act := cut.actual
  subst a
  have hb := cut.boot
  refine origin.guardPlan hb cut.covered cut.balance (cut.extra seen).calibrated
    cut.held path (fun edge step => step.checks hb.1 edge) ?_
  intro t cov history edge step
  obtain ⟨strong,cpu⟩ := step.checks (b := b) hb.1 edge
  have fr := step.frame hb.1
  obtain ⟨rx,io⟩ := step.guard hb rfl edge
  have clock := fr.accounts.mono (Q := SlotModel.NanoTime.Sys.clockBytes) fun _ hp => .inr (.inl hp)
  have rows : SlotModel.SysTransition.RowsAt e sig b t := by
    cases step with
    | release h => exact h.rows b rfl rfl
    | unmap h => exact (RunGuardCold.cleanupRows hb.1 h).actual
    | orphan h => exact (h.detail.rows fun _ hp => .inl (rowFileBytes hp)).actual
    | kernel h => exact (h.detail.rows fun _ hp => .inl (rowFileBytes hp)).actual
  refine ⟨fr.site rx cpu.priv io rows,fun cal => cal.frame (Nat.le_succ t) clock,
    fr.pid (ExitReapTick.roles history hb.1 rfl cut.covered roles)
      (step.parents hb.1 rfl rfl cov),
    VisitInvariant.afterRoles hb edge cpu strong.1.2 step.kernelEnd
      (step.family hb.1) (fun _ => .inr ?_) clock⟩
  obtain ⟨i0,z0,dev,reg,cv,prev⟩ := origin
  exact ⟨i0,z0,dev,reg,cv,prev.trans
    (history.map fun _ _ _ _ e' s => (s.checks (b := b) hb.1 e').2)⟩

theorem exitReap (h : AtExit w e sig b k n i ip l y) (hb : Booted pin w e b)
    (src : LaterUser w e sig b k (traceWith e sig b k) i) :
    ∃ m, Resume.PlanCost e sig (ExitReapTick w e sig) m l y (fun s u => ∃ jj c t z,
      Span e sig (FaultDispatch.AvoidTrap.Step
        (ReleaseP (UsedAt (releasedRam (view y) i 0x123fee0))) w e sig) l y jj c ∧
      Retains y.cpu.external c.cpu.external ∧
      (∀ q : Fin 16, q ≠ i → ∀ f : Fin 32,
        ramReadU32 c.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f) =
          ramReadU32 y.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f)) ∧
      (∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view y) i 0x123fee0) q) ∧
      Span e sig (CleanupStep w e sig) l y t z ∧
      Span e sig (FaultDispatch.PrepCleanup.Tick w e sig) jj c t z ∧
      OrphanEntry w e i 0x123fee0 0x201d6f y z ∧
      Span e sig (Log.Step w e sig) t z s u ∧
      SlotModel.Ready w e u ∧ KernelState u ∧ SlotModel.Kept z u ∧ SlotModel.DataKept z u ∧
      u.cpu.RIP = 0x201077 ∧ u.cpu.GPR[4] = 0x123fee0 ∧
      Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y)))
        u.cpu.external) := by
  have fetch : memLoad y.cpu.external ((0x123fee0 : Addr) + 40) 64 = 0x201d6f := by
    rw [show (0x123fee0 : Addr) + 40 = 0x123ff08 by decide]
    exact h.ret
  have sp : y.cpu.GPR[4] = (0x123fee0 : Addr) + 40#64 := by
    rw [h.sp]
    decide
  have rel := SlotModel.ProcessRun.releaseTrace (k := l) (sig := sig) hb.2.1
    (Trap.Selected.ofSlot h.selected) h.pc sp h.arg exitStackBase fetch (h.faultResources hb src)
    h.current
  have rc : Resume.PlanCost e sig (ExitReapTick w e sig)
      (releaseCost (view y) i 0x123fee0 + cleanupCost y.cpu.external i i) l y (fun t z => ∃ jj c,
        Span e sig (FaultDispatch.AvoidTrap.Step
          (ReleaseP (UsedAt (releasedRam (view y) i 0x123fee0))) w e sig) l y jj c ∧
        Retains y.cpu.external c.cpu.external ∧
        (∀ q : Fin 16, q ≠ i → ∀ f : Fin 32,
          ramReadU32 c.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f) =
            ramReadU32 y.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f)) ∧
        (∀ q, UsedAt c.cpu.external q → UsedAt (releasedRam (view y) i 0x123fee0) q) ∧
        Span e sig (CleanupStep w e sig) l y t z ∧
        Span e sig (FaultDispatch.PrepCleanup.Tick w e sig) jj c t z ∧
        OrphanEntry w e i 0x123fee0 0x201d6f y z) := by
    refine (rel.map (Q := ExitReapTick w e sig) fun _ _ _ _ _ hit => .release hit).bind
      (m := cleanupCost y.cpu.external i i) ?_
    rintro jj c ⟨visit,keepR,relSpan,sub⟩
    apply ((SlotModel.FaultDispatch.PrepCleanup.Physical.orphanTrace visit hb.2.1 exitStackBase
      h.selected.image (visit.entry.cr3.trans (h.root src))).map (Q := ExitReapTick w e sig)
      fun _ _ _ _ _ hit => .unmap hit).weaken
    rintro t z ⟨path,unmap,_,out⟩
    exact ⟨jj,c,relSpan,keepR,fun q ne f => visit.others exitStackBase ne f,sub,path,unmap,out⟩
  refine (RunGuardCold.Cost.bindVariable rc ?_).elim fun m total => ⟨_,total⟩
  rintro t z ⟨jj,c,relSpan,keepR,othersR,sub,path,unmap,out⟩
  have liveY : Transport.live ProcessRun.lm y i := .inl (h.runnable src)
  have plan := Occupied.followKernelSafe (sig := sig) (k := t) (i := i) (code := exitStatus (view y))
    (SlotModel.kernelHandler hb.2.1) out.machine.ready (orphanKernel h path out)
    out.pc out.regs.proc out.regs.statusWord (RunGuardCold.orphanLive liveY out.roles)
  refine ⟨_,(plan.history.map (Q := ExitReapTick w e sig)
    fun _ _ _ _ _ hit => .kernel hit).weaken ?_⟩
  rintro s u ⟨log,_,ready,seg,keep,data,_,v,⟨pc,regs,same⟩,mt⟩
  have fr := mt.mem
  rw [same] at fr
  have eq : u.cpu.GPR = v.regs := mt.regs
  refine ⟨jj,c,t,z,relSpan,keepR,othersR,sub,path,unmap,out,
    log.map (fun _ _ _ _ _ tick => tick.physical.logged),ready,seg,keep,data,
    mt.pc.trans pc,?_,fr⟩
  rw [eq]
  exact (regs 4 (by decide) (by simp)).trans out.sp

theorem exitEpilogue (disp : ExitDispatch i (view y))
    (out : OrphanEntry w e i 0x123fee0 0x201d6f y z)
    (pc : u.cpu.RIP = 0x201077) (sp : u.cpu.GPR[4] = 0x123fee0)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y)))
      u.cpu.external) :
    Registry.PC.PhysicalJournal.Cert 18 (view u)
      (fun v => AtSchedule v ∧ v.ram = u.cpu.external) := by
  have saved := SlotModel.ProcessRun.Orphan.final_saved exitStackBase mem out.saved
  have pop := SlotModel.ProcessRun.Family.ExecJournal.Checked.SlotModel.ProcessRun.exit_restore
    (x := view u) pc sp exitStackBase.area (by decide) saved
  refine Registry.PC.PhysicalJournal.Cert.bind (m := 12) pop fun v rr => ?_
  have outerFr := SlotModel.ProcessRun.Orphan.final_outer exitStackBase mem out.stack
  have back : memLoad v.ram 0x123ff18 64 = 0x200cae := by
    rw [rr.ram]
    exact (outerFr.load (windowInside (by decide) (by decide))).trans disp.back
  have outer : memLoad v.ram 0x123ff48 64 = 0x2070b2 := by
    rw [rr.ram]
    exact (outerFr.load (windowInside (by decide) (by decide))).trans disp.outer
  have notLive : ¬ Transport.live KernelLinkMap.pinned u i := fun hl =>
    ((SlotModel.ProcessRun.Orphan.final_live out mem i).mp hl).1 rfl
  have word : memLoad u.cpu.external (SysTransition.stateCell i) 32 =
      (Transport.procField KernelLinkMap.pinned u i 688).toBitVec :=
    (congrArg (fun a => memLoad u.cpu.external a 32) (SysTransition.state_field i)).trans
      (Direct.ProcessRun.field_load u i (off := 688) (by decide))
  have dead : memLoad v.ram (SysTransition.stateCell i) 32 ≠ 1 := by
    rw [rr.ram]
    exact fun eq => notLive
      (.inl (UInt32.toBitVec_inj.mp (word.symm.trans eq : _ = (1 : UInt32).toBitVec)))
  have ret := SlotModel.ProcessRun.Family.ExecJournal.Checked.SlotModel.ProcessExit.exit_return
    (i := i) rr.pc (rr.sp.trans exitLit) (rr.bx.trans disp.bx) (rr.r15.trans disp.stride)
    back outer dead
  rw [rr.ram] at ret
  exact ret

end Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup
