import Kernel.Proofs.RunGuardPhysicalTrapWaiting
import Kernel.Proofs.NetRunPendingDenialFaultTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserRun (Prior UserMemory)
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (exitStatus)
open Kernel.Proofs.Direct.SlotModel.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (RestoreRoot slotNum)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j n : Nat}
  {base a b c x y d u : PlatformState} {i : Fin 16} {v : Int} {hv : Hardware v}

open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)

namespace Reap
abbrev WideCert := Registry.PC.Avoid.OtherCert (Widen WideKeep)

leaf_replay Kernel.Proofs.Direct.SlotModel.FaultDispatch keeping
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.WideKeep for
  wideRestorePop wideSchedule FaultExit.wideRestore

end Reap

abbrev ResumeTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  ScanLog.TrapTick (Widen WideKeep) w e sig

theorem ResumeTick.files {o : StepObs} (t : ResumeTick w e sig k a b o) :
    ProtectedFiles w e sig k a b o := by
  obtain ⟨⟨step,safe,fr⟩,ctrl⟩ := t.control.1.1
  exact ⟨⟨⟨⟨step,safe,fr.mono fun _ hp => .inl (.inl (.inl hp))⟩,ctrl⟩,t.control.2⟩,
    fr.mono fun _ hp => .inl (.inr hp)⟩

theorem ResumeTick.pop {o : StepObs} (t : ResumeTick w e sig k a b o) :
    ScanLog.TrapTick Registry.PC.ReapJournal.kept w e sig k a b o := by
  have sub : ∀ p, Registry.PC.ReapJournal.kept p → Widen WideKeep p := by
    rintro p ((role | files) | physical)
    · exact Widen.roles p role
    · exact .inl (.inr files)
    exact .inr physical
  obtain ⟨⟨step,safe,fr⟩,ctrl⟩ := t.control.1.1
  exact ⟨⟨⟨⟨⟨step,safe,fr.mono sub⟩,ctrl⟩,t.control.1.2⟩,t.control.2⟩,
    t.rx,t.stores.imp_right fun h => h.mono sub⟩

theorem FaultExit.scheduleTrace (call : FaultExit w e sig l i v hv a b)
    (ctx : Context w e c) (he : EnvValid c6iMetalLayout e)
    (root : c.cpu.CR3 = c6iMetalLayout.kernelPml4)
    (mem : UserMemory c.cpu.external) (pr : Prior sig k c)
    (gdt : WordAt c.cpu.external 0x1200018 0x00cf13000000ffff)
    (data : UserAccess.OrdinaryData c.cpu)
    (pc : c.cpu.RIP = 0x201077) (sp : c.cpu.GPR[4] = 0x123ff00)
    (saved : ProcessRun.ExitSaved b.cpu.GPR 0x123ff00 0x200d7d c.cpu.external)
    (fr : Frame (Window 0x123ff48 8) b.cpu.external c.cpu.external) :
    Resume.PlanCost e sig (ResumeTick w e sig) 11 k c
      (fun j d => AtScheduler w e sig j c d) := by
  have stable : ∀ p, Widen WideKeep p → Resume.StableByte w p := by
    intro p hp
    apply Trap.Inputs.stable ctx.ready.world
    rcases hp with ((main | ist) | files) | pass
    · exact .inl (SysTransition.protectedInput p main)
    · exact .inr ist
    · exact .inl (Registry.PC.Journal.kept_input (.inr files))
    · exact .inl pass.input
  have same : ∀ y, Scheduled (view c) y → Frame Trap.Ist c.cpu.external y.ram := by
    intro y run
    rw [run.ram]
    exact Frame.refl _
  have cert := ScanLog.otherSites (Reap.FaultExit.wideRestore call pc sp saved fr)
  have plan := ScanLog.followTrap (k := k) (sig := sig) (Trap.handler he) ctx.ready ctx.back
    ctx.segments stable cert (.refl _)
  apply plan.history.weaken
  rintro j d ⟨raw,_,ready,back,_,keep,regs,caches,_,y,run,mt⟩
  have path := raw.map (Q := Trap.MxControl (Widen WideKeep) w e sig) fun _ _ _ _ _ t => t.control
  have guardedPath := path.map (Q := Trap.Guarded Journal.Keep w e sig)
    fun _ _ _ _ _ step => ⟨step.1.1.1.1,step.1.1.1.2.1,step.1.1.1.2.2.mono fun _ hp => .inl (.inl hp)⟩
  have tmt := Journal.matchIst guardedPath mt (same y run)
  have checked := path.map (Q := Trap.Checked w e sig) fun _ _ _ _ _ step => step.1.1.1.1
  have sched := run.arrive tmt
  have ss := caches.stack ctx.ss
  obtain ⟨post,kernel⟩ := ctx.scheduler root ready back keep regs (caches.cs ctx.cs) ss sched
  have tabs := Trap.Checked.tables checked
  exact ⟨⟨post,kernel,sched,sched.current,keep,regs,ss⟩,
    ⟨Trap.Checked.priorBlock checked pr,Trap.Checked.memory checked ctx.ready ready keep mem back,
      tabs⟩,tabs.gdt gdt,⟨regs.ordinary data,post.busOff⟩⟩

theorem AtOrphan.rescheduleTrace (h : AtOrphan w e sig k x y i v hv l c j d)
    (he : EnvValid c6iMetalLayout e) (scan : Span e sig (CleanupStep w e sig) j d n u)
    (machine : ExitMachine w e u) (cache : Trap.Caches d u)
    (root : u.cpu.CR3 = c6iMetalLayout.kernelPml4)
    (pc : u.cpu.RIP = 0x201077) (sp : u.cpu.GPR[4] = 0x123ff00)
    (mem : Frame Direct.Inputs (ProcessRun.Orphan.result d.cpu.external i (exitStatus (view c)))
      u.cpu.external) :
    Resume.PlanCost e sig (ResumeTick w e sig) 11 n u (fun m z =>
      Span e sig (ProtectedFiles w e sig) n u m z ∧
      AfterScan w e sig i (exitStatus (view c)) j d n u m z) := by
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have saved := ProcessRun.Orphan.final_saved stack mem h.out.saved
  have outer := ProcessRun.Orphan.final_outer stack mem h.out.stack
  have fr : Frame (Window 0x123ff48 8) c.cpu.external u.cpu.external := by
    apply outer.mono
    intro p hp
    change 0x123ff28 ≤ p.toNat ∧ p.toNat < 0x1240000
    unfold Window at hp
    omega
  have path := h.path.trans scan
  have data := CleanupStep.dataBlock path
  have ctx := machine.context h.entry.call.context (h.out.caches.trans cache) data
  have prior := CleanupStep.priorBlock path h.entry.call.history.prior
  have gdt := (CleanupStep.tables path).gdt h.entry.call.gdt
  apply (FaultExit.scheduleTrace h.entry.call ctx he root machine.memory prior gdt
    (data.ordinary h.entry.fields.data) pc sp saved fr).history.weaken
  rintro m z ⟨raw,_,sched⟩
  have tail := raw.map (Q := ProtectedFiles w e sig) fun _ _ _ _ _ hit => ResumeTick.files hit
  refine ⟨tail,scan,mem,cache,tail.map fun _ _ _ _ _ s => s.1.1.1,sched,?_,sched.context.ready.masked⟩
  intro _
  rw [sched.arguments.1]
  unfold inText
  decide

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
