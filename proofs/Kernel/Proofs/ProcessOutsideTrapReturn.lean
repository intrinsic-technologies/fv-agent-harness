import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.ProcessOutExecRelease
import Kernel.Proofs.RunGuardPhysicalFaultReturn
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.PrepMapSeekChoice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Fault
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open NetRun.DenialVisit (Widen)
open SlotModel.FaultDispatch
open SlotModel.ProcessRun (exitStatus)
open SlotModel.SysSeek (ReadByte)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option pp.structureInstances false

def ReturnBytes (p : Addr) : Prop := WideKeep p ∨ ReadByte p

copy_replay Kernel.Proofs.OutsideTrapReturn [
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.WideKeep =>
    Kernel.Proofs.Direct.ProcessOutside.Fault.ReturnBytes
] in Kernel.Proofs.Direct.SlotModel.FaultDispatch.Reap.FaultExit.wideRestore

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j n : Nat}
  {a b c x y d u : PlatformState} {i : Fin 16} {v : Int} {hv : Hardware v} {o : StepObs}

theorem returnTick (t : ScanLog.TrapTick (Widen ReturnBytes) w e sig k a b o) :
    WithUpdate (ProtectedFiles w e sig) k a b o := by
  obtain ⟨⟨step,safe,fr⟩,ctrl⟩ := t.control.1.1
  exact ⟨⟨⟨⟨⟨step,safe,fr.mono fun _ hp => .inl (.inl (.inl (.inl hp)))⟩,ctrl⟩,t.control.2⟩,
    fr.mono fun _ hp => .inl (.inl (.inr hp))⟩,
    metadata (fr.mono fun _ hp => .inl (.inr (.inl (.inl hp))))⟩

theorem reschedule (h : AtOrphan w e sig k x y i v hv l c j d)
    (he : EnvValid c6iMetalLayout e) (scan : Span e sig (CleanupStep w e sig) j d n u)
    (machine : ExitMachine w e u) (cache : SlotModel.Trap.Caches d u)
    (root : u.cpu.CR3 = c6iMetalLayout.kernelPml4)
    (pc : u.cpu.RIP = 0x201077) (sp : u.cpu.GPR[4] = 0x123ff00)
    (mem : Frame Direct.Inputs (SlotModel.ProcessRun.Orphan.result d.cpu.external i
      (exitStatus (view c))) u.cpu.external) :
    Resume.PlanCost e sig (WithUpdate (ProtectedFiles w e sig)) 11 n u
      (AfterScan w e sig i (exitStatus (view c)) j d n u) := by
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have saved := SlotModel.ProcessRun.Orphan.final_saved stack mem h.out.saved
  have outer := SlotModel.ProcessRun.Orphan.final_outer stack mem h.out.stack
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
  have stable : ∀ p, Widen ReturnBytes p → Resume.StableByte w p := by
    intro p hp
    apply SlotModel.Trap.Inputs.stable ctx.ready.world
    rcases hp with (((main | ist) | files) | table) | pass
    · exact .inl (SlotModel.SysTransition.protectedInput p main)
    · exact .inr ist
    · exact .inl (Registry.PC.Journal.kept_input (.inr files))
    · exact .inl (ReadByte.input table)
    exact .inl pass.input
  have cert := Kernel.Proofs.OutsideTrapReturn.Kernel.Proofs.Direct.SlotModel.FaultDispatch.Reap.FaultExit.wideRestore
    h.entry.call pc sp saved fr
  have plan := ScanLog.followTrap (k := n) (sig := sig) (SlotModel.Trap.handler he) ctx.ready
    ctx.back ctx.segments stable (ScanLog.otherSites cert) (.refl _)
  apply (plan.history.map (Q := WithUpdate (ProtectedFiles w e sig))
    fun _ _ _ _ _ hit => returnTick hit).weaken
  rintro m z ⟨raw,_,ready,back,_,keep,regs,caches,_,result,run,mt⟩
  have guarded := raw.map (Q := SlotModel.Trap.Guarded Journal.Keep w e sig)
    fun _ _ _ _ _ s => ⟨s.control.1.1.1.1,s.control.1.1.1.2.1,
      s.control.1.1.1.2.2.mono fun _ hp => .inl (.inl (.inl hp))⟩
  have same : Frame SlotModel.Trap.Ist u.cpu.external result.ram := by
    rw [run.ram]
    exact Frame.refl _
  have sched := run.arrive (Journal.matchIst guarded mt same)
  have tail := raw.map (Q := ProtectedFiles w e sig) fun _ _ _ _ _ s => (returnTick s).1
  have checked := raw.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ s => s.control.1.1.1.1
  have ss := caches.stack ctx.ss
  obtain ⟨post,kernel⟩ := ctx.scheduler root ready back keep regs (caches.cs ctx.cs) ss sched
  have tabs := SlotModel.Trap.Checked.tables checked
  have after : AtScheduler w e sig m u z :=
    ⟨⟨post,kernel,sched,sched.current,keep,regs,ss⟩,
      ⟨SlotModel.Trap.Checked.priorBlock checked prior,
        SlotModel.Trap.Checked.memory checked ctx.ready ready keep machine.memory back,tabs⟩,
      tabs.gdt gdt,⟨regs.ordinary (data.ordinary h.entry.fields.data),post.busOff⟩⟩
  refine ⟨scan,mem,cache,tail.map fun _ _ _ _ _ s => s.1.1.1,after,?_,after.context.ready.masked⟩
  intro _
  rw [after.arguments.1]
  unfold inText
  decide

end Kernel.Proofs.Direct.ProcessOutside.Fault
