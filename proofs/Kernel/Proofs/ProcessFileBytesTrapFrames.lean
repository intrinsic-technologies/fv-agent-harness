import Kernel.Proofs.ProcessFileBytesApproach
import Kernel.Proofs.ProcessOutsideTrap
import Kernel.Proofs.ProcessSwitchBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Fault
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Widen)

open ProcessOutside.Fault (original ReturnBytes returnTick)
open RunGuardCold
open SlotModel.FaultDispatch
open SlotModel.ProcessRun (exitStatus)
open SlotModel.SysSeek (ReadByte)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j n : Nat}
  {a b c x y d u : PlatformState} {i : Fin 16} {v : Int} {hv : Hardware v} {o : StepObs}

def KeepsBytes (a c : PlatformState) : Prop :=
  ∀ u, Frame (Region u) a.cpu.external c.cpu.external

theorem landingPool (hw : valid w) (hit : TrapLeafTick w e sig k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  rcases hit with land | disp
  · rcases land.1.1.1.1.1 with p | ⟨_,_,p⟩
    · exact trapPool hw p
    exact trapPool (a := SlotModel.TrapLanding.normalized a) hw p
  exact trapPool hw disp.1.1.1.1.1

theorem ingress (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (land : UserRun.AtTrap w sig (k+1) i (traceWith e sig b (k+1))) :
    ∃ (v : Int) (hv : Hardware v),
      Resume.PlanCost e sig (fun t a c o => CheckedTick w e sig b t a c o ∧
        a.cpu.CPL = 0 ∧ KeepsBytes a c)
        (SlotModel.FaultDispatch.cost v hv) (k+1) (traceWith e sig b (k+1)) (fun l d =>
          TrapExit w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) i v hv l d ∧
          TrapFiles w e sig k (traceWith e sig b (k+1)) l d) := by
  obtain ⟨v,hv,_,plan⟩ :=
    Kernel.Proofs.OutsideTrap.Kernel.Proofs.Direct.RunGuardCold.registeredTrapLeaf
      ent.here ent.src ent.tr land
  refine ⟨v,hv,?_⟩
  apply (plan.history.map (Q := fun t a c o => CheckedTick w e sig b t a c o ∧
      a.cpu.CPL = 0 ∧ KeepsBytes a c) fun _ _ _ _ edge s => by
    have facts := trapLeafFacts.check (b := b) ent.here.boot.1 edge (original s).1
    exact ⟨facts.1.1.1,facts.2.priv,Region.ofFrames
      ((original s).2.mono fun _ hp => .inl (.inl hp))
      (landingPool ent.here.boot.1 (original s).1)⟩).weaken
  rintro l d ⟨path,_,exit,j,c,landing,dispatch⟩
  refine ⟨exit,⟨j,c,landing.map fun _ _ _ _ _ h =>
      Kernel.Proofs.OutsideTrap.Kernel.Proofs.Direct.RunGuardCold.landFiles h,
    dispatch.map fun _ _ _ _ _ h =>
      Kernel.Proofs.OutsideTrap.Kernel.Proofs.Direct.RunGuardCold.dispatchFiles h⟩⟩

def ReturnTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => ProtectedFiles w e sig k a c o ∧ KeepsBytes a c

theorem reschedule (h : AtOrphan w e sig k x y i v hv l c j d)
    (he : EnvValid c6iMetalLayout e) (scan : Span e sig (CleanupStep w e sig) j d n u)
    (machine : ExitMachine w e u) (cache : SlotModel.Trap.Caches d u)
    (root : u.cpu.CR3 = c6iMetalLayout.kernelPml4)
    (pc : u.cpu.RIP = 0x201077) (sp : u.cpu.GPR[4] = 0x123ff00)
    (mem : Frame Direct.Inputs (SlotModel.ProcessRun.Orphan.result d.cpu.external i
      (exitStatus (view c))) u.cpu.external) :
    Resume.PlanCost e sig (ReturnTick w e sig) 11 n u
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
  apply (plan.history.map (Q := ReturnTick w e sig)
    fun _ _ _ _ _ hit =>
      ⟨(returnTick hit).1,Region.ofFrames
        (hit.control.1.1.1.2.2.mono fun _ hp => .inl (.inr (.inl (.inl hp))))
        (trapPool ctx.ready.world hit.control.1.1.1.1)⟩).weaken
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

end Kernel.Proofs.Direct.ProcessFileBytes.Fault
