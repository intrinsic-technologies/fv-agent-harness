import Kernel.Proofs.ProcessFileBytesStaging
import Kernel.Proofs.ProcessFilesTrap
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.FsRunPreserve
import Kernel.Proofs.HighCopyPool
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.SysTransitionStoreTick
import Kernel.Proofs.SysTransitionReadParkTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Staging
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open SlotModel.HighCert (TrapWitness TrapSecure)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {C : Prop} {k n : Nat} {a c : PlatformState} {o : StepObs}
    {x : View} {pc : Addr} {op : Form} {P Q : View → Prop} {D : Addr → Prop}

abbrev Low (w : InitialWorld) (C : Prop) (e : PlatformEnv) (sig : SignalSchedule) :=
  CodeCheck (fun _ => False) (emptyLog w) w e sig
    (WithRx (TameKcS C Keep (fun _ => False) (emptyLog w) w e sig))

def Tick (w : InitialWorld) (C : Prop) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j b d r =>
    CodeCheck (fun _ => False) (SlotModel.HighCopy.PoolLog w) w e sig
      (WithRx (TameKcS C PhysKeep (fun _ => False) (SlotModel.HighCopy.PoolLog w) w e sig)) j b d r ∧
    Frame FsRun.Metadata b.cpu.external d.cpu.external ∧
    Frame c6iMetalLayout.ramfsPool.contains b.cpu.external d.cpu.external

private theorem witness (h : TrapWitness D (emptyLog w) w e sig k a c o x pc op) :
    TrapWitness D (SlotModel.HighCopy.PoolLog w) w e sig k a c o x pc op := by
  obtain ⟨t,issued,served⟩ := h.bus
  refine ⟨h.ready,h.clear,?_,h.ip,h.same,h.guard,t,
    ⟨issued.uniform,issued.allowed,fun p v mem low => False.elim (issued.recorded p v mem low),
      issued.raw⟩,served⟩
  cases h.site with
  | direct site => exact .direct site
  | memory site log => exact .memory site fun s p v mem low => False.elim (log s p v mem low)
  | dma site log => exact .dma site fun s p v mem low => False.elim (log s p v mem low)

private theorem widen (h : TrapSecure D (emptyLog w) w e sig k a c o) :
    TrapSecure D (SlotModel.HighCopy.PoolLog w) w e sig k a c o := by
  cases h with
  | pause trip => exact .pause trip
  | issue step live => exact .issue (witness step) live

theorem tick (hw : valid w) (check : Low w C e sig k a c o) : Tick w C e sig k a c o := by
  have secure := check.1.1.1
  obtain ⟨⟨⟨⟨avoid,mx⟩,reads⟩,slot⟩,rx⟩ := check.1.2
  refine ⟨⟨⟨⟨widen secure,check.1.1.2⟩,
    ⟨⟨⟨⟨fun p v mem hp => avoid p v mem (.inl hp),mx⟩,reads⟩,?_⟩,rx⟩⟩,check.2⟩,?_,?_⟩
  · intro active
    rcases slot active with held | ⟨y,ip,f,step,site⟩ | pause
    · exact .inl held
    · exact .inr (.inl ⟨y,ip,f,witness step,site⟩)
    · exact .inr (.inr pause)
  · obtain ⟨_,ret,fr⟩ := RunService.cpu_frame (D := FsRun.Metadata) secure.replays
      (fun p v mem hp => avoid p v mem (.inr hp))
    exact fr.trans (device_frame_on secure.edge ret secure.dma (trap_bar secure)
      fun _ hp => FsRun.Records.device (FsRun.TableBytes.records (.inl hp)) hw)
  · obtain ⟨_,ret,fr⟩ := RunService.cpu_frame (D := c6iMetalLayout.ramfsPool.contains)
      secure.replays (fun _ _ mem hp => secure.journal mem (ProcessFiles.poolOutside hw hp).2
        (ProcessFiles.poolOutside hw hp).1.1)
    exact fr.trans (device_frame_on secure.edge ret secure.dma (trap_bar secure)
      (Direct.HighCopy.PoolBacked.off_nic hw))

theorem follow (hw : valid w)
    (run : SlotModel.HighCert.FileTrack P w C Keep (fun _ => False) (emptyLog w) n x Q)
    (handler : SlotModel.Trap.Handler w e sig)
    (ready : SlotModel.HighCert.Ready w e a) (seg : SlotModel.Trap.Segments a)
    (same : Direct.HighCert.Matches (fun _ => False) x (view a))
    (fr : Frame (Resume.StableByte w) x.ram a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ProcessFiles.Ordinary.Cost e sig (Tick w C e sig) n k a (fun _ d =>
      SlotModel.HighCert.TrapResult (fun _ => False) w e a Q d ∧
      Direct.SysTransition.kernelCode d.cpu.CS) := by
  have pause : ∀ {j b d r}, SlotModel.Trap.Interruption w e sig j b d r →
      TameKcS C Keep (fun _ => False) (emptyLog w) w e sig j b d r := by
    intro j b d r trip
    refine TameKcS.pause trip ?_
    rintro p (hp | hp)
    · exact PhysKeep.nmi hp
    exact (FsRun.Records.stable (FsRun.TableBytes.records (.inl hp)) hw).1
  have plan := SlotModel.SysTransition.Files.followCodeUK (i := k)
    (SlotModel.SysTransition.Files.fileTrapCode (e := e) (sig := sig) run)
    handler ready seg same fr (fun _ _ h => False.elim h)
    Direct.HighCert.Policy.none trivial pause kc
  exact CopyGuard.Caller.PlanCost.weaken
    (CopyGuard.Caller.PlanCost.map plan (Q := Tick w C e sig) fun _ _ _ _ _ step => tick hw step)
    fun h => ⟨h.1.2,h.2⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Staging
