import Kernel.Proofs.ProcessOutsideWaitKeep
import Kernel.Proofs.VisitGetcwdFilter
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.SysTransitionStoreTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Cwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (CodeCheck StoresAvoid trap_bar)
open SlotModel.VisitGetcwd (sourceBounds sourceFree CopyPost)
open SlotModel.FsRun.FamilyFiles (CopyContext)
open SlotModel.ProcessRun (GetcwdCopyAt)
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k : Nat} {i : Fin 16} {np : Addr} {rs : Direct.ProcessRun.Regs}
  {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem pathFree (bound : np.toNat ≤ 0xff) (j : Nat) (hj : j < (0x100 - np : Addr).toNat) :
    ¬ ScheduleProof.Wait.Keep ((np + 0x629300 : Addr) + bump j) := by
  rintro (old | files)
  · exact sourceFree bound j hj old
  have := (ScheduleProof.Wait.records files).2
  exact (Nat.not_lt_of_ge (sourceBounds bound j hj).1) this

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
copy_replay Kernel.Proofs.OutsideCwdCopy [
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait.Keep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.bounds =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Wait.bounds,
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.sourceFree =>
    Kernel.Proofs.Direct.ProcessOutside.Cwd.pathFree
] in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.copyPlan

abbrev CopyTick :=
  Kernel.Proofs.OutsideCwdCopy.Kernel.Proofs.Direct.SlotModel.VisitGetcwd.CopyTick

-- The replayed visit tick takes the configuration before the world.
def Tick [Kernel.Proofs.NetworkConfig] (_w : InitialWorld) (_e : PlatformEnv) (_sig : SignalSchedule)
    (_base : PlatformState) (_i : Fin 16) : Check :=
  fun _ x y _ => Frame FsRun.Metadata x.cpu.external y.cpu.external

theorem copyFrame (hw : valid w) (hit : CopyTick w e sig i k a c o) :
    Frame FsRun.Metadata a.cpu.external c.cpu.external := by
  have sec := (CodeCheck.control hit).1
  have d := CodeCheck.dropRx (CodeCheck.dropSlot hit)
  have miss : StoresAvoid FsRun.Metadata e sig k a :=
    fun p v mem hp => d.1.2.1.1 p v mem (.inr (.inl (.inl hp)))
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays miss
  refine fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec) ?_)
  intro p hp
  have := FsRun.TableBytes.records (.inl hp)
  unfold FsRun.Records at this
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem original (hit : CopyTick w e sig i k a c o) :
    SlotModel.VisitGetcwd.CopyTick w e sig i k a c o := by
  obtain ⟨⟨ctl,⟨⟨⟨⟨miss,mx⟩,read⟩,slot⟩,rx⟩⟩,skip⟩ := hit
  exact ⟨⟨ctl,⟨⟨⟨⟨fun p v mem hp => miss p v mem (.inl hp),mx⟩,read⟩,slot⟩,rx⟩⟩,skip⟩

theorem copySegment (base : PlatformState) (he : EnvValid c6iMetalLayout e)
    (ctx : CopyContext w e i a) (kc : SlotModel.KernelState a) (slot : i ≠ 0)
    (hm : restricted w a.cpu.external) (_back : UserRun.TrapBacked a.cpu.external)
    (copy : GetcwdCopyAt rs np (view a)) (proc : rs[7] = ProcessRun.entryAddr i) :
    ∃ m, Resume.PlanCost e sig (Tick w e sig base i) m k a (fun t c =>
      SegEnd w e sig base k a t c ∧ ∃ z, CopyPost i rs np (view a) z ∧
        Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  obtain ⟨n,plan⟩ := Kernel.Proofs.OutsideCwdCopy.Kernel.Proofs.Direct.SlotModel.VisitGetcwd.copyPlan
    (k := k) (sig := sig) he ctx kc slot copy proc
  have hw := ctx.ready.world
  have paired := SlotModel.SysTransition.PipeEffects.pairedPlan
    (J := SlotModel.UserCopy.Bulk.slotStores true i) base plan
    (fun s => CodeCheck.dropRx (CodeCheck.dropSlot (original s))) hm hw
    SlotModel.SysTransition.slotStores_dma (SlotModel.SysTransition.slotStores_nic hw)
  refine ⟨_,(paired.history.map (Q := Tick w e sig base i)
    fun _ _ _ _ _ hit => copyFrame hw hit.1).weaken ?_⟩
  rintro t c ⟨body,_,⟨⟨raw,_,res,code⟩,_⟩⟩
  exact SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.2))
    (raw.map fun _ _ _ _ _ hit => (CodeCheck.control hit).1)
    (RunGuardCold.mxcsrSpan raw fun hit => (CodeCheck.check hit).1.1.1.2) res code

end Kernel.Proofs.Direct.ProcessOutside.Cwd
