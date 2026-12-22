import Kernel.Proofs.ProcessRingsNetwork
import Kernel.Proofs.FamilyForkTameOrder
import Kernel.Proofs.ProcessRunRealChild
import Kernel.Proofs.AssemblyPhysicalPassive
import Kernel.Proofs.FamilyForkTamePassive

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveSite)
open Direct.UserImage (acceptable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c v : Fin 16}
  {j k l initial : Nat} {a b d model : PlatformState} {o : StepObs} {rs : Regs}

theorem forkKept.row {q : Addr} (row : BootRows q) : forkKept c q := by
  have := row.bounds
  have := c.isLt
  refine ⟨.inl (.inl (.inr (.inr ⟨by omega,by omega⟩))),?_,?_,?_⟩
  · rintro (bad | bad | bad) <;> (try unfold Window at bad) <;> omega
  · unfold ForkTame.stateWord Window
    omega
  · unfold Window
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem SuccessTameTick.rows (h : SuccessTameTick w e sig model p c initial k a d o)
    (hw : valid w) : SysTransition.NoRowChange a d := by
  have avoid : SysTransition.StoresAvoid BootRows e sig k a :=
    fun q v mem row => h.log.1.2.1.2 q v mem (forkKept.row row)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame h.log.1.1.replays avoid
  refine .high h.secure.kernel (fr.trans (device_frame_on h.log.1.1.edge ret
    h.log.1.1.trace.dma (SysTransition.trace_bar h.log.1.1.trace) ?_)) (.inr avoid)
  intro q row nic
  apply SlotModel.Workspace.device hw nic
  have := row.bounds
  exact .inl (by omega)

theorem SuccessTameTick.passiveSite
    (h : SuccessTameTick w e sig model p c initial k (traceWith e sig model k)
      (traceWith e sig model (k+1)) (obsWith e sig model k))
    (hb : Booted pin w e model) (pn : p ≠ 0) (dz : c ≠ 0) :
    PassiveSite e sig model k := by
  have facts := h.passive hb rfl pn dz
  exact ⟨fun _ hit => (facts.other hit).elim,
    .inr (.inr ⟨facts.independent,fun _ => facts.protectedStep⟩),facts.stores,facts.frame,
    (h.rows hb.1).actual⟩

theorem chosenImage (sel : Selected w e p b) (src : CopySource rs p c (view b))
    (ok : acceptable (copyRam b.cpu.external) p c)
    (live : ForkLive w rs p c (view b) (view d)) :
    NewChild b.cpu.external p c d.cpu.external ∧ ChildVM b.cpu.external p c d.cpu.external ∧
    memLoad d.cpu.external (SysTransition.raxCell p) 64 =
      (memLoad d.cpu.external (fieldAddr c 692) 32).setWidth 64 ∧
    ∀ va byte, userMappedByte d.cpu.external va byte c ↔ userMappedByte b.cpu.external va byte p := by
  have good : acceptable b.cpu.external p c :=
    (call_branch (call_frame b.cpu.external 0x201497) p c).mp ok
  have bytes : InheritedBytes p c b.cpu.external d.cpu.external :=
    live.values sel.ready.world src.pre.diff sel.image
  have out : CopyResult p c b.cpu.external d.cpu.external := live.result (Frame.refl _) bytes
  obtain ⟨child,vm,answer⟩ := out.success good
  refine ⟨child,vm,answer,?_⟩
  intro va byte
  simpa [good] using bytes c va byte

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
