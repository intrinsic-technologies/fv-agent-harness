import Kernel.Proofs.SlotModelReturnPlan
import Kernel.Proofs.NanoTimeSlotFrame
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j n : Nat}
variable {a b c : PlatformState} {i : Fin 16} {x y : View} {f : Addr} {o : StepObs}
variable {Q : View → Prop}

theorem KernelChecked.memory (path : Span e sig (KernelChecked w e sig) k b j c)
    (start : Ready w e b) (finish : Ready w e c) (keep : Kept b c)
    (old : UserRun.UserMemory b.cpu.external) : UserRun.UserMemory c.cpu.external := by
  have span : Span e sig (Checked w e sig) k b j c :=
    path.map fun _ _ _ _ _ h => h.checked
  have hf := NanoTime.checked_frame span start.free finish.free
  refine ⟨old.holes.slot keep.tables,old.installed.frame (hf.mono ?_),?_,finish.backed,
    fun u => NanoTime.slot_backed span start finish (old.slots u)⟩
  · intro p hp
    have desc : Descriptors.Area p := by
      change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at hp
      unfold Descriptors.Area
      omega
    have protectedByte : UserState.Protected p := .inr desc
    refine ⟨⟨?_,fun hit => protectedByte.off_nic start.world
      (nicAsyncDmaMemory_subset_nicMemory start.world.1.nicMmioBaseValid hit)⟩,
      Workspace.descriptors desc⟩
    rw [InterruptFrame.inside]
    unfold Descriptors.Area at desc
    omega
  · apply Trap.Present.trap
    intro p hp
    rcases hp with input | ist
    · exact finish.present p input
    have outside : ¬ Workspace p := by
      intro h
      have := h.bounds
      unfold Trap.Ist at ist
      omega
    rw [hf p ⟨Trap.Inputs.stable start.world (.inr ist),outside⟩]
    exact old.trap p ist.trap

structure Selected (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (b : PlatformState) : Prop where
  ready : Ready w e b
  kernel : KernelState b
  system : UserState.System b.cpu
  image : UserState.Image b.cpu.external
  root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i
  memory : UserRun.UserMemory b.cpu.external
  off : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0

theorem Selected.follow (h : Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (proof : Cert n x Q) (mt : Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (KernelChecked w e sig) n k b (fun _ c =>
      Selected w e i c ∧ Kept b c ∧ DataKept b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  apply (followKernel (i := k) (kernelHandler he) h.ready h.kernel proof mt).history.weaken
  rintro j c ⟨path,_,hc,sc,kept,data,y,q,mc⟩
  have pt : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    have input : Inputs p := Direct.Inputs.tables hp
    exact (mc.mem p input).trans (((tables y q) p hp).trans (mt.mem p input).symm)
  exact ⟨⟨hc,sc,h.system.transfer kept.regs,hc.image h.image pt,kept.root.trans h.root,
    KernelChecked.memory path h.ready hc kept h.memory,by rw [data.debugctl]; exact h.off⟩,
    kept,data,y,q,mc⟩

def ExitStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (f : Addr) : Check :=
  fun k a c o => KernelChecked w e sig k a c o ∨ ReturnStep w e sig i f k a c o

namespace ExitStep
variable (s : ExitStep w e sig i f k b c o)
include s

theorem live : Live.Tracked w e sig k b c o := s.elim KernelChecked.live ReturnStep.live

theorem run : RunEdge w e sig k b c o := RunEdge.live s.live

theorem priv : b.cpu.CPL = 0 := s.elim (fun h => h.priv.1) ReturnStep.priv

theorem root : c.cpu.CR3 = b.cpu.CR3 := s.elim KernelChecked.root ReturnStep.root

theorem replays : MacLog.Replays e (raiseSignal (sig k) b) :=
  s.elim KernelChecked.replays ReturnStep.replays

theorem modelReplay : BootPair.ModelReplay w e sig k b := by
  rcases s with h | h <;> exact h.modelReplay
end ExitStep

end Kernel.Proofs.Direct.SlotModel
