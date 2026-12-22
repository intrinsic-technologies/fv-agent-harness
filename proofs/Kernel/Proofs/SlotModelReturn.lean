import Kernel.Proofs.SlotModelEntry
import Kernel.Proofs.SlotModelPlan
import Kernel.Proofs.SysTransitionBoot
import Kernel.Proofs.BootContinuationSlotSite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SysTransition
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

structure KernelState (b : PlatformState) : Prop where
  cs : kernelCode b.cpu.CS
  ss : b.cpu.SS = DescriptorRead.kss
  data : UserInstr.Segments b.cpu

structure ReturnView (x : View) (f : Addr) : Prop where
  pc : x.pc = 0x207159
  target : x.regs[1].toNat < 2^47
  flags : x.regs[11] = sanitize f

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {a b c : PlatformState} {i : Fin 16} {x : View} {f : Addr} {op : Form}
variable {t : BusCpu} {eff : Effect} {o : StepObs} {ip : Addr} {n : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem KernelState.segments (h : KernelState b) : Segments b := by
  rcases h.cs with cs | cs
  · exact .kernel cs h.ss
  exact ⟨by rw [cs]; rfl,by rw [cs]; exact loaded_entryCS,by rw [h.ss]; rfl,
    by rw [h.ss]; rfl,by rw [h.ss]; rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem KernelState.raise (h : KernelState b) (s : Option AsyncSignal) :
    KernelState (raiseSignal s b) := by
  rcases s with _ | (_ | _) <;> exact ⟨h.cs,h.ss,h.data.transfer rfl rfl rfl rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem KernelState.fixed (h : KernelState b) (eq : fixedPart c.cpu = fixedPart b.cpu) :
    KernelState c :=
  ⟨(show c.cpu.CS = b.cpu.CS from congrArg (·.CS) eq) ▸ h.cs,
    Eq.trans (congrArg (·.SS) eq) h.ss,h.data.transfer (congrArg (·.DS) eq)
      (congrArg (·.ES) eq) (congrArg (·.FS) eq) (congrArg (·.GS) eq)⟩

theorem Retirement.kernel (r : Retirement w e sig k b c o op) (h : KernelState b) :
    KernelState c := by
  obtain ⟨_,issue,svc⟩ := r.bus
  exact (h.raise _).fixed (issue.fixed svc)

theorem Retirement.modelReplay (r : Retirement w e sig k b c o op) :
    BootPair.ModelReplay w e sig k b :=
  BootPair.ModelReplay.slot r.before r.clear r.site rfl r.guard

omit [Kernel.Proofs.NetworkConfig] in
theorem ReturnView.transfer (h : ReturnView x f) {y : View} (m : Matches x y) :
    ReturnView y f := by
  refine ⟨m.pc.trans h.pc,?_,?_⟩
  · rw [m.regs]; exact h.target
  · rw [m.regs]; exact h.flags

theorem KernelState.returnAt (h : KernelState b) (ready : Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (system : UserState.System b.cpu) (image : UserState.Image b.cpu.external)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (v : ReturnView x f) (m : Matches x (view b)) :
    ReturnAt w e (raiseSignal (sig k) b) i f := by
  have a := ready.raise (sig k)
  have p := h.raise (sig k)
  have keep := Kept.raise b (sig k)
  have state : ReturnView (view (raiseSignal (sig k) b)) f := by
    rw [view_raise]
    exact v.transfer m
  have mem : (raiseSignal (sig k) b).cpu.external = b.cpu.external :=
    (raised_fields (sig k) b).2.2.2.2.1
  exact ⟨a.world,a.precise,a.dma,a.bar,a.cpuInput clear,system.transfer keep.regs,
    mem ▸ image,keep.root.trans root,a.vmx,p.cs,p.ss,state.pc,state.target,state.flags⟩

end Kernel.Proofs.Direct.SlotModel
