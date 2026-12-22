import Kernel.Proofs.SysTransitionNullLive
import Kernel.Proofs.SlotModelTrapPlan

namespace Kernel.Proofs.Direct.SysTransition.FromTrap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel (Kept DataKept ReturnView)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Context (b : PlatformState) : Prop where
  cs : b.cpu.CS = kcs
  ss : b.cpu.SS = nullDataSegment returnSS
  data : UserInstr.Segments b.cpu

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {i : Fin 16} {x : View} {f : Addr}

theorem Context.ofRoles {old : Segment} (cs : b.cpu.CS = kcs)
    (ss : b.cpu.SS = nullDataSegment old) (stack : b.cpu.SS.is_stack = some true)
    (noncode : b.cpu.SS.is_code = some false)
    (flat : b.cpu.SS.is_64bit_mode_data_segment = some false)
    (data : UserInstr.Segments b.cpu) : Context b := by
  rw [ss] at stack noncode flat
  exact ⟨cs,ss.trans (null_eq stack noncode flat),data⟩

theorem Context.segments (h : Context b) : SlotModel.Trap.Segments b :=
  .inr ⟨h.cs,returnSS,h.ss⟩

theorem Context.transfer (h : Context b) (caches : SlotModel.Trap.Caches b c)
    (data : DataKept b c) : Context c :=
  ⟨caches.cs h.cs,caches.null _ h.ss,h.data.transfer data.ds data.es data.fs data.gs⟩

theorem Context.raise (h : Context b) (signal : Option AsyncSignal) :
    Context (raiseSignal signal b) := by
  rcases signal with _ | (_ | _) <;> exact ⟨h.cs,h.ss,h.data.transfer rfl rfl rfl rfl⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Context.returnAt (h : Context b) (ready : SlotModel.Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (system : UserState.System b.cpu) (image : UserState.Image b.cpu.external)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (v : ReturnView x f) (m : Matches x (view b)) :
    At w e (raiseSignal (sig k) b) i f := by
  have a := h.raise (sig k)
  have keep := Kept.raise b (sig k)
  have state : ReturnView (view (raiseSignal (sig k) b)) f := by
    rw [view_raise]
    exact v.transfer m
  have mem : (raiseSignal (sig k) b).cpu.external = b.cpu.external :=
    (raised_fields (sig k) b).2.2.2.2.1
  exact ⟨ready.raise (sig k),clear,system.transfer keep.regs,mem ▸ image,keep.root.trans root,
    a.cs,a.ss,state.pc,state.target,state.flags⟩

end Kernel.Proofs.Direct.SysTransition.FromTrap
