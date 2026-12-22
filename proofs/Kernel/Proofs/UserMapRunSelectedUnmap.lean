import Kernel.Proofs.UserMapRunUnmapEvent
import Kernel.Proofs.UserMapRunUnmapLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
variable {b c : PlatformState} {o : StepObs} {s : Fin 16} {bp ret : Addr}

structure ReturnedUnmap (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (s : Fin 16) (bp ret : Addr) (k : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  path : Span e sig (ReloadEvent w e sig) k b j c
  post : LiveUnmap s bp ret (view b) (view c)
  ist : Frame SlotModel.Trap.Ist b.cpu.external c.cpu.external

end Kernel.Proofs.Direct.UserMap

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (UnmapCaller current ReloadEvent unmapCost ReturnedUnmap
  trap_unmap_all_event)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {b : PlatformState} {s i : Fin 16} {bp ret : Addr}

theorem Trap.Selected.unmap_all (sel : Trap.Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (h : UnmapCaller s bp ret (view b))
    (root : current b.cpu.external s → b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (ReloadEvent w e sig) (unmapCost b.cpu.external s) k b
      (fun j c => Trap.Selected w e i c ∧ Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ReturnedUnmap w e sig s bp ret k b j c) := by
  have plan := trap_unmap_all_event (i := k) (sig := sig) (Trap.handler he)
    sel.ready sel.memory.trap sel.seg (.refl _) h root
  refine plan.history.weaken ?_
  rintro j c ⟨path,_,hc,back,sc,kept,data,cache,y,p,mt⟩
  have post := p.live h mt.ordinary
  exact ⟨⟨hc,sc,sel.system.transfer kept.regs,post.image h sel.image hc.tables.installed,
    kept.root.trans sel.root,ReloadEvent.memoryFrom path hc kept sel.memory back,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,cache,path,post,p.ist h mt⟩

end Kernel.Proofs.Direct.SlotModel
