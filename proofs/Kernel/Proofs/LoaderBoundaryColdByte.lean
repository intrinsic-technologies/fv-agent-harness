import Kernel.Proofs.LoaderBoundaryColdReady
import Kernel.Proofs.UserMapRunValues
import Kernel.Proofs.LoaderBoundaryColdBacking

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable Kernel.Spec.Elf Kernel.Spec.Guarantees.Definitions Registry EntryRestore.Rep
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {a b c : PlatformState} {Q : View → Prop}

theorem ColdHandoff.parent (h : ColdHandoff w e b c)
    (post : Joined w e b (ServiceConsole w a (view b)) c) :
    ∃ x : View, Frame Console.Staging b.cpu.external x.ram ∧ x.regs[5] = 0x123ffd0 ∧
      Arrival w e b (fun y => RoleLoader.Handoff x y ∧ ServiceInput y.ram ∧
        Wipe.page.backed y.ram ∧ Wipe.boot.backed y.ram) c := by
  obtain ⟨x,fr,arr⟩ := h
  refine ⟨x,fr,?_,arr⟩
  obtain ⟨⟨_,_,y,⟨call,_⟩,mt,_⟩,_⟩ := arr
  have bp : (view c).regs[5] = x.regs[5] := by rw [mt.regs,call.bp]
  exact bp.symm.trans post.consoleParent.1

end Kernel.Proofs.Direct.LoaderBoundary
