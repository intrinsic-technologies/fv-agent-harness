import Harness.Proofs.ProcessDisclosureReturn
import Harness.Proofs.ProcessToolsSample

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.CoreTransfer JobChannel.Gate
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessTools
open ToolsShared
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {i : Nat} {s : CPU}

theorem projectBP (h : Sample r i 1 s) :
    gpr { s with GPR := (r.state i).cpu.GPR } 5 = gpr s 5 :=
  (h.equal.regs.gpr 5).symm

theorem projectSP (h : Sample r i 1 s) :
    gpr { s with GPR := (r.state i).cpu.GPR } 4 = gpr s 4 :=
  (h.equal.regs.gpr 4).symm

theorem projectParent (h : Sample r i 1 s) (code : Loaded s.external)
    (pc : (r.state (i+1)).cpu.GPR[1] = pcAt 0x1c58)
    (stack : Area (gpr s 5 + (-0x30#64)) 4)
    (rd : memLoad s.external (gpr s 5 + (-0x30#64)) 32 = 2) :
    ParentAtFork r i { s with GPR := (r.state i).cpu.GPR } := by
  have ok : ReadyToStep { s with GPR := (r.state i).cpu.GPR } :=
    h.ready.of_fixedPart rfl rfl
  refine ⟨h.project,h.maps,ok,code,pc,?_,?_⟩
  · rw [projectBP h]
    exact stack
  · rw [projectBP h]
    exact rd

theorem projectWriter (h : Sample r i 1 s)
    (wr : memLoad s.external (gpr s 5 + (-0x2c#64)) 32 = 3) :
    memLoad s.external
      (gpr { s with GPR := (r.state i).cpu.GPR } 5 + (-0x2c#64)) 32 = 3 := by
  rw [projectBP h]
  exact wr

end Harness.Proofs.ProcessDisclosure.Capture
