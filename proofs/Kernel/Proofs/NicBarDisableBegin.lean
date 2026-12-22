import Kernel.Proofs.NicBarLinkDisable
import Kernel.Proofs.NicBarDisableReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c x : PlatformState} {start d h i k n : Nat} {up : Bool}

theorem Entered.scan (cmd : Entered w e sig b start h up k a n c)
    (he : EnvValid c6iMetalLayout e) (ready : Ready w e x) (ip : x.cpu.RIP = 0x209322)
    (keep : KeepsRegs [0,1,2,4,6,7,8] c.cpu.GPR x.cpu.GPR)
    (ok : x.cpu.GPR[0].setWidth 32 ≠ 0) (paid : Ack.Settled e sig b start h up i x)
    (off : DisabledAt (traceWith e sig b) (obsWith e sig b) d i) (rx : RunService.BootRx e sig b i x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 4 i x
      (fun j y => GroupSpan w e sig i x j y ∧ LinkDrain.Begin w e sig b start d h up j y) := by
  apply (resume (i := i) (sig := sig) he ready ip ok).weaken
  rintro j y ⟨part,pc,regs⟩
  have bx := (congrArg BitVec.toNat (keep 3 (by decide) (by decide))).trans cmd.bx
  have disabled := off.through (paid.state.throughQuiet part.path).1.edges paid.actual paid.covered
  refine ⟨part,part.ready,pc,?_,?_,?_,?_,?_,?_,cmd.bound,paid.quiet part,disabled,part.rx rx⟩
  · simpa [regs,copied] using (keep 5 (by decide) (by decide)).trans cmd.bp
  · simpa [regs,copied] using (keep 15 (by decide) (by decide)).trans cmd.base
  · simpa [regs,copied] using (keep 14 (by decide) (by decide)).trans cmd.bar
  · simpa [regs,copied] using bx
  · have bound := cmd.bound
    unfold LinkPoll.limit at bound
    rw [regs,copied,Vector.getElem_set_self]
    refine (loadedNat (x.cpu.GPR[3].setWidth 32) (by decide)).trans ?_
    rw [BitVec.toNat_setWidth,bx,Nat.mod_eq_of_lt (by omega)]
  · simp [regs,copied]

end Kernel.Proofs.Direct.NicBar.LinkDisable
