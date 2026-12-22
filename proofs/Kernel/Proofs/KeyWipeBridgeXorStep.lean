import Kernel.Proofs.KeyWipeBridgeXorSite
import Kernel.Proofs.KeyWipeBridgePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat} {o r : StepObs}

variable {pc next : Addr} {reg : BitVec 5} {op : Form}

structure XorStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (a : PlatformState) (pc : Addr) (op : Form) (j : Nat) (c : PlatformState) : Prop where
  ready : Live.Ready w e c
  actual : ∃ k d o, j = k+1 ∧ ScrubWait w e sig i a k d ∧ Live.Witness w e sig pc op k d c o

theorem XorSite.plan (s : XorSite pc next reg op) (he : EnvValid c6iMetalLayout e)
    (pre : Live.Ready w e a) (addr : a.cpu.RIP = pc) :
    Resume.PlanCost e sig (Registry.PC.protect (NicExec.Guarded w e sig)) 1 i a
      (XorStep w e sig i a pc op) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun j c => Live.Ready w e c ∧ ScrubWait w e sig i a j c) ⟨pre,.start⟩ ?_ ?_
  · rintro k d _ _ ⟨hd,wait⟩ blocked
    have ip : d.cpu.RIP = pc := wait.resumeView.pc.trans addr
    have raised := hd.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) d) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,wit,ready,carry⟩ := Live.measure hd s.site ip (s.guard _) clear
    refine ⟨c,o,wit.edge,⟨⟨.issue s.site wit,?_⟩,fun eq => s.skip (ip.symm.trans eq)⟩,
      ⟨ready,k,d,o,rfl,wait,wit⟩,carry⟩
    rw [(s.result wit).stores]
    exact .nil
  · rintro k d _ _ ⟨hd,wait⟩ go
    have ip : d.cpu.RIP = pc := wait.resumeView.pc.trans addr
    obtain ⟨u,c,o,r,trip⟩ := Nmi.liveRoundTripWitness hd.cpu.world he hd.cpu hd.context
      (ip.symm ▸ s.site.bytes.1) hd.precise hd.dma hd.bar go
    have no : Registry.PC.skip d := fun eq => s.skip (ip.symm.trans eq)
    exact ⟨_,c,Registry.PC.detour trip.trip no ⟨.enter hd trip,.enter trip.trip.delivery⟩
      ⟨.leave trip,.leave trip.trip.restore⟩,⟨hd.resume trip,.pause wait hd trip⟩,trip.consumes⟩

theorem XorStep.post (step : XorStep w e sig i a pc op j c) (s : XorSite pc next reg op) :
    c.cpu.RIP = next ∧ c.cpu.GPR[4] = a.cpu.GPR[4] ∧
      Frame (Resume.StableByte w) a.cpu.external c.cpu.external := by
  obtain ⟨k,d,out,rfl,wait,wit⟩ := step.actual
  have post := s.result wit
  refine ⟨post.ip,?_,wait.frame.trans post.frame⟩
  have ne : (gprIndex reg).val ≠ 4 := fun eq => s.off (Fin.ext eq)
  rw [post.regs,xorClear,Vector.getElem_set_ne _ _ ne]
  exact congrArg (·[4]) wait.resumeView.regs

end Kernel.Proofs.Direct.KeyHandoff
