import Kernel.Proofs.LiveSamplePlan
import Kernel.Proofs.LiveSampleWitness

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Live
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i : Nat} {b : PlatformState} {pc : Addr} {op : Form}
variable {b₀ : PlatformState} {k : Nat} {a c : PlatformState} {o : StepObs}

theorem afterPauses {P : Check} {R : Resume.Post} (he : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (text : inText b.cpu.RIP)
    (check : ∀ k a c o, Edge e sig k a c o → Tracked w e sig k a c o → P k a c o)
    (step : ∀ {k a}, i ≤ k → Span e sig P i b k a → Ready w e a → Matches (view b) (view a) →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig P 1 i b R := by
  refine single (G := Resume.Eligible sig)
    (I := fun _ a => Ready w e a ∧ Matches (view b) (view a)) ⟨h,.refl _⟩ ?_ ?_
  · rintro k a le path ⟨ha,mt⟩ blocked
    have raised := ha.raise (sig k)
    exact step le path ha mt (fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩)
  · rintro k a _ _ ⟨ha,mt⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨d,det,post,res,consumed⟩ := pause he ha (ip.symm ▸ text) go
    exact ⟨_,d,det.map check,⟨post,mt.trans res⟩,consumed⟩

theorem sample (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (site : Site pc op) (ip : b.cpu.RIP = pc) (g : op.guard (view b)) :
    Resume.PlanCost e sig (Tracked w e sig) 1 i b
      (fun j c => Ready w e c ∧ ∃ k a o, i ≤ k ∧ j = k+1 ∧
        Span e sig (Tracked w e sig) i b k a ∧ Matches (view b) (view a) ∧
        Witness w e sig pc op k a c o) := by
  refine afterPauses he h (ip.symm ▸ site.bytes.1) (fun _ _ _ _ _ tracked => tracked) ?_
  intro k a le path ha mt clear
  obtain ⟨c,o,wit,post,carry⟩ :=
    measure ha site (mt.pc.trans ip) (site.stable mt g).1 clear
  exact ⟨c,o,wit.edge,wit.tracked,⟨post,k,a,o,le,rfl,path,mt,wit⟩,carry⟩

end Kernel.Proofs.Direct.Live
