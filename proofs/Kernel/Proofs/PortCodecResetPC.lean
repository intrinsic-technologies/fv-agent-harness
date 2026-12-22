import Kernel.Proofs.PortCodecBootPC
import Kernel.Proofs.ColdGuardPagingNicOfflinePC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model : PlatformState} {k : Nat}

theorem bootResetPC (hb : Booted pin w e model) (sig : SignalSchedule) :
    Resume.Plan e sig (KernelEarly w e sig) 0 model (AtResetPC w e sig model) := by
  apply (bootResponsePC hb sig).plan.bind
  rintro i b ⟨j,l,a,ret,out,ready,prior,strings,str⟩
  exact resetHistory hb ret out ready str strings prior (out.resetOrReportPC hb (ret.start hb))

theorem beforeResetPC (hb : Booted pin w e model)
    (pending : ∀ j ≤ k, ¬ AtResetPC w e sig model j (traceWith e sig model j)) :
    let a := traceWith e sig model k
    let d := traceWith e sig model (k+1)
    let obs := obsWith e sig model k
    Edge e sig k a d obs ∧ KernelEarly w e sig k a d obs ∧ RunControl d ∧
      ((∀ j ≤ k+1, ¬ AtResetPC w e sig model j (traceWith e sig model j)) ∨
        AtResetPC w e sig model (k+1) d) := by
  have plan := bootResetPC hb sig
  have actual := (plan.toPrefix.traceThrough (b₀ := model) rfl covered_zero
    (Nat.zero_le (k+1)) (fun j _ lt _ => pending j (Nat.le_of_lt_succ lt))).2.2 k
    (Nat.zero_le k) (Nat.lt_succ_self k)
  have look := beforeEarly (plan.map (Q := Early w e sig) (fun _ _ _ _ _ h => h.2))
    (fun done => done.mac.1.control) pending
  exact ⟨actual.1,actual.2,look.2.2⟩

end Kernel.Proofs.Direct.PortCodec
