import Kernel.Proofs.AssemblyStrongPark
import Kernel.Proofs.AssemblyStrongFirst
import Kernel.Proofs.FlowCertAssemblyStrongJoin
import Kernel.Proofs.HighCopyIngressStrongCoverage
import Kernel.Proofs.NicAdminMacRestCases

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open RunGuardCold (StrongParkCases StrongParkLoop StrongAnswerTail)

set_option autoImplicit false

theorem StrongFirst.proved : StrongFirst :=
  ⟨@execDeniedRowStrong _, @exitRowStrong _, @getpidRowStrong _, @refusedRowStrong _⟩

structure StrongFamily : Prop where
  heads : StrongCallHeads
  cuts : StrongFamilyCuts
  handlers : StrongParkCases
  loop : StrongParkLoop
  answer : StrongAnswerTail

theorem StrongFamily.cases (p : StrongFamily) : StrongCases familyPoll :=
  p.heads.strong StrongFirst.proved p.cuts
    (fun out => p.handlers.finishAnswer p.loop (fun h => p.answer h) out)
    (fun scan => p.handlers.finishScan p.loop scan)

end Kernel.Proofs.Direct.Assembly.Slice
