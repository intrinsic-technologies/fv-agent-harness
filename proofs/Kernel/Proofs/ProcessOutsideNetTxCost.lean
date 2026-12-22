import Kernel.Proofs.ProcessOutsideCost
import Kernel.Proofs.VisitTxSendCleanBase

namespace Kernel.Proofs.Direct.ProcessOutside.Send
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

abbrev Inodes := Window 0x222ae0 0x206800

theorem inside {p : Addr} (hp : Inodes p) : FsRun.Metadata p := by
  unfold Inodes Window at hp
  exact .inr ⟨hp.1,by omega⟩

theorem input {p : Addr} (hp : Inodes p) : Direct.Inputs p :=
  FsRun.Records.input (FsRun.TableBytes.records (.inl (inside hp)))

def CheckInodes (P : Check) : Check := fun k a c o =>
  P k a c o ∧ Frame Inodes a.cpu.external c.cpu.external

copy_replay Kernel.Proofs.OutsideTx [
  Kernel.Proofs.Direct.FsRun.Metadata => Kernel.Proofs.Direct.ProcessOutside.Send.Inodes,
  Kernel.Proofs.Direct.ProcessOutside.WithMetadata =>
    Kernel.Proofs.Direct.ProcessOutside.Send.CheckInodes
] in Kernel.Proofs.Direct.ProcessOutside.Net.Cost
     Kernel.Proofs.Direct.ProcessOutside.Net.Cost.here
     Kernel.Proofs.Direct.ProcessOutside.Net.Cost.bind
     Kernel.Proofs.Direct.ProcessOutside.Net.Cost.weaken
     Kernel.Proofs.Direct.ProcessOutside.Net.Cost.recount
     Kernel.Proofs.Direct.ProcessOutside.Net.Cost.map
     Kernel.Proofs.Direct.ProcessOutside.Net.Cost.history
     Kernel.Proofs.Direct.ProcessOutside.Net.Cost.mapState
     Kernel.Proofs.Direct.ProcessOutside.Net.Cost.onTrace
     Kernel.Proofs.Direct.ProcessOutside.Net.bindVariable

abbrev Path := Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.ProcessOutside.Net.Cost

end Kernel.Proofs.Direct.ProcessOutside.Send

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessOutside.Net
set_option autoImplicit false

elab "outside_tx " "[" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let basic : List (Name × Name) :=
    [(``Resume.PlanCost, ``Cost),
     (``Resume.PlanCost.here, ``Cost.here),
     (``Resume.PlanCost.bind, ``Cost.bind),
     (``Resume.PlanCost.map, ``Cost.map),
     (``Resume.PlanCost.weaken, ``Cost.weaken),
     (``Resume.PlanCost.recount, ``Cost.recount),
     (``Resume.PlanCost.history, ``Cost.history),
     (``Resume.PlanCost.onTrace, ``Cost.onTrace),
     (``Resume.PlanCost.mapState, ``Cost.mapState),
     (``RunGuardCold.Cost.bindVariable, ``bindVariable)]
  let dst := `Kernel.Proofs.OutsideTx
  let mut table : NameMap Name := basic.foldl (fun t p => t.insert p.1 (dst ++ p.2)) {}
  for r in rules.getElems do
    table := table.insert r.raw[0].getId r.raw[2].getId
  liftCoreM (run ⟨dst,table⟩ (roots.map (·.getId)))

end Kernel.Proofs.CopyReplay
