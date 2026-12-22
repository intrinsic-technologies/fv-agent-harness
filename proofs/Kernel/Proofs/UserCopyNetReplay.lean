import Kernel.Proofs.UserCopyNetCost
import Kernel.Proofs.UserCopyOtherReplay

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct
set_option autoImplicit false

def networkRules : NameMap Name :=
  let replacements : List (Name × Name) :=
    [(``Registry.PC.Avoid.OtherSite, ``CopyGuard.OtherSite),
     (``Registry.PC.Avoid.markOther, ``CopyGuard.markOther),
     (``Registry.PC.Avoid.OtherCert, ``CopyGuard.OtherCert),
     (``Registry.PC.Avoid.followOther, ``CopyGuard.Net.followOther),
     (``NetRun.DenialVisit.LeafCert, ``CopyGuard.LeafCert),
     (``Registry.PC.PhysicalJournal.Cert, ``CopyGuard.PhysicalJournal.Cert),
     (``Resume.PlanCost, ``CopyGuard.Net.Cost),
     (``Resume.PlanCost.here, ``CopyGuard.Net.Cost.here),
     (``Resume.PlanCost.bind, ``CopyGuard.Net.Cost.bind),
     (``Resume.PlanCost.map, ``CopyGuard.Net.Cost.map),
     (``Resume.PlanCost.weaken, ``CopyGuard.Net.Cost.weaken),
     (``Resume.PlanCost.recount, ``CopyGuard.Net.Cost.recount),
     (``Resume.PlanCost.history, ``CopyGuard.Net.Cost.history),
     (``Resume.PlanCost.onTrace, ``CopyGuard.Net.Cost.onTrace),
     (``Resume.PlanCost.mapState, ``CopyGuard.Net.Cost.mapState),
     (``RunGuardCold.Cost.bindVariable, ``CopyGuard.Net.bindVariable)]
  replacements.foldl (fun table rule => table.insert rule.1 rule.2) {}

elab "copy_net_replay " dst:ident " [" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let mut table := networkRules
  for r in rules.getElems do
    table := table.insert r.raw[0].getId r.raw[2].getId
  liftCoreM (run ⟨dst.getId, table⟩ (roots.map (·.getId)))

end Kernel.Proofs.CopyReplay
