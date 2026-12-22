import Kernel.Proofs.UserCopyOther
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.AssemblyLeafRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open NetRun.DenialVisit (Widen)
set_option autoImplicit false

abbrev LeafCert (P : Addr → Prop) := OtherCert (Widen P)

abbrev Leaf (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  OtherStep (Widen P) w e sig

abbrev PhysicalJournal.Cert := LeafCert Registry.PC.Journal.kept

end Kernel.Proofs.Direct.CopyGuard

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct
set_option autoImplicit false

def otherRules : NameMap Name :=
  let rules : List (Name × Name) :=
    [(``Registry.PC.Avoid.OtherSite, ``CopyGuard.OtherSite),
     (``Registry.PC.Avoid.markOther, ``CopyGuard.markOther),
     (``Registry.PC.Avoid.OtherCert, ``CopyGuard.OtherCert),
     (``Registry.PC.Avoid.OtherStep, ``CopyGuard.OtherStep),
     (``Registry.PC.Avoid.followOther, ``CopyGuard.followOther),
     (``NetRun.DenialVisit.LeafCert, ``CopyGuard.LeafCert),
     (``NetRun.DenialVisit.Leaf, ``CopyGuard.Leaf),
     (``Registry.PC.PhysicalJournal.Cert, ``CopyGuard.PhysicalJournal.Cert)]
  rules.foldl (fun table rule => table.insert rule.1 rule.2) {}

elab "copy_other_replay " dst:ident " [" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let mut table := otherRules
  for r in rules.getElems do
    table := table.insert r.raw[0].getId r.raw[2].getId
  liftCoreM (run ⟨dst.getId, table⟩ (roots.map (·.getId)))

end Kernel.Proofs.CopyReplay
