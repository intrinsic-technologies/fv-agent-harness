import Kernel.Proofs.UserCopyCallerCost
import Kernel.Proofs.UserCopyScanMark
import Kernel.Proofs.UserCopyOtherReplay
import Kernel.Proofs.UserCopyOtherSites

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false

def noCopy : Caller.Test := fun _ _ _ a => NoEntry a.cpu.RIP

abbrev NoPlan (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Resume.PlanCost e sig (WithNoEntry P)

abbrev NoPlan.here := @Caller.PlanCost.here noCopy
abbrev NoPlan.bind := @Caller.PlanCost.bind noCopy
abbrev NoPlan.weaken := @Caller.PlanCost.weaken noCopy
abbrev NoPlan.recount := @Caller.PlanCost.recount noCopy
abbrev NoPlan.map := @Caller.PlanCost.map noCopy
abbrev NoPlan.history := @Caller.PlanCost.history noCopy
abbrev NoPlan.mapState := @Caller.PlanCost.mapState noCopy
abbrev NoPlan.bindVariable := @Caller.bindVariable noCopy

theorem otherSites {n : Nat} {P : Addr → Prop} {x : View} {Q : View → Prop}
    (h : OtherCert P n x Q) : AvoidCert P ScanMark n x Q := by
  induction h with
  | done p => exact .done p
  | issue site pc guard safe _ ih => exact .issue ⟨site.1,site.2.noEntry⟩ pc guard safe ih

end Kernel.Proofs.Direct.CopyGuard

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct
set_option autoImplicit false

def noPlanRules : NameMap Name :=
  let rules : List (Name × Name) :=
    [(``Resume.PlanCost, ``CopyGuard.NoPlan),
     (``Resume.PlanCost.here, ``CopyGuard.NoPlan.here),
     (``Resume.PlanCost.bind, ``CopyGuard.NoPlan.bind),
     (``Resume.PlanCost.weaken, ``CopyGuard.NoPlan.weaken),
     (``Resume.PlanCost.recount, ``CopyGuard.NoPlan.recount),
     (``Resume.PlanCost.map, ``CopyGuard.NoPlan.map),
     (``Resume.PlanCost.history, ``CopyGuard.NoPlan.history),
     (``Resume.PlanCost.mapState, ``CopyGuard.NoPlan.mapState),
     (``RunGuardCold.Cost.bindVariable, ``CopyGuard.NoPlan.bindVariable)]
  rules.foldl (fun table rule => table.insert rule.1 rule.2) otherRules

elab "copy_no_replay " dst:ident " [" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let mut table := noPlanRules
  for r in rules.getElems do
    table := table.insert r.raw[0].getId r.raw[2].getId
  liftCoreM (run ⟨dst.getId, table⟩ (roots.map (·.getId)))

end Kernel.Proofs.CopyReplay
