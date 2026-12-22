import Kernel.Proofs.UserCopyNoPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open SlotModel
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {n : Nat} {x : View} {Q : View → Prop} {P : Addr → Prop}

theorem followPlain (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (h : Ready w e b) (seg : KernelState b) (proof : OtherCert P n x Q) (mt : Matches x (view b)) :
    NoPlan e sig (Registry.PC.Avoid.OtherStep P w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) :=
  (followOther inp handler h seg proof mt).map fun _ _ _ _ _ s => ⟨s.original,s.2.noEntry⟩

abbrev noCostCarry := @Caller.costCarry noCopy

end Kernel.Proofs.Direct.CopyGuard

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct
set_option autoImplicit false

elab "copy_plain_replay " dst:ident " [" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let mut table : NameMap Name := {}
  for (src,tgt) in noPlanRules do
    if src != ``Registry.PC.Avoid.OtherStep && src != ``NetRun.DenialVisit.Leaf then
      table := table.insert src tgt
  table := table.insert ``Registry.PC.Avoid.followOther ``CopyGuard.followPlain
  if (← getEnv).contains `Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry then
    table := table.insert `Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry ``CopyGuard.noCostCarry
  for r in rules.getElems do
    table := table.insert r.raw[0].getId r.raw[2].getId
  liftCoreM (run ⟨dst.getId, table⟩ (roots.map (·.getId)))

end Kernel.Proofs.CopyReplay
