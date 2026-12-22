import Kernel.Proofs.FamilyWait4FreshRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (Reply AtSchedule raxCell stateCell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def ReplyPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (l : Nat) (c : PlatformState) : Resume.Post := fun l' d =>
  Span e sig (Registry.PC.Avoid.Step HistKept w e sig) l c l' d ∧ l + 14 ≤ l' ∧
  SlotModel.Ready w e d ∧ SlotModel.KernelState d ∧ SlotModel.Kept c d ∧ SlotModel.DataKept c d ∧
  ∃ t, AtSchedule t ∧ t.ram = memStore (view c).ram (raxCell i) (view c).regs[0] ∧ Matches t (view d)

def ReplyCost (e : PlatformEnv) (sig : SignalSchedule) (w : InitialWorld) (_b : PlatformState)
    (n l : Nat) (c : PlatformState) (R : Resume.Post) : Prop :=
  ∃ i, n = 14 ∧ EnvValid c6iMetalLayout e ∧ Reply i (view c) ∧
    memLoad (view c).ram 0x123ff48 64 = 0x2070b2 ∧ memLoad (view c).ram (stateCell i) 32 = 1 ∧
    (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧
    ∀ {l' d}, ReplyPost w e sig i l c l' d → R l' d

theorem replyPlan {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {i : Fin 16} {l : Nat}
    (he : EnvValid c6iMetalLayout e) (rep : Reply i (view c))
    (top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad (view c).ram (stateCell i) 32 = 1)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (rd : SlotModel.Ready w e c) (kc : SlotModel.KernelState c) :
    ReplyCost e sig w b 14 l c (ReplyPost w e sig i l c) :=
  ⟨i,rfl,he,rep,top,ready,value,rd,kc,fun h => h⟩

theorem ReplyCost.weaken {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
    {b : PlatformState} {l n : Nat} {c : PlatformState} {R S : Resume.Post}
    (p : ReplyCost e sig w b n l c R) (f : ∀ {j d}, R j d → S j d) :
    ReplyCost e sig w b n l c S := by
  obtain ⟨i,eq,he,rep,top,ready,value,rd,kc,post⟩ := p
  exact ⟨i,eq,he,rep,top,ready,value,rd,kc,fun h => f (post h)⟩

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some (.thmInfo th) := env.find? ``Fresh.waitAnswer | throwError "Missing fresh wait4 answer"
  let factor := fun (e : Expr) => e.replace fun t =>
    if t.isConstOf ``Fresh.replyPlan then some (mkConst ``replyPlan)
    else if t.isAppOfArity ``Resume.PlanCost 3 || t.isAppOfArity ``Resume.PlanCost.weaken 3 then
      let args := t.getAppArgs
      if args[2]!.isAppOfArity ``Fresh.Tick 5 then
        let tick := args[2]!.getAppArgs
        let dst := if t.isAppOfArity ``Resume.PlanCost 3 then ``ReplyCost else ``ReplyCost.weaken
        -- Fresh.Tick takes the network configuration before the world.
        some (mkApp5 (mkConst dst) tick[0]! args[0]! args[1]! tick[1]! tick[4]!)
      else none
    else none
  let type := factor th.type
  if type == th.type then throwError "Missing fresh reply plan"
  liftCoreM (addDecl (.thmDecl {
    name := `Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait.waitAnswer
    type
    value := factor th.value
    levelParams := th.levelParams }))

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
