import Kernel.Proofs.AssemblyExecDispatch
import Kernel.Proofs.FamilyExecSlotPointer
import Kernel.Proofs.FamilyExecSlotValidate
import Kernel.Proofs.FamilyExecSlotCopy
import Kernel.Proofs.FamilyExecSlotStr
import Kernel.Proofs.FamilyPathsResolveCallerSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a c : PlatformState} {o : StepObs}

def ExecTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t x y obs => SysTransition.Driver.Framed.Step w e sig t x y obs ∨
    ExecPtrTickS True (fun _ => False) (fun _ _ => False) w e sig t x y obs ∨
    FsRun.Resolve.CopyTickS w e sig t x y obs ∨ FsRun.Resolve.CallTickS w e sig t x y obs

theorem ExecTickS.old (hit : ExecTickS w e sig k a c o) : ExecTick w e sig k a c o := by
  rcases hit with s | p | cpy | call
  · exact .inl s.1.1.1
  · exact .inr (.inl (ExecPtrTickS.old p))
  · exact .inr (.inr (.inl cpy.1))
  exact .inr (.inr (.inr call.toX))

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly.Slice (SlotTameS StrongTick)
open SlotModel.HighCert (ExecTickS)
open SlotModel.ProcessRun.Family (ExecCopyTickS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {o : StepObs} {R : Resume.Post}

def PreCheckS (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun t x y obs => ExecTickS w e sig t x y obs ∨
      (i ≠ 0 ∧ ExecCopyTickS i w e sig t x y obs)

theorem PreCheckS.old (hit : PreCheckS i w e sig k a c o) : PreCheck i w e sig k a c o := by
  rcases hit with low | ⟨slot,high⟩
  · exact .inl low.old
  exact .inr ⟨slot,SlotTameS.old high.1⟩

theorem validationCarry (mem : restricted w a.cpu.external)
    (sel : SlotModel.Selected w e i a) (slot : i ≠ 0)
    (run : Resume.PlanCost e sig (SlotTameS i SlotModel.HighCert.physKeep w e sig) n k a R) :
    Resume.PlanCost e sig (PreCheckS i w e sig) n k a R := by
  have carried := SysTransition.costCarry
    (X := fun t x _ _ => BootPair.ModelReplay w e sig t x ∧ x.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    run ⟨mem,sel.root⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.root.trans cur.2⟩)
  exact (carried.map (Q := PreCheckS i w e sig)
    fun _ _ _ _ _ hit => .inr ⟨slot,hit⟩).weaken fun out => out.1

theorem PreCheckS.memory (hw : valid w) (mem : restricted w a.cpu.external)
    (path : Span e sig (ExecTickS w e sig) j a k c) : restricted w c.cpu.external :=
  path.fold (fun _ d => restricted w d.cpu.external) mem fun _ _ _ _ prev edge h =>
    prev.frame (((execEdge a hw prev edge (ExecTickS.old h)).fresh.park hw).1.1.step.frame.mono
      fun _ hp => .inr (.inr hp))

theorem PreCheckS.restrictedStep (b : PlatformState) (hw : valid w)
    (mem : restricted w a.cpu.external) (edge : Edge e sig k a c o)
    (hit : PreCheckS i w e sig k a c o) : restricted w c.cpu.external :=
  mem.frame (((PreCheck.edge b hw mem edge hit.old).1.fresh.park hw).1.1.step.frame.mono
    fun _ hp => .inr (.inr hp))

theorem PreCheckS.checked (b : PlatformState) (hw : valid w)
    (mem : restricted w a.cpu.external) (edge : Edge e sig k a c o)
    (hit : PreCheckS i w e sig k a c o) :
    StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o := by
  have h := (PreCheck.edge b hw mem edge hit.old).1.fresh
  exact ⟨h.strong,(h.park hw).2.2.2.2.1⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
