import Kernel.Proofs.FamilyExecCommitReplay
import Kernel.Proofs.FamilyVmPhysMapVisit
import Kernel.Proofs.AssemblyVisitInvariant

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackRegs StackPages StackCall MapLoop stackPage stack_small stack_far exec_stack)
open Direct.UserMap (LivePage)
open Kernel.Proofs.Direct.SlotModel.Selected (MapPhysTick MapPhysTickS MapTameTick)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t r : Nat} {ip p ret : Addr} {o : StepObs}
  {m u : Ram} {x y : View}

def ExecMapTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun k c d o =>
  ExecLeafTick w e sig k c d o ∨ ∃ r, r < 256 ∧ MapPhysTickS w e sig b i (stackPage r) k c d o

theorem ExecMapTickS.old (h : ExecMapTickS w e sig b i k c d o) : ExecMapTick w e sig b i k c d o := by
  rcases h with h | ⟨r,hr,h⟩
  · exact .inl h
  · exact .inr ⟨r,hr,h.phys⟩

theorem ExecMapTickS.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : ExecMapTickS w e sig b i k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (other : i ≠ 0) : PassiveEffects VisitInvariant w e sig b k := by
  rcases hit with h | ⟨_,_,h⟩
  · exact Direct.NetRun.DenialVisit.Leaf.visitEffects hb edge h
  · exact Selected.MapPhysTickS.visitEffects hb edge h fun z => (other z).elim

theorem ExecMapState.pagePlanS (v : ExecMapState w e sig b i j a m r t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : StackCall i 0x123fe40 r ret (view d)) (low : ret.toNat < 2^30) (hr : r < 256) :
    Resume.PlanCost e sig (ExecMapTickS w e sig b i) 2108 t d (fun l f =>
      ExecMapState w e sig b i j a m (r+1) l f ∧ StackRegs i 0x123fe40 (view f) ∧
      LivePage w i (stackPage r) 0x123fe48 ret (view d) (view f)) := by
  have caller := call.caller (by decide) exec_stack low v.resources.io.data
    (v.selected.image.slots i) (v.resources.io.slots i) hr
  have plan := v.selected.mapCheckedPhysS (k := t) (sig := sig) (model := b) hb.2.1
    v.resources.dma caller (v.toExecKernelVisit.availableFrom cut)
  rw [v.pages.cost hr] at plan
  apply (plan.map (Q := ExecMapTickS w e sig b i) fun _ _ _ _ _ h => .inr ⟨r,hr,h⟩).weaken
  rintro l f ⟨path,_,_,_,_,_,sel,_,_,data,post⟩
  have fr : Frame ExecMapLocal d.cpu.external f.cpu.external :=
    post.frame.mono fun _ hp => ⟨Direct.Inputs.stable hb.1 (ExecMapLocal.input hp),hp.outside i hr⟩
  have steps := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ hit =>
    execMapAdvance (execMapTame hit.phys) hb.1
  have visit := v.toExecKernelVisit.advance hb steps sel data
    (fr.mono fun _ h => .inl (.inl h)) (fr.mono fun _ h => .inl (.inr (.inl h)))
  exact ⟨⟨visit,v.frame.trans (fr.mono fun _ h => .inl h),
    (fr.load execMapSaved).trans v.saved,execStackPages hb.1 v.pages hr post⟩,
    ⟨post.sp,(post.regs 5 (by decide) (by decide)).trans call.bp,
      (post.regs 3 (by decide) (by decide)).trans call.bx⟩,post⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
