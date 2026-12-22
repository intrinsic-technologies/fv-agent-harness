import Kernel.Proofs.ProcessSwitchImageVmExecStep
import Kernel.Proofs.FamilyExecQueueMapWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackRegs StackPages StackCall MapLoop stackPage stack_small stack_far exec_stack)
open Direct.UserMap (LivePage offMap bottom)
open Kernel.Proofs.Direct.ProcessSwitch.VmImage (Pages)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t r : Nat} {ip p q ret : Addr} {o : StepObs}
  {m u : Ram} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
private theorem pageOutside (hp : Pages i p) (hr : r < 256) :
    offMap i (stackPage r) 0x123fe48 p := by
  have bd := hp.area
  unfold BootPT.area at bd
  have cnt := Direct.UserMap.count_nat i
  have small := stack_small hr
  have high := small.frame_lo i
  have pte := small.pte_nat i
  have sp : (bottom 0x123fe48).toNat = 0x123fe10 := by decide
  have si := i.isLt
  refine ⟨by unfold Window; omega,by unfold Window; omega,?_,by unfold Window; omega⟩
  obtain ⟨v,ne,page⟩ := hp
  intro word
  apply page.2 i ne.symm
  change (c6iMetalLayout.slotPml4 i).toNat ≤ p.toNat ∧
    p.toNat < (c6iMetalLayout.slotPml4 i).toNat + 0x48000
  unfold Direct.UserMap.Small at small
  unfold Window at word
  omega

theorem ExecLeafVisit.pagesFrame {cost : Nat} {Q : View → Prop}
    (out : ExecLeafVisit w e sig b i j a t d cost Q l f) :
    Frame (Pages i) d.cpu.external f.cpu.external :=
  out.frame.mono fun _ hp => .inr (.inr (.inl hp.area))

theorem ExecMapState.pagePlanPages (v : ExecMapState w e sig b i j a m r t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : StackCall i 0x123fe40 r ret (view d)) (low : ret.toNat < 2^30) (hr : r < 256) :
    Resume.PlanCost e sig (ExecMapTickS w e sig b i) 2108 t d (fun l f =>
      (ExecMapState w e sig b i j a m (r+1) l f ∧ StackRegs i 0x123fe40 (view f) ∧
        LivePage w i (stackPage r) 0x123fe48 ret (view d) (view f)) ∧
      Frame (Pages i) d.cpu.external f.cpu.external) := by
  refine (v.pagePlanS cut hb call low hr).weaken ?_
  intro l f out
  exact ⟨out,out.2.2.frame.mono fun _ hp => ⟨Direct.Inputs.stable hb.1 hp.input,pageOutside hp hr⟩⟩

theorem ExecMapState.beginPlanPages (v : ExecMapState w e sig b i j a m 0 t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : StackCall i 0x123fe40 0 0x201722 (view d)) (base : (view d).regs[14] = stackPage 0) :
    Resume.PlanCost e sig (ExecMapTickS w e sig b i) 2114 t d (fun l f =>
      ExecMapLoop w e sig b i j a m 1 l f ∧ Frame (Pages i) d.cpu.external f.cpu.external) := by
  refine (v.pagePlanPages cut hb call (by decide) (by decide)).bind (m := 6) ?_
  intro l f ⟨⟨next,regs,post⟩,f1⟩
  have addr := (post.regs 14 (by decide) (by decide)).trans base
  have seg := execFirstPageBack post.pc post.result regs addr
  have plan := next.toExecKernelVisit.leafPlan hb seg fun h => by
    rw [h.2]
    exact execLeafStore _ (by decide) (by decide) (.refl _)
  apply (plan.map (Q := ExecMapTickS w e sig b i) fun _ _ _ _ _ h => .inl h).weaken
  intro u z out
  have f2 := out.pagesFrame
  obtain ⟨_,h,mt⟩ := out.result
  exact ⟨⟨next.afterLeaf out (fun h => by rw [h.2]; exact execMapWrite _ (.inr rfl)),
    execActualLoop h.1 mt⟩,f1.trans f2⟩

theorem ExecMapLoop.callPlanPages (v : ExecMapLoop w e sig b i j a m r t d)
    (hb : Booted pin w e b) (hr : r < 256) :
    Resume.PlanCost e sig (ExecMapTickS w e sig b i) 6 t d (fun l f =>
      (ExecMapState w e sig b i j a m r l f ∧ StackCall i 0x123fe40 r 0x201757 (view f) ∧
        (view f).regs[13] = stackPage r ∧ (view f).regs[14] = 0x103feefff) ∧
      Frame (Pages i) d.cpu.external f.cpu.external) := by
  have plan := v.1.toExecKernelVisit.leafPlan hb (execNextPageCall v.2 hr) fun h => by
    rw [h.2.2.2]
    exact execLeafStore _ (by decide) (by decide) (.refl _)
  apply (plan.map (Q := ExecMapTickS w e sig b i) fun _ _ _ _ _ h => .inl h).weaken
  intro l f out
  have f1 := out.pagesFrame
  obtain ⟨_,h,mt⟩ := out.result
  exact ⟨⟨v.1.afterLeaf out (fun z => by rw [z.2.2.2]; exact execMapWrite _ (.inl rfl)),
    execActualCall h.1 mt,by rw [mt.regs,h.2.1],by rw [mt.regs,h.2.2.1]⟩,f1⟩

theorem ExecMapLoop.cyclePlanPages (v : ExecMapLoop w e sig b i j a m r t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) (hr : r < 256) :
    Resume.PlanCost e sig (ExecMapTickS w e sig b i) 2117 t d (fun l f =>
      ExecMapLoop w e sig b i j a m (r+1) l f ∧ Frame (Pages i) d.cpu.external f.cpu.external) := by
  refine (v.callPlanPages hb hr).bind (m := 2111) ?_
  intro l f ⟨⟨cur,call,cursor,limit⟩,f1⟩
  refine (cur.pagePlanPages cut hb call (by decide) hr).bind (m := 3) ?_
  intro u z ⟨⟨next,regs,post⟩,f2⟩
  have idx := (post.regs 13 (by decide) (by decide)).trans cursor
  have top := (post.regs 14 (by decide) (by decide)).trans limit
  have seg := execPageBack post.pc post.result regs idx top
  have plan := next.toExecKernelVisit.leafPlan hb seg fun h => by rw [h.2]; exact .refl _
  apply (plan.map (Q := ExecMapTickS w e sig b i) fun _ _ _ _ _ h => .inl h).weaken
  intro q g out
  have f3 := out.pagesFrame
  obtain ⟨_,h,mt⟩ := out.result
  exact ⟨⟨next.afterLeaf out (fun h => by rw [h.2]; exact .refl _),execActualLoop h.1 mt⟩,
    (f1.trans f2).trans f3⟩

theorem ExecMapLoop.repeatPlanPages (v : ExecMapLoop w e sig b i j a m 1 t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b) (hn : n ≤ 255) :
    Resume.PlanCost e sig (ExecMapTickS w e sig b i) (2117*n) t d (fun l f =>
      ExecMapLoop w e sig b i j a m (1+n) l f ∧ Frame (Pages i) d.cpu.external f.cpu.external) := by
  induction n with
  | zero => exact .here ⟨v,.refl _⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    refine (ih (by omega)).bind ?_
    intro l f ⟨loop,f1⟩
    refine (loop.cyclePlanPages cut hb (by omega)).weaken ?_
    intro q g ⟨next,f2⟩
    exact ⟨next,f1.trans f2⟩

theorem ExecMapLoop.finishPlanPages (v : ExecMapLoop w e sig b i j a m 256 t d)
    (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecMapTickS w e sig b i) 3 t d (fun l f =>
      ExecMapDone w e sig b i j a m l f ∧ Frame (Pages i) d.cpu.external f.cpu.external) := by
  have plan := v.1.toExecKernelVisit.leafPlan hb (execPageExit v.2) fun h => by
    rw [h.2.2]
    exact .refl _
  apply (plan.map (Q := ExecMapTickS w e sig b i) fun _ _ _ _ _ h => .inl h).weaken
  intro l f out
  have f1 := out.pagesFrame
  obtain ⟨_,h,mt⟩ := out.result
  exact ⟨⟨v.1.afterLeaf out (fun h => by rw [h.2.2]; exact .refl _),
    mt.pc.trans h.1,execActualRegs h.2.1 mt⟩,f1⟩

theorem ExecMapState.mapPlanPages (v : ExecMapState w e sig b i j a m 0 t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : StackCall i 0x123fe40 0 0x201722 (view d)) (base : (view d).regs[14] = stackPage 0) :
    Resume.PlanCost e sig (ExecMapTickS w e sig b i) execMapCost t d (fun l f =>
      ExecMapDone w e sig b i j a m l f ∧
      Frame (Pages i) d.cpu.external f.cpu.external) := by
  unfold execMapCost
  refine (v.beginPlanPages cut hb call base).bind (m := 2117*255 + 3) ?_
  intro l f ⟨start,f1⟩
  refine (start.repeatPlanPages cut hb (n := 255) (by decide)).bind (m := 3) ?_
  intro q g ⟨last,f2⟩
  refine (ExecMapLoop.finishPlanPages last hb).weaken ?_
  intro u z ⟨done,f3⟩
  exact ⟨done,(f1.trans f2).trans f3⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
