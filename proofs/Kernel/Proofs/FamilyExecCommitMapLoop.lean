import Kernel.Proofs.FamilyExecCommitMapPage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (StackRegs StackCall MapLoop stackPage)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d f : PlatformState} {k j n l t r : Nat} {ip ret : Addr}
  {m : Ram} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem execActualRegs (h : StackRegs i 0x123fe40 x) (mt : Matches x y) :
    StackRegs i 0x123fe40 y :=
  ⟨by rw [mt.regs,h.sp],by rw [mt.regs,h.bp],by rw [mt.regs,h.bx]⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem execActualLoop (h : MapLoop i 0x123fe40 r x) (mt : Matches x y) :
    MapLoop i 0x123fe40 r y :=
  ⟨execActualRegs h.toStackRegs mt,mt.pc.trans h.pc,by rw [mt.regs,h.cursor],
    by rw [mt.regs,h.limit]⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem execActualCall (h : StackCall i 0x123fe40 r ret x) (mt : Matches x y) :
    StackCall i 0x123fe40 r ret y :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.bp],by rw [mt.regs,h.bx],
    by rw [mt.regs,h.arg],by rw [mt.regs,h.va],(mt.mem.load (by direct_bounds)).trans h.fetch⟩

def ExecMapLoop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (m : Ram)
    (r t : Nat) (d : PlatformState) : Prop :=
  ExecMapState w e sig b i j a m r t d ∧ MapLoop i 0x123fe40 r (view d)

theorem ExecMapState.beginPlan (v : ExecMapState w e sig b i j a m 0 t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : StackCall i 0x123fe40 0 0x201722 (view d)) (base : (view d).regs[14] = stackPage 0) :
    Resume.PlanCost e sig (ExecMapTick w e sig b i) 2114 t d
      (ExecMapLoop w e sig b i j a m 1) := by
  refine (v.pagePlan cut hb call (by decide) (by decide)).bind (m := 6) ?_
  rintro l f ⟨next,regs,post⟩
  have addr := (post.regs 14 (by decide) (by decide)).trans base
  have seg := execFirstPageBack post.pc post.result regs addr
  have plan := next.toExecKernelVisit.leafPlan hb seg fun h => by
    rw [h.2]
    exact execLeafStore _ (by decide) (by decide) (.refl _)
  apply (plan.map (Q := ExecMapTick w e sig b i) fun _ _ _ _ _ h => .inl h).weaken
  intro u z out
  obtain ⟨_,h,mt⟩ := out.result
  exact ⟨next.afterLeaf out (fun h => by rw [h.2]; exact execMapWrite _ (.inr rfl)),
    execActualLoop h.1 mt⟩

theorem ExecMapLoop.callPlan (v : ExecMapLoop w e sig b i j a m r t d)
    (hb : Booted pin w e b) (hr : r < 256) :
    Resume.PlanCost e sig (ExecMapTick w e sig b i) 6 t d (fun l f =>
      ExecMapState w e sig b i j a m r l f ∧ StackCall i 0x123fe40 r 0x201757 (view f) ∧
      (view f).regs[13] = stackPage r ∧ (view f).regs[14] = 0x103feefff) := by
  have plan := v.1.toExecKernelVisit.leafPlan hb (execNextPageCall v.2 hr) fun h => by
    rw [h.2.2.2]
    exact execLeafStore _ (by decide) (by decide) (.refl _)
  apply (plan.map (Q := ExecMapTick w e sig b i) fun _ _ _ _ _ h => .inl h).weaken
  intro l f out
  obtain ⟨_,h,mt⟩ := out.result
  exact ⟨v.1.afterLeaf out (fun z => by rw [z.2.2.2]; exact execMapWrite _ (.inl rfl)),
    execActualCall h.1 mt,by rw [mt.regs,h.2.1],by rw [mt.regs,h.2.2.1]⟩

theorem ExecMapLoop.cyclePlan (v : ExecMapLoop w e sig b i j a m r t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b) (hr : r < 256) :
    Resume.PlanCost e sig (ExecMapTick w e sig b i) 2117 t d
      (ExecMapLoop w e sig b i j a m (r+1)) := by
  refine (v.callPlan hb hr).bind (m := 2111) ?_
  rintro l f ⟨cur,call,cursor,limit⟩
  refine (cur.pagePlan cut hb call (by decide) hr).bind (m := 3) ?_
  rintro u z ⟨next,regs,post⟩
  have idx := (post.regs 13 (by decide) (by decide)).trans cursor
  have top := (post.regs 14 (by decide) (by decide)).trans limit
  have seg := execPageBack post.pc post.result regs idx top
  have plan := next.toExecKernelVisit.leafPlan hb seg fun h => by rw [h.2]; exact .refl _
  apply (plan.map (Q := ExecMapTick w e sig b i) fun _ _ _ _ _ h => .inl h).weaken
  intro q c out
  obtain ⟨_,h,mt⟩ := out.result
  exact ⟨next.afterLeaf out (fun h => by rw [h.2]; exact .refl _),execActualLoop h.1 mt⟩

theorem ExecMapLoop.repeatPlan (v : ExecMapLoop w e sig b i j a m 1 t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b) (hn : n ≤ 255) :
    Resume.PlanCost e sig (ExecMapTick w e sig b i) (2117*n) t d
      (ExecMapLoop w e sig b i j a m (1+n)) := by
  induction n with
  | zero => exact .here v
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (ih (by omega)).bind fun loop => loop.cyclePlan cut hb (by omega)

structure ExecMapDone (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (m : Ram)
    (t : Nat) (d : PlatformState) : Prop extends ExecMapState w e sig b i j a m 256 t d where
  pc : (view d).pc = 0x201768
  regs : StackRegs i 0x123fe40 (view d)

theorem ExecMapLoop.finishPlan (v : ExecMapLoop w e sig b i j a m 256 t d)
    (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecMapTick w e sig b i) 3 t d (ExecMapDone w e sig b i j a m) := by
  have plan := v.1.toExecKernelVisit.leafPlan hb (execPageExit v.2) fun h => by
    rw [h.2.2]
    exact .refl _
  apply (plan.map (Q := ExecMapTick w e sig b i) fun _ _ _ _ _ h => .inl h).weaken
  intro l f out
  obtain ⟨_,h,mt⟩ := out.result
  exact ⟨v.1.afterLeaf out (fun h => by rw [h.2.2]; exact .refl _),
    mt.pc.trans h.1,execActualRegs h.2.1 mt⟩

def execMapCost : Nat := 2114 + (2117*255 + 3)

theorem ExecMapState.mapPlan (v : ExecMapState w e sig b i j a m 0 t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : StackCall i 0x123fe40 0 0x201722 (view d)) (base : (view d).regs[14] = stackPage 0) :
    Resume.PlanCost e sig (ExecMapTick w e sig b i) execMapCost t d
      (ExecMapDone w e sig b i j a m) := by
  unfold execMapCost
  refine (v.beginPlan cut hb call base).bind (m := 2117*255 + 3) fun start => ?_
  exact (start.repeatPlan cut hb (n := 255) (by decide)).bind (m := 3) fun last =>
    ExecMapLoop.finishPlan last hb

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
