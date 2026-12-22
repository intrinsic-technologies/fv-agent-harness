import Kernel.Proofs.FamilyExecSlotOwner
import Kernel.Proofs.EgressRunPassive

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (Written)
open Direct.UserAlloc (brkArea BrkBounds)
open Direct.RoleLoader (proc proc_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t u : Nat} {ip : Addr}

def FreshWords (p : Addr) : Prop :=
  Window 0x62a9c0 22 p ∨ Kernel.Proofs.Direct.RunService.CounterBytes p ∨ Kernel.Proofs.Direct.EgressRun.TxIndices p

theorem FreshWords.range {p : Addr} (hp : FreshWords p) : 0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9ec := by
  rcases hp with h | h | h
  · unfold Window at h
    omega
  · have h' : Window 0x62a9e8 4 p := h
    unfold Window at h'
    omega
  · have h' : Window 0x62a9e4 4 p := h
    unfold Window at h'
    omega

theorem FreshWords.input {p : Addr} (hp : FreshWords p) : Inputs p :=
  SlotModel.Workspace.input (.inl ⟨by have := hp.range; omega,by have := hp.range; omega⟩)

variable [Kernel.Proofs.NetworkConfig]

theorem ExecSegmented.breakPlanQ (v : ExecSegmented w e sig b i j a d.cpu.external t c)
    (vec : ExecVectors w e sig b i j a n u d) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (ExecLeafTick w e sig) 3 t c
      (fun l f => ExecCommitted w e sig b i j a d.cpu.external l f ∧
        Frame FreshWords c.cpu.external f.cpu.external) := by
  have area : Inside (ExecRestoreBytes i) 0x123feb0 8 := by
    refine ⟨by decide,by decide,fun _ lo hi => .inr (.inr ?_)⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window; omega
  have read : memLoad (view c).ram 0x123feb0 64 = memLoad d.cpu.external 0x123feb0 64 :=
    v.frame.load area
  obtain ⟨_,lo,hi⟩ := vec.elfBounds
  have stores := execBreakStores v.pc v.regs.bx v.info read lo hi
  have plan := v.toExecRestoring.toExecKernelVisit.finishLeafPlanS hb stores fun h mt =>
    ⟨(execBreakActual h mt).1.mono (fun _ => .inl),(execBreakActual h mt).2⟩
  apply plan.weaken
  rintro l f ⟨next,y,h,mt⟩
  have ctx := (h.context v.context).frame (mt.mem.mono fun _ hp => execContextInput hp)
  have owner : Schedule.owner f.cpu.external = 0xffffffff :=
    (mt.mem.load (a := 0x20d1f8) (n := 32) (by direct_bounds)).trans
      ((execBreakOwner h).trans v.unowned)
  have words : Frame FreshWords c.cpu.external f.cpu.external := by
    have written : Frame FreshWords (view c).ram y.ram := by
      rw [h.mem]
      apply (Direct.RoleLoader.setBreak_frame _ _ _).mono
      intro p hp
      have := proc_nat i
      have := i.isLt
      have := FreshWords.range hp
      unfold Window
      omega
    exact written.trans (mt.mem.mono fun _ hp => FreshWords.input hp)
  refine ⟨⟨⟨next,ctx,owner,v.frame.trans (execBreakActual h mt).1⟩,mt.pc.trans h.pc,?_,
    h.bounds.brk.frame (mt.mem.mono fun _ hp => execBreakInput hp)⟩,words⟩
  rw [mt.regs]
  exact (h.regs 4 (by decide) (by decide)).trans v.regs.sp

theorem ExecCommitted.freshPlanQ (v : ExecCommitted w e sig b i j a d.cpu.external l f)
    (vec : ExecVectors w e sig b i j a n t d) (cut : CommitInput w e sig b k i ip j a)
    (words : ExecReplyWords i a.cpu.external) :
    Resume.PlanCost e sig (ExecLeafTick w e sig) 37 l f (fun u c =>
      ExecFreshVisit w e sig b k i u c ∧ Frame FreshWords f.cpu.external c.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have plan := v.toExecRestoring.toExecKernelVisit.finishLeafPlanS here.boot
    (v.successFrom vec cut words) fun post mt => by
      have mem := execRaxActual post.2 mt
      exact ⟨mem.frame.mono (fun _ => .inl),mem.breaks⟩
  apply plan.weaken
  rintro u c ⟨next,z,⟨sch,eq⟩,mt⟩
  have mem := execRaxActual eq mt
  have state : ExecRestoring w e sig b i j a d.cpu.external u c :=
    ⟨next,mem.context v.context,mem.unowned v.unowned,v.frame.trans mem.frame⟩
  have words : Frame FreshWords f.cpu.external c.cpu.external := by
    have stored : Frame FreshWords f.cpu.external z.ram := by
      rw [eq]
      apply (execRaxFrame i f.cpu.external).mono
      intro p hp
      have := proc_nat i
      have := i.isLt
      have := FreshWords.range hp
      unfold Window
      omega
    exact stored.trans (mt.mem.mono fun _ hp => FreshWords.input hp)
  exact ⟨state.freshFrom vec cut ⟨mt.pc.trans sch.pc,by rw [mt.regs,sch.sp],by rw [mt.regs,sch.tf],
    (mt.mem.load (by direct_bounds)).trans sch.ret⟩,words⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
