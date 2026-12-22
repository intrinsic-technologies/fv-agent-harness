import Kernel.Proofs.FamilyExecCommitOrphan
import Kernel.Proofs.ProcessRunExitWaiting
import Kernel.Proofs.ProcessDescriptorsSweep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep cleanupCost)
open Assembly.Slice (StrongTick UserResources ExitedStop StrongCosted)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f z : PlatformState} {k j n l t : Nat} {ip : Addr} {o : StepObs}

theorem ExecFailed.owns (v : ExecFailed w e sig b i j a l f)
    (cut : CommitEntry w e sig b k i ip j a) : ownsFp f.cpu.external i = true := by
  apply ProcessExit.ownsOf
  refine (v.header.load (a := 0x20d1f8) (n := 32) ?_).trans cut.peers.owned
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  left
  unfold Window
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem ExecReturned.resources (r : ExecReturned w e sig i f t z n d)
    (v : ExecFailed w e sig b i j a l f) (h : ExecOrphan w e sig i l f t z)
    (hb : Booted pin w e b) : UserResources w d := by
  obtain ⟨s,u,scan,tail,_,fr⟩ := r.route
  have res := v.resources
  have scanK := scan.path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel
  have tailK := tail.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.1.kernel
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceCleanup hb.1 res.io res.dma h.path
  obtain ⟨io',dma'⟩ := SlotModel.Schedule.resourceKernel hb.1 io dma (scanK.trans tailK)
  have keep : RunGuardCold.CleanupKeep.Kept i f.cpu.external d.cpu.external :=
    (RunGuardCold.CleanupKeep.release execExitStack h.entry).trans
      (RunGuardCold.CleanupKeep.orphan scan.mem fr)
  obtain ⟨root,cwd⟩ := RunGuardCold.CleanupKeep.transfer res.root res.cwd keep
    (FaultDispatch.exitLive h.entry scan.mem fr)
  refine ⟨RunGuardCold.CleanupTables.exitTables execExitStack h.entry scanK scan.mem tailK fr
    res.tables,io',root,dma',cwd,fun p live => ?_⟩
  obtain ⟨ne,prior⟩ := (FaultDispatch.exitLive h.entry scan.mem fr p).mp live
  exact (res.brk p prior).frame (keep.mono fun _ hp => .inr ⟨p,ne,.inr hp⟩)

theorem ExecReturned.device (r : ExecReturned w e sig i f t z n d)
    (v : ExecFailed w e sig b i j a l f) (h : ExecOrphan w e sig i l f t z)
    (hb : Booted pin w e b) : Assembly.Device w e sig b n d := by
  obtain ⟨s,u,scan,tail,_,fr⟩ := r.route
  obtain ⟨p,c,_,_,release,_,unmap,_⟩ := h.release
  have relF : Span e sig (fun q x y obs => CleanupStep w e sig q x y obs ∧
      RunService.FlagSkip e sig q x y obs) l f p c :=
    release.map fun _ _ _ _ _ hit =>
      ⟨.trap hit.1.1.1,RunService.FlagSkip.ofBefore hit.1.2.2⟩
  have unmapF : Span e sig (fun q x y obs => CleanupStep w e sig q x y obs ∧
      RunService.FlagSkip e sig q x y obs) p c t z :=
    unmap.map fun _ _ _ _ _ tick => ⟨tick.kept.1,RunService.FlagSkip.ofBefore tick.beforeStore⟩
  have scanF : Span e sig (fun q x y obs => KernelChecked w e sig q x y obs ∧
      RunService.FlagSkip e sig q x y obs) t z s u :=
    scan.path.map fun _ _ _ _ _ hit => ⟨hit.1.kernel,RunService.FlagSkip.ofSafe hit.1.safe⟩
  have tailF : Span e sig (fun q x y obs => KernelChecked w e sig q x y obs ∧
      RunService.FlagSkip e sig q x y obs) s u n d :=
    tail.map fun _ _ _ _ _ hit => ⟨hit.1.1.kernel,RunService.FlagSkip.ofSafe hit.1.1.safe⟩
  exact (Assembly.Device.exitCleanup v.common.device hb v.covered v.registered execExitStack
    (relF.trans unmapF) h.entry scanF scan.mem tailF fr).1

theorem ExecReturned.commons (r : ExecReturned w e sig i f t z n d)
    (v : ExecFailed w e sig b i j a l f) (h : ExecOrphan w e sig i l f t z)
    (hb : Booted pin w e b) (res : UserResources w d)
    (dead : ¬ Transport.live KernelLinkMap.pinned d i) :
    Assembly.Commons w e sig b n d ∧ RunService.Registration e sig b n d ∧
      UserRun.Prior sig n d ∧ UserState.Image d.cpu.external := by
  obtain ⟨s,u,scan,tail,len,fr⟩ := r.route
  obtain ⟨_,_,visit,retains,release,sub,unmap,_⟩ := h.release
  have log := tail.map (Q := Registry.PC.Journal.Step w e sig) fun _ _ _ _ _ hit =>
    execLeafJournal hit
  obtain ⟨reg,prior,image,_,frame,memory⟩ :=
    RunGuardCold.exitKeep execExitStack h.entry h.path scan.path scan.mem log fr hb v.registered
      r.ready (by omega) r.kept
  obtain ⟨owner,channels⟩ := v.common.channels
  have history : Registry.ChannelState (traceWith e sig b) l owner :=
    ⟨v.seen,v.common.roles,channels⟩
  exact ⟨RunGuardCold.exitCommons history v.state v.covered release
    (fun hit => hit.1.1.1.priv.1)
    (fun hit => FaultDispatch.AvoidTrap.Step.release sub hit) retains unmap scan.path log
    res.tables v.common.tables frame memory (r.device v h hb) v.common.fixed
    (fun q ne f => visit.others execExitStack ne f) dead,reg,prior,image⟩

def ExecExitTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b f : PlatformState) (i : Fin 16) : Check := fun k c d o =>
  ExecCleanupTick w e sig b f i k c d o ∨ ExecReturnTick w e sig k c d o

theorem ExecExitTick.strong (h : ExecExitTick w e sig b f i k c d o) :
    StrongTick w e sig b k c d o :=
  h.elim ExecCleanupTick.strong fun hit => ExecReturnTick.strong hit b

theorem ExecReturned.exited (r : ExecReturned w e sig i f t z n d)
    (v : ExecFailed w e sig b i j a l f) (h : ExecOrphan w e sig i l f t z)
    (cut : CommitEntry w e sig b k i ip j a)
    (span : Span e sig (ExecExitTick w e sig b f i) l f n d) :
    ExitedStop w e sig b k i n d := by
  obtain ⟨_,_,_,here,_,path,_⟩ := v.toExecKernelVisit.history cut
  have hb := here.boot
  have pre := path.map (Q := RunEdge w e sig) fun _ _ _ _ _ hit => hit.1.step
  have post := span.map (Q := RunEdge w e sig) fun _ _ _ _ _ hit =>
    (ExecExitTick.strong hit).1.1.1.step
  have edges := (here.inv.1.trans pre).trans post
  obtain ⟨cov,atD,_⟩ := span.traced v.state v.covered
  have len := span.fold (fun q _ => l ≤ q) (Nat.le_refl _)
    fun _ _ _ _ old _ _ => Nat.le_succ_of_le old
  obtain ⟨idx,le,user⟩ := v.seen
  obtain ⟨_,_,scan,_,_,fr⟩ := r.route
  have res := r.resources v h hb
  obtain ⟨common,reg,prior,image⟩ := r.commons v h hb res (fun live => ((FaultDispatch.exitLive h.entry scan.mem fr i).mp live).1 rfl)
  refine ⟨⟨hb,cov,atD,edges,⟨idx,Nat.le_trans le len,user⟩,r.ready,
    .inl ⟨.inl rfl,r.kernel⟩,r.kept.root.trans h.entry.root,
    RunGuardCold.exitRestoreRoot execExitStack h.entry (scan.mem.trans fr),
    FaultDispatch.exitOwnerNone execExitStack h.entry scan.mem fr (v.owns cut),
    (fun _ no => nomatch no),h.entry.machine.system.transfer r.kept.regs,image,?_,
    (h.entry.data.trans r.data).ordinary v.data,prior,(fun _ no => nomatch no),reg,common,res,
    FaultDispatch.exitPeers execExitStack h.entry scan.mem fr (cut.others (.ofHeader v.header))⟩,
    r.schedule,fun hl => ((FaultDispatch.exitLive h.entry scan.mem fr i).mp hl).1 rfl⟩
  rw [r.data.debugctl]
  exact h.entry.machine.off

theorem ExecFailed.exitedPlan (v : ExecFailed w e sig b i j a l f)
    (cut : CommitEntry w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ExecExitTick w e sig b f i) cost l f
      (ExitedStop w e sig b k i) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have first := (v.cleanupPlan cut).map (Q := ExecExitTick w e sig b f i)
    fun _ _ _ _ _ hit => .inl hit
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable first.history
    (S := ExitedStop w e sig b k i) fun post => by
      obtain ⟨path,_,h⟩ := post
      have last := (h.returnPlan v here.boot words).map (Q := ExecExitTick w e sig b f i)
        fun _ _ _ _ _ hit => .inr hit
      exact ⟨_,last.history.weaken fun out => out.2.2.exited v h cut (path.trans out.1)⟩
  exact ⟨releaseCost (view f) i 0x123fe70 + cleanupCost f.cpu.external i i + m,
    by unfold releaseCost; omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
