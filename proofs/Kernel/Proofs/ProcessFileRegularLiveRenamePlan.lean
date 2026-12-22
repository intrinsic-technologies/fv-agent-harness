import Kernel.Proofs.ProcessFileRegularLiveRenameRoute
import Kernel.Proofs.ProcessFilesRenameRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.ProcessFiles.Regular.Holders (LivePlan LivePost)
open Kernel.Proofs.Registry.PC
open Paths (PathResultF BodyTick pathScratch callerUid)
open Kernel.Proofs.Direct.ProcessFiles.Ordinary (Cost)
open Kernel.Proofs.RenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Paths (pathWalkS pathTypedS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {m : Ram} {rs : Regs}

-- Keep the arguments of Rename.Trace.Outcome for proof replay.
def LiveOutcome [Kernel.Proofs.NetworkConfig] (_w : InitialWorld) (_e : PlatformEnv) (_sig : SignalSchedule)
    (_k : Nat) (a : PlatformState) (i : Fin 16) (rs : Regs) (m : Ram) (d : View) : Prop :=
  ∃ y q, ProcessPath.Post a i 0x123fe20 0x204ae6 y ∧ ProcessPath.DomainPost (view a) y ∧
    OldResolved i rs m y ∧ Matches q d ∧
    (Returned rs m y.ram (fun _ => False) q ∨
     (y.regs[0] = 0 ∧ ∃ b₂ x₂ z, NewCall i rs y.ram x₂ ∧ Matches x₂ (view b₂) ∧
      ProcessPath.Post b₂ i 0x123fe20 0x204b09 z ∧ LivePost (view b₂) z i ∧
      Resolved i rs m z ∧ Returned rs m z.ram (fun r => z.regs[0] = 0 ∧
        Kernel.Proofs.LiveRename.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.Accepted i z.ram r) q))

private theorem oldLiveLookup (plan : LivePlan) (c : OldCall i rs m x) (mt : Matches x (view a))
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, 0 < cost ∧ Cost e sig (Resolve.CallTickS w e sig) cost k a (fun t b =>
      Resolve.CallResult w e sig k a 0x123fe20 0x204ae6 t b ∧
        ∃ z, ProcessPath.Post a i 0x123fe20 0x204ae6 z ∧ Matches z (view b) ∧
          ProcessPath.DomainPost (view a) z ∧ LivePost (view a) z i) := by
  refine plan (s := 0x123fe20) (ret := 0x204ae6) (k := k) handler inputs ks hm (mt.pc.trans c.pc)
    (by rw [mt.regs]; exact c.sp) ⟨by decide,by decide⟩ (c.fetch mt)
    (by rw [mt.regs]; exact c.proc) ?_ ?_ ?_ (c.outputs mt) (by decide)
  · rw [mt.regs,c.path]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,c.name]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,c.name,c.path]
    decide

private theorem newLiveLookup (plan : LivePlan) (c : NewCall i rs m x) (mt : Matches x (view a))
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, 0 < cost ∧ Cost e sig (Resolve.CallTickS w e sig) cost k a (fun t b =>
      Resolve.CallResult w e sig k a 0x123fe20 0x204b09 t b ∧
        ∃ z, ProcessPath.Post a i 0x123fe20 0x204b09 z ∧ Matches z (view b) ∧
          ProcessPath.DomainPost (view a) z ∧ LivePost (view a) z i) := by
  refine plan (s := 0x123fe20) (ret := 0x204b09) (k := k) handler inputs ks hm (mt.pc.trans c.pc)
    (by rw [mt.regs]; exact c.sp) ⟨by decide,by decide⟩ (c.fetch mt)
    (by rw [mt.regs]; exact c.proc) ?_ ?_ ?_ (c.outputs mt) (by decide)
  · rw [mt.regs,c.path]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,c.name]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,c.name,c.path]
    decide

theorem liveLookups (plan : LivePlan) (c : OldCall i rs m x) (mt : Matches x (view a))
    (word : memLoad m 0x123ff18 64 = 0x200cae) (rt : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (base : PlatformState) (handler : KernelHandler w e sig)
    (inputs : FamilyFiles.ResolveInputs w e i a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) :
    ∃ cost, Cost e sig (Resolve.CallTickS w e sig) cost k a (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
        LiveOutcome w e sig k a i rs m (view d)) := by
  obtain ⟨n,_,pre⟩ := oldLiveLookup (k := k) plan c mt handler inputs ks hm
  suffices ∃ r, Cost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
        LiveOutcome w e sig k a i rs m (view d)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply ProcessFiles.Ordinary.Cost.bindVariable pre
  rintro j b1 ⟨res,y1,post,same1,domain,_⟩
  have seg1 := FamilyFiles.resolveSegEnd base inputs.ready.world hm res
  have old1 := c.resolved mt word post.linked
  rcases Kernel.Proofs.RenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.OldResolved.next old1 with
      ⟨bad,_⟩ | ⟨ok,toNew⟩
  · have rejected := Kernel.Proofs.RenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.oldFailed
      old1 (post.signed.bad bad)
    refine ⟨2+7,CopyGuard.Caller.PlanCost.weaken
      (pathWalkS (k := j) base handler res.ready res.kernel res.memory same1 rejected) ?_⟩
    rintro t d ⟨_,last,_,z,out,rel⟩
    exact ⟨seg1.trans last,out.1.actual rel,y1,z,post,domain,old1,rel,.inl out⟩
  have walk2 := pathWalkS (k := j) base handler res.ready res.kernel res.memory same1 toNew
  suffices ∃ r, Cost e sig (Resolve.CallTickS w e sig) ((2+(6+1))+r) j b1 (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
        LiveOutcome w e sig k a i rs m (view d)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨(2+(6+1))+r,plan⟩
  apply ProcessFiles.Ordinary.Cost.bindVariable walk2
  rintro t b2 ⟨_,seg2,mem2,x2,call2,rel2⟩
  have fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) b1.cpu.external b2.cpu.external := by
    have back : Frame (fun p => Inputs p ∧ ¬ pathScratch p) b1.cpu.external y1.ram :=
      fun q hq => (same1.mem q hq.1).symm
    refine back.trans ?_
    refine (call2.frame.mono ?_).trans (rel2.mem.mono fun _ hp => hp.1)
    intro p hp hit
    apply hp.2
    left
    unfold Window at hit ⊢
    omega
  have linked : Resolve.Linked.CallResult w e sig k a 0x123fe20 0x204ae6 j b1 :=
    ⟨res.ready,res.kernel,res.kept,res.data,res.memory,⟨y1,post.linked,same1⟩,res.route⟩
  have inputs2 := inputs.after hm linked seg2 fr ⟨by decide,by decide⟩
    (by rw [mt.regs,c.path]; exact ⟨by decide,by decide⟩)
    (by rw [mt.regs,c.name]; exact ⟨by decide,by decide⟩) (c.outputs mt)
  obtain ⟨n2,_,pre2⟩ := newLiveLookup (k := t) plan call2 rel2 handler inputs2 seg2.kernel mem2
  suffices ∃ r, Cost e sig (Resolve.CallTickS w e sig) (n2+r) t b2 (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
        LiveOutcome w e sig k a i rs m (view d)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n2+r,plan⟩
  apply ProcessFiles.Ordinary.Cost.bindVariable pre2
  rintro u b3 ⟨res2,z,post2,same3,_,live⟩
  have seg3 := FamilyFiles.resolveSegEnd base inputs2.ready.world mem2 res2
  have both := NewCall.resolved old1 ok call2 rel2 post2.linked
  obtain ⟨r,route⟩ :=
    Kernel.Proofs.RenameReplay.Kernel.Proofs.LiveRename.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.route
      both rt uid post2.signed.bad
  refine ⟨r,CopyGuard.Caller.PlanCost.weaken
    (pathWalkS (k := u) base handler res2.ready res2.kernel res2.memory same3 route) ?_⟩
  rintro v d ⟨_,last,_,q,out,rel⟩
  exact ⟨((seg1.trans seg2).trans seg3).trans last,out.1.actual rel,y1,q,post,domain,old1,rel,
    .inr ⟨ok,b2,x2,z,call2,rel2,post2,live,both,out⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace

set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

copy_replay Kernel.Proofs.RenameParents [
  Kernel.Proofs.Direct.ProcessPath.Plan =>
    Kernel.Proofs.Direct.ProcessFiles.Regular.Holders.LivePlan,
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.Outcome =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.LiveOutcome,
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.lookups =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.liveLookups
] in
  Kernel.Proofs.Direct.ProcessFiles.renameRow
