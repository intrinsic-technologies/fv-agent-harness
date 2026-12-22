import Kernel.Proofs.ProcessFilesRenameRoute
import Kernel.Proofs.ProcessFilesRenameReplay
import Kernel.Proofs.ProcessPathSemanticsDomain

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

copy_replay Kernel.Proofs.RenameReplay [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert,
  Kernel.Proofs.Registry.PC.Avoid.followOther =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.follow,
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Proof,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.fileLeaf =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.fileLeaf,
  Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.costCarry,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.bindVariable,
  Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.CopyTrackS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.FileCopy,
  Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyEntryS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.entryBefore,
  Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyBodyS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyBodyBefore,
  Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyFollowS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyFollowBefore,
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.here =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.here,
  Kernel.Proofs.Direct.Resume.PlanCost.bind =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.bind,
  Kernel.Proofs.Direct.Resume.PlanCost.map =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.map,
  Kernel.Proofs.Direct.Resume.PlanCost.mapState =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.mapState,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.recount =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.recount,
  Kernel.Proofs.Direct.Resume.PlanCost.history =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.history
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.oldFailed
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.route

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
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

def LookupResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a : PlatformState) (i : Fin 16) (ret : Addr) : Resume.Post := fun t c =>
  Resolve.CallResult w e sig k a 0x123fe20 ret t c ∧
    ∃ z, ProcessPath.Post a i 0x123fe20 ret z ∧ Matches z (view c)

theorem oldLookup (plan : ProcessPath.Plan) (c : OldCall i rs m x) (mt : Matches x (view a))
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, 0 < cost ∧ Cost e sig (Resolve.CallTickS w e sig) cost k a
      (LookupResult w e sig k a i 0x204ae6) := by
  refine plan (s := 0x123fe20) (ret := 0x204ae6) (k := k) handler inputs ks hm (mt.pc.trans c.pc)
    (by rw [mt.regs]; exact c.sp) ⟨by decide,by decide⟩ (c.fetch mt)
    (by rw [mt.regs]; exact c.proc) ?_ ?_ ?_ (c.outputs mt) (by decide)
  · rw [mt.regs,c.path]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,c.name]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,c.name,c.path]
    decide

structure Second (a : PlatformState) (i : Fin 16) (z : View) : Prop
    extends ProcessPath.Post a i 0x123fe20 0x204b09 z where
  scan : ProcessPath.DomainPlan → ProcessPath.DomainPost (view a) z

theorem newLookup (plan : ProcessPath.Plan) (c : NewCall i rs m x) (mt : Matches x (view a))
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, 0 < cost ∧ Cost e sig (Resolve.CallTickS w e sig) cost k a (fun t b =>
      Resolve.CallResult w e sig k a 0x123fe20 0x204b09 t b ∧
        ∃ z, Second a i z ∧ Matches z (view b)) := by
  have sp : (view a).regs[4] = 0x123fe20 + 184 := by rw [mt.regs]; exact c.sp
  have stack : Resolve.Stack 0x123fe20 := ⟨by decide,by decide⟩
  have caller : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i := by
    rw [mt.regs]; exact c.proc
  have buf : Resolve.Buffer (view a).regs[2] := by
    rw [mt.regs,c.path]; exact ⟨by decide,by decide⟩
  have name : Resolve.NameBuf (view a).regs[9] := by
    rw [mt.regs,c.name]; exact ⟨by decide,by decide⟩
  have sep : Separate (view a).regs[2] 256 (view a).regs[9] 61 := by
    rw [mt.regs,c.name,c.path]; decide
  by_cases strong : ProcessPath.DomainPlan
  · obtain ⟨cost,pos,walk⟩ := strong (s := 0x123fe20) (ret := 0x204b09) (k := k)
      handler inputs ks hm (mt.pc.trans c.pc) sp stack (c.fetch mt) caller buf name sep
      (c.outputs mt) (by decide)
    refine ⟨cost,pos,CopyGuard.Caller.PlanCost.weaken walk ?_⟩
    rintro _ _ ⟨res,z,post,same,domain⟩
    exact ⟨res,z,⟨post,fun _ => domain⟩,same⟩
  obtain ⟨cost,pos,walk⟩ := plan (s := 0x123fe20) (ret := 0x204b09) (k := k)
    handler inputs ks hm (mt.pc.trans c.pc) sp stack (c.fetch mt) caller buf name sep
    (c.outputs mt) (by decide)
  refine ⟨cost,pos,CopyGuard.Caller.PlanCost.weaken walk ?_⟩
  rintro _ _ ⟨res,z,post,same⟩
  exact ⟨res,z,⟨post,fun dp => (strong dp).elim⟩,same⟩

def Outcome (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a : PlatformState) (i : Fin 16) (rs : Regs) (m : Ram) (d : View) : Prop :=
  ∃ y q, ProcessPath.Post a i 0x123fe20 0x204ae6 y ∧ OldResolved i rs m y ∧ Matches q d ∧
    (Returned rs m y.ram (fun _ => False) q ∨
     (y.regs[0] = 0 ∧ ∃ j b₁ t b₂ x₂ z,
      Resolve.CallResult w e sig k a 0x123fe20 0x204ae6 j b₁ ∧ Matches y (view b₁) ∧
      Span e sig (KernelChecked w e sig) j b₁ t b₂ ∧ NewCall i rs y.ram x₂ ∧
      Matches x₂ (view b₂) ∧ Second b₂ i z ∧
      Resolved i rs m z ∧ Returned rs m z.ram (fun r => z.regs[0] = 0 ∧ Accepted i z.ram r) q))

theorem lookups (plan : ProcessPath.Plan) (c : OldCall i rs m x) (mt : Matches x (view a))
    (word : memLoad m 0x123ff18 64 = 0x200cae) (rt : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (base : PlatformState) (handler : KernelHandler w e sig)
    (inputs : FamilyFiles.ResolveInputs w e i a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) :
    ∃ cost, Cost e sig (Resolve.CallTickS w e sig) cost k a (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
        Outcome w e sig k a i rs m (view d)) := by
  obtain ⟨n,_,pre⟩ := oldLookup (k := k) plan c mt handler inputs ks hm
  suffices ∃ r, Cost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
        Outcome w e sig k a i rs m (view d)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply ProcessFiles.Ordinary.Cost.bindVariable pre
  rintro j b1 ⟨res,y1,post,same1⟩
  have seg1 := FamilyFiles.resolveSegEnd base inputs.ready.world hm res
  have old1 := c.resolved mt word post.linked
  rcases Kernel.Proofs.RenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.OldResolved.next old1 with
      ⟨bad,_⟩ | ⟨ok,toNew⟩
  · have rejected := Kernel.Proofs.RenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.oldFailed
      old1 (post.signed.bad bad)
    refine ⟨2+7,CopyGuard.Caller.PlanCost.weaken
      (pathWalkS (k := j) base handler res.ready res.kernel res.memory same1 rejected) ?_⟩
    rintro t d ⟨_,last,_,z,out,rel⟩
    exact ⟨seg1.trans last,out.1.actual rel,y1,z,post,old1,rel,.inl out⟩
  have walk2 := pathWalkS (k := j) base handler res.ready res.kernel res.memory same1 toNew
  suffices ∃ r, Cost e sig (Resolve.CallTickS w e sig) ((2+(6+1))+r) j b1 (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
        Outcome w e sig k a i rs m (view d)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨(2+(6+1))+r,plan⟩
  apply ProcessFiles.Ordinary.Cost.bindVariable walk2
  rintro t b2 ⟨steps2,seg2,mem2,x2,call2,rel2⟩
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
  obtain ⟨n2,_,pre2⟩ := newLookup (k := t) plan call2 rel2 handler inputs2 seg2.kernel mem2
  suffices ∃ r, Cost e sig (Resolve.CallTickS w e sig) (n2+r) t b2 (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
        Outcome w e sig k a i rs m (view d)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n2+r,plan⟩
  apply ProcessFiles.Ordinary.Cost.bindVariable pre2
  rintro u b3 ⟨res2,z,post2,same3⟩
  have seg3 := FamilyFiles.resolveSegEnd base inputs2.ready.world mem2 res2
  have both := NewCall.resolved old1 ok call2 rel2 post2.linked
  obtain ⟨r,route⟩ :=
    Kernel.Proofs.RenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace.route both rt uid post2.signed.bad
  refine ⟨r,CopyGuard.Caller.PlanCost.weaken
    (pathWalkS (k := u) base handler res2.ready res2.kernel res2.memory same3 route) ?_⟩
  rintro v d ⟨_,last,_,q,out,rel⟩
  exact ⟨((seg1.trans seg2).trans seg3).trans last,out.1.actual rel,y1,q,post,old1,rel,
    .inr ⟨ok,j,b1,t,b2,x2,z,res,same1,steps2,call2,rel2,post2,both,out⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
