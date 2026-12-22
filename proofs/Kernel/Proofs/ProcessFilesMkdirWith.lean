import Kernel.Proofs.ProcessFilesMkdirReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inoNlink inodeAddr_bounds)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b h : PlatformState} {j k l n : Nat} {ip : Addr} {x y : View}
  {m r t : Ram} {rs : Regs}

def OutcomeWith (Q : View → Prop) (i : Fin 16) (rs : Regs) (m : Ram) (u : View) : Prop :=
  ∃ x y z, MkdirCall i rs m x ∧ Matches x y ∧ Resolve.Signed.Post y 0x123fe00 0x204628 z ∧ Q z ∧
    MkdirResolved i rs m z ∧ Returned i rs m z u

theorem callPlanWith {Q : View → Prop} {i : Fin 16} (hc : MkdirCall i rs m x) (mt : Matches x (view a))
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (_ks : KernelState a) (hm : restricted w a.cpu.external)
    (plan : ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun t c =>
      Resolve.CallResult w e sig k a 0x123fe00 0x204628 t c ∧
      ∃ z, Resolve.Signed.Post (view a) 0x123fe00 0x204628 z ∧ Matches z (view c) ∧ Q z)) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ OutcomeWith Q i rs m (view c)) := by
  obtain ⟨n,pre⟩ := plan
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ OutcomeWith Q i rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable pre
  rintro j b ⟨res,y,post,same,value⟩
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res
  have resolved := hc.resolved mt word post.original
  obtain ⟨r,tail⟩ := follow (k := j) resolved post.bad post.noExists base handler (pathHighReady inputs.ready seg)
    res.kernel res.memory same
  exact ⟨r,tail.weaken fun out => ⟨seg.trans out.1,out.2.1,x,view a,y,hc,mt,post,value,resolved,out.2.2⟩⟩

theorem bodyWith {Q : View → Prop} {i : Fin 16} {n : Nat}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 12 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external)
    (resolve : ∀ {k : Nat} {a : PlatformState} {v : View},
      MkdirCall i (view h).regs (view h).ram v → Matches v (view a) →
      Span e sig (KernelChecked w e sig) l h k a →
      KernelHandler w e sig → FamilyFiles.ResolveInputs w e i a →
      KernelState a → restricted w a.cpu.external →
      ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun t c =>
        Resolve.CallResult w e sig k a 0x123fe00 0x204628 t c ∧
        ∃ z, Resolve.Signed.Post (view a) 0x123fe00 0x204628 z ∧ Matches z (view c) ∧ Q z)) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyTick w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame FilterBytes h.cpu.external c.cpu.external ∧
        OutcomeWith Q i (view h).regs (view h).ram (view c)) := by
  have pc : (view h).pc = 0x2045f0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirEnter (view h).regs (view h).flags
      (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (17+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame FilterBytes h.cpu.external c.cpu.external ∧
        OutcomeWith Q i (view h).regs (view h).ram (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨17+r,by omega,pathTypedS b rd.world hm plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := callPlanWith (Q := Q) (k := t) out rel entry.ret b handler inputs front.kernel mem
    (resolve out rel steps handler inputs front.kernel mem)
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result,outcome⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,result.filter,outcome⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
copy_replay Kernel.Proofs.FileReplay [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.allocFinishA =>
    Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.allocFinishBefore,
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
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.clearTrackS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed.clearBefore,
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
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed.bodyWith
