import Kernel.Proofs.ProcessOutRenameBytesPlan
import Kernel.Proofs.ProcessOutRenameRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
open SlotModel SlotModel.FsRun SlotModel.FsRun.Rename
open SlotModel.FsRun.Paths (PathResultF pathScratch callerUid)
namespace RenameBytes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {m : Ram} {rs : Regs}

theorem plan (resolve : ResolvePrefix) (put : InodePutIntact) (c : OldCall i rs m x) (mt : Matches x (view a))
    (word : memLoad m 0x123ff18 64 = 0x200cae) (rt : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (base : PlatformState) (handler : KernelHandler w e sig)
    (inputs : FamilyFiles.ResolveInputs w e i a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig Priv cost k a (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
      Frames e sig (present d.cpu.external) k a l d) := by
  obtain ⟨n,_,pre⟩ := RenameRun.oldResolve (k := k) resolve c mt handler inputs ks hm
  suffices ∃ r, Resume.PlanCost e sig Priv (n+r) k a (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
      Frames e sig (present d.cpu.external) k a l d) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable (pre.history.map (Q := Priv) fun _ _ _ _ _ hit => ResolveTick.priv hit)
  rintro j b1 ⟨path1,_,res⟩
  have kept1 := resolveFrames inputs.ready.world path1
  have seg1 := FamilyFiles.resolveSegEnd base inputs.ready.world hm res.original
  obtain ⟨y1,post,same1⟩ := res.result
  have old1 := c.resolved mt word post
  rcases Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.OldResolved.next old1 with ⟨_,fail⟩ | ⟨ok,toNew⟩
  · refine ⟨2+7,(quiet (k := j) base handler res.ready res.kernel res.memory same1 fail).weaken ?_⟩
    rintro t d ⟨_,last,_,kept,z,out,rel⟩
    exact ⟨seg1.trans last,out.actual rel,fun u _ => (kept1.join kept) u trivial⟩
  have walk2 := quiet (k := j) base handler res.ready res.kernel res.memory same1 toNew
  suffices ∃ r, Resume.PlanCost e sig Priv ((2+(6+1))+r) j b1 (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
      Frames e sig (present d.cpu.external) k a l d) by
    obtain ⟨r,plan⟩ := this
    exact ⟨(2+(6+1))+r,plan⟩
  apply RunGuardCold.Cost.bindVariable walk2
  rintro t b2 ⟨_,seg2,mem2,kept2,x2,call2,rel2⟩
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
  have inputs2 := inputs.after hm res seg2 fr ⟨by decide,by decide⟩
    (by rw [mt.regs,c.path]; exact ⟨by decide,by decide⟩)
    (by rw [mt.regs,c.name]; exact ⟨by decide,by decide⟩) (c.outputs mt)
  obtain ⟨n2,_,pre2⟩ := RenameRun.newResolve (k := t) resolve call2 rel2 handler inputs2 seg2.kernel mem2
  suffices ∃ r, Resume.PlanCost e sig Priv (n2+r) t b2 (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
      Frames e sig (present d.cpu.external) k a l d) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n2+r,plan⟩
  apply RunGuardCold.Cost.bindVariable (pre2.history.map (Q := Priv) fun _ _ _ _ _ hit => ResolveTick.priv hit)
  rintro u b3 ⟨path3,_,res2⟩
  have kept3 := resolveFrames inputs.ready.world path3
  have seg3 := FamilyFiles.resolveSegEnd base inputs2.ready.world mem2 res2.original
  obtain ⟨z,post2,same3⟩ := res2.result
  have both := NewCall.resolved old1 ok call2 rel2 post2
  obtain ⟨r,route⟩ := RenameChecks.untilStore both rt uid
  have initial := quiet (k := u) base handler res2.ready res2.kernel res2.memory
    same3 route
  suffices ∃ q, Resume.PlanCost e sig Priv (r+q) u b3 (fun l d =>
      SegEnd w e sig base k a l d ∧ PathResultF rs m (view d) ∧
      Frames e sig (present d.cpu.external) k a l d) by
    obtain ⟨q,proof⟩ := this
    exact ⟨r+q,proof⟩
  apply RunGuardCold.Cost.bindVariable initial
  rintro v d ⟨_,front,mem,kept4,q,stop,rel⟩
  obtain ⟨length,sel,code⟩ := suffix put stop
  refine ⟨length,(follow (k := v) base handler front.ready front.kernel mem rel code).weaken ?_⟩
  rintro _ _ ⟨_,last,_,kept5,_,out,matchOut⟩
  exact ⟨(((seg1.trans seg2).trans seg3).trans front).trans last,out.1.actual matchOut,
    (((kept1.join kept2).join kept3).join kept4).join (actual out matchOut kept5)⟩

theorem body (resolve : ResolvePrefix) (put : InodePutIntact)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 15 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Priv cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frames e sig (present c.cpu.external) l h t c) := by
  have pc : (view h).pc = 0x204ab0 := mt.pc.trans (hd.pc.trans rfl)
  have handler : KernelHandler w e sig := kernelHandler call.env
  have old := Paths.Remove.entryTables src ent fresh hd mt rd
  have first := quiet (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.renameEnter
      (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig Priv ((2+(6+(7+1)))+r) l h
      (fun t c => EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frames e sig (present c.cpu.external) l h t c) by
    obtain ⟨r,plan⟩ := this
    exact ⟨(2+(6+(7+1)))+r,by omega,plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,firstFrames,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := plan (k := t) resolve put out rel entry.ret old entry.uid b handler inputs
    front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result,lastFrames⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,
    firstFrames.join lastFrames⟩

end RenameBytes

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem Rename.permitted (resolve : ResolvePrefix) (put : InodePutIntact) : Rename.Permitted := by
  intro w e sig b j i n ip l h physical call arrived cap
  obtain ⟨k,a,pre,ent,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have allowed := FamilyFiles.allowedEntry physical.src ent fresh hd mt cap
  obtain ⟨cost,positive,run⟩ := RenameBytes.body resolve put physical.src call pre ent hist
    fresh hd mt allowed rd kc hm
  refine ⟨cost,positive,run.weaken ?_⟩
  rintro t c ⟨en,nb,frames⟩
  have rp := RunGuardCold.Fresh.finishAt physical.src call pre ent hist rd kp dk fresh hd mt en
  refine ⟨RenameRun.wide physical.src call rp,nb,?_⟩
  intro u pos
  apply frames u
  intro zero
  rw [ProcessFiles.size_read,zero] at pos
  exact (by decide : ¬ 0 < (0#64).toNat) pos

end Kernel.Proofs.Direct.ProcessOutside
