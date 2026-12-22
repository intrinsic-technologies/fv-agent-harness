import Kernel.Proofs.ProcessFileRegularLiveEditRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

variable {q : Kind} {P : Ram → Prop} {m : Ram} {rs : Regs}
variable (read : ∀ {r t}, Frame Direct.FsRun.Records r t → P r → P t)
  (edit : EditFor q P)

include read edit in
private theorem Resolved.followEdit (h : Resolved q i rs m x)
    (prior : P x.ram)
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0) (base : PlatformState)
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) (mt : Matches x (view a)) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResult rs m (view c) ∧ P c.cpu.external) := by
  rcases h.pathsWithKind (P := P) old uid prior with ⟨n,fail⟩ | ⟨n,j,lo,hi,kind,selected⟩
  · refine ⟨n,(pathWalkS (k := k) base handler rd ks hm mt fail).weaken ?_⟩
    rintro t b ⟨_,seg,_,y,⟨result,kept⟩,rel⟩
    exact ⟨seg,result.actual rel,read (rel.mem.mono fun _ hp => hp.input) kept⟩
  have path := pathWalkS (k := k) base handler rd ks hm mt selected
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResult rs m (view c) ∧ P c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro t b ⟨_,seg,mem,y,⟨pc,sel⟩,rel⟩
  obtain ⟨cost,cert⟩ := edit sel pc lo hi kind (h.effect.tables old) h.exit prior
  refine ⟨cost,(pathWalkS (k := t) base handler seg.ready seg.kernel mem rel cert).weaken ?_⟩
  rintro l c ⟨_,last,_,z,⟨out,kept⟩,same⟩
  exact ⟨seg.trans last,(out.actual same).before h.effect,
    read (same.mem.mono fun _ hp => hp.input) kept⟩

include read edit in
private theorem Call.planEdit (h : Call q i rs m x) (prior : P m) (mt : Matches x (view a))
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResult rs m (view c) ∧ P c.cpu.external) := by
  obtain ⟨n,_,pre⟩ := h.resolveS (k := k) mt handler inputs ks hm
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResult rs m (view c) ∧ P c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable pre
  intro j b res
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res.original
  obtain ⟨y,post,same⟩ := res.result
  have resolved := h.resolved mt word post
  have fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m y.ram := by
    refine (h.frame.mono ?_).trans ((mt.mem.mono fun _ h => h.1).trans (post.frame.mono ?_))
    · intro p hp
      have outside := hp.2
      unfold pathScratch Window at outside
      unfold Window
      omega
    · intro p hp
      have outside := hp.2
      unfold pathScratch Window at outside
      unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
      rw [mt.regs,h.path,h.name,h.dir,h.ino]
      unfold Window
      simp only [BitVec.reduceToNat]
      omega
  have keep : P y.ram := by
    refine read (fr.mono ?_) prior
    intro p hp
    refine ⟨hp.input,?_⟩
    unfold pathScratch Window
    unfold Direct.FsRun.Records at hp
    omega
  obtain ⟨r,tail⟩ := resolved.followEdit read edit (k := j) keep old uid base handler res.ready
    res.kernel res.memory same
  exact ⟨r,tail.weaken fun out => ⟨seg.trans out.1,out.2⟩⟩

include read edit in
theorem bodyWithEdit (prior : P h.cpu.external)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y q.number 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyTick w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        P c.cpu.external) := by
  have pc : (view h).pc = q.pc 0 := mt.pc.trans (hd.pc.trans (by cases q <;> rfl))
  have handler : KernelHandler w e sig := kernelHandler call.env
  have old := entryTables src ent fresh hd mt rd
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (enter q (view h).flags entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (12+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        P c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨12+r,by omega,pathTypedS b rd.world hm plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := out.planEdit read edit (k := t) prior rel old entry.uid entry.ret b handler inputs
    front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result,kept⟩
  exact ⟨result.endAt (front.trans rest),result.value,kept⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry Answer)
open SlotModel.SysSeek (ReadByte)
open SlotModel.FsRun.Paths.Remove (Kind EditFor bodyWithEdit)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open RunGuardCold.Fresh (finishAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem callWithEdit {q : Kind} {P : Ram → Prop} (read : Framed P) (reply : ReplyFrame P)
    (edit : EditFor q P)
    (schedule : AfterAnswer P) : CallRow P (fun nr => nr = q.number) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · refine readReply reply schedule ent call cov next old
      (m := 201) (r := 0xfffffffffffffff3) (by decide) ?_
    intro k a src
    cases q with
    | rmdir => exact SlotModel.FsRun.VisitMkdir.Framed.rmdirDenied src.origin (BitVec.eq_of_toNat_eq nr) cap
    | unlink => exact SlotModel.FsRun.VisitMkdir.Framed.unlinkDenied src.origin (BitVec.eq_of_toNat_eq nr) cap
  obtain ⟨u,h,front,le,arr⟩ := KeyHandoff.before_user (arrival ent call nr (by cases q <;> decide))
    rfl call.covered (fun tick => tick.2.1) next.order next.user
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arr
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  have held := reply before old
  obtain ⟨cost,pos,plan⟩ := bodyWithEdit read edit held ent.src call pre src hist fresh hd mt
    (allowedEntry ent.src src fresh hd mt cap) rd kc hm
  obtain ⟨cover,actual,_⟩ := front.traced rfl call.covered
  obtain ⟨t,c,bound,hi,_,atT,done,nb,kept⟩ :=
    ProcessSwitch.byUser plan (fun tick => tick.2.strong.1.1.1.kernel) actual cover le next.user
  have start := front.fold (fun t _ => j+1 ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  subst c
  exact scalar reply schedule ent call cov next hi
    (finishAt ent.src call pre src hist rd kp dk fresh hd mt done) nb (by omega) kept

end Kernel.Proofs.Direct.ProcessFiles.Regular
