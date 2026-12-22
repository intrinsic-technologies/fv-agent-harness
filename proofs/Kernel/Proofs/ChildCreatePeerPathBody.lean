import Kernel.Proofs.ChildCreatePeerFstat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir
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

theorem childMkdir {i : Fin 16} {n : Nat}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 12 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyTick w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame Registry.fileBytes h.cpu.external c.cpu.external) := by
  have pc : (view h).pc = 0x2045f0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirEnter (view h).regs (view h).flags
      (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (17+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame Registry.fileBytes h.cpu.external c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨17+r,by omega,pathTypedS b rd.world hm plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := callPlanF (k := t) out rel entry.ret b handler inputs front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,result.result.effect.files⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir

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

theorem childRemove (q : Kind)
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
        Frame Registry.fileBytes h.cpu.external c.cpu.external) := by
  have pc : (view h).pc = q.pc 0 := mt.pc.trans (hd.pc.trans (by cases q <;> rfl))
  have handler : KernelHandler w e sig := kernelHandler call.env
  have old := entryTables src ent fresh hd mt rd
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (enter q (view h).flags entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (12+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame Registry.fileBytes h.cpu.external c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨12+r,by omega,pathTypedS b rd.world hm plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := out.planF (k := t) rel old entry.uid entry.ret b handler inputs
    front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,result.result.effect.files⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt SegEnd)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
open Paths (PathEffectF PathResultF BodyTick pathWalkS pathTypedS pathScratch callerUid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {m : Ram} {rs : Regs}

theorem childRename
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 15 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyTick w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame Registry.fileBytes (view h).ram (view c).ram) := by
  have pc : (view h).pc = 0x204ab0 := mt.pc.trans (hd.pc.trans rfl)
  have handler : KernelHandler w e sig := kernelHandler call.env
  have old := Paths.Remove.entryTables src ent fresh hd mt rd
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (renameEnter (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) ((2+(6+(7+1)))+r) l h
      (fun t c => EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame Registry.fileBytes (view h).ram (view c).ram) by
    obtain ⟨r,plan⟩ := this
    exact ⟨(2+(6+(7+1)))+r,by omega,pathTypedS b rd.world hm plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := out.plan (k := t) rel entry.ret old entry.uid b handler inputs
    front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,result.result.effect.files⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename

namespace Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (AllowedEntry ChmodCall ResolveInputs
  ChmodResolved ChmodDone chmodUpdate chmodPosition Scratch)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip : Addr} {x y z : View}
    {Q : View → Prop} {Rz : Check} {m : Ram} {cv : View}

omit [Kernel.Proofs.NetworkConfig] in
private theorem childOutside {p : Addr} (hp : Registry.fileBytes p) : Inputs p ∧ ¬ Scratch p := by
  have recd := Direct.FsRun.records_of_files hp
  refine ⟨recd.input,?_⟩
  have := recd.2
  rintro (hs | hs) <;> unfold Window at hs <;> omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem ChmodDone.childFiles (pre : ChmodResolved x.regs x.ram y)
    (done : ChmodDone x.regs y.ram i z) (mt : Matches z cv) :
    Frame Registry.fileBytes x.ram cv.ram := by
  obtain ⟨r,_,t,out,write⟩ := done
  have post : Frame Inputs t cv.ram := out.ram ▸ mt.mem
  have first : Frame Registry.fileBytes x.ram y.ram :=
    pre.frame.mono fun _ hp => childOutside hp
  have mid : Frame Registry.fileBytes y.ram t := by
    rcases write with rfl | ⟨n,hn,_,rfl⟩
    · exact .refl _
    · exact FamilyFiles.chmodFiles _ hn _
  exact first.trans (mid.trans (post.mono fun _ hp => (childOutside hp).1))

private theorem childChmodBody
    (resolver : ∀ {t c}, ChmodCall (view h).regs (view h).ram (view c) →
      ResolveInputs w e i c → SlotModel.KernelState c → restricted w c.cpu.external →
      ∃ p, Resume.PlanCost e sig Rz p t c (Resolve.CallResult w e sig t c 0x123fe30 0x204342))
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Kernel.Proofs.Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 10 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyStep w e sig Rz) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame Registry.fileBytes h.cpu.external c.cpu.external) := by
  have pc : (view h).pc = 0x204310 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have front := followLeafV (k := l) b handler rd kc (AvoidCert.atPc pc
    (FamilyFiles.Framed.chmodCall (view h).regs (view h).flags (view h).ram i
      entry.proc entry.sp entry.cap))
  suffices ∃ m, Resume.PlanCost e sig (BodyStep w e sig Rz) (14+m) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame Registry.fileBytes h.cpu.external c.cpu.external) by
    obtain ⟨m,path⟩ := this
    exact ⟨14+m,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable
    (front.map (Q := BodyStep w e sig Rz) fun _ _ _ _ _ hit => .inl hit)
  rintro t c ⟨steps,first,z,inv,rel⟩
  have out := inv.transfer rel
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    out.frame first.ready
  have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨p,resolve⟩ := resolver (t := t) out inputs first.kernel hc
  suffices ∃ m, Resume.PlanCost e sig (BodyStep w e sig Rz) (p+m) t c (fun t' d =>
      EndAt w e sig b l h t' d ∧ (view d).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame Registry.fileBytes h.cpu.external d.cpu.external) by
    obtain ⟨m,path⟩ := this
    exact ⟨p+m,path⟩
  apply RunGuardCold.Cost.bindVariable
    (resolve.map (Q := BodyStep w e sig Rz) fun _ _ _ _ _ hit => .inr hit)
  intro u d result
  have second := FamilyFiles.resolveSegEnd b rd.world hc result
  obtain ⟨v,post,matchR⟩ := result.result
  have ready := out.resolved entry.ret post matchR
  obtain ⟨n,proof⟩ := FamilyFiles.Framed.ChmodResolved.finish ready entry.proc
  refine ⟨n,((followLeafV (k := u) b handler result.ready result.kernel proof).map
    (Q := BodyStep w e sig Rz) fun _ _ _ _ _ hit => .inl hit).weaken ?_⟩
  rintro t' f ⟨_,last,z',done,matchF⟩
  have facts := FamilyFiles.ChmodDone.atReturn (w := w) (x := view h) ready entry.uid done matchF
    last.ready.present
  exact ⟨facts.endAt ((first.trans second).trans last),facts.value,ChmodDone.childFiles ready done matchF⟩

theorem childChmod
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Kernel.Proofs.Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y)
    (hd : SysTransition.Handler y (10 : Addr).toNat 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (RowStep w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Frame Registry.fileBytes h.cpu.external c.cpu.external) := by
  obtain ⟨cost,pos,plan⟩ := childChmodBody (b := b) (Rz := Paths.BodyTick w e sig b)
    (fun {t c} out inputs kc' hc => by
      obtain ⟨p,_,run⟩ := ChmodCall.resolveS (t := t) (kernelHandler call.env) entry out
        inputs kc' hc
      exact ⟨p,Paths.pathTypedS b rd.world hc run⟩)
    src call pre ent hist fresh hd mt entry rd kc hm
  exact ⟨cost,pos,plan.map fun _ _ _ _ _ hit => ⟨rd.world,hit⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
