import Kernel.Proofs.ProcessOutChmodCert
import Kernel.Proofs.VisitChmodBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (HistKept SegEnd EndAt Replied RepliedW FreshKeepW)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {Q : View → Prop}

namespace Chmod

theorem update {o : StepObs} (hit : Step w e sig k a c o) :
    Update a.cpu.external c.cpu.external := by
  rcases hit with normal | walk
  · exact preserves normal.1.frame
  exact Update.of_agree (MetaAgree.of_agreeOn (reads := ramfsInvSupport)
    (FsRun.metadata_agreement walk.2) (by simp [ramfsInvSupport]))

theorem span (path : Span e sig (Step w e sig) l h t c) : Update h.cpu.external c.cpu.external :=
  path.fold (fun _ d => Update h.cpu.external d.cpu.external)
    ⟨fun _ _ _ _ _ => rfl,id⟩ fun _ _ _ _ old _ hit => old.trans (update hit)

theorem follow (base : PlatformState) (handler : SlotModel.KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a)
    (proof : Code n (view a) Q) :
    Resume.PlanCost e sig (Step w e sig) n k a (fun l c =>
      Span e sig (SlotModel.KernelChecked w e sig) k a l c ∧ SegEnd w e sig base k a l c ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  have cert : Registry.PC.Avoid.Cert Keep n (view a) Q :=
    SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
      ⟨⟨site.original,site.mxcsr⟩,site.skip⟩) proof
  have path := Registry.PC.Avoid.follow (i := k) input handler rd kc cert (.refl _)
  refine (path.history.map (Q := Step w e sig) fun _ _ _ _ _ hit => .inl hit).weaken ?_
  rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig) fun _ _ _ _ _ hit =>
    ⟨hit.1.mono (fun _ hp => .inl hp),hit.2⟩
  exact ⟨hist.map fun _ _ _ _ _ hit => hit.1.kernel,
    SegEnd.ofHistory hist rd post seg keep data,result⟩

theorem lookup (resolve : ResolvePrefix) (handler : SlotModel.KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : ChmodCall (view h).regs (view h).ram (view c))
    (inputs : ResolveInputs w e i c) (kc : SlotModel.KernelState c)
    (hm : restricted w c.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Step w e sig) cost t c
      (SlotModel.FsRun.Resolve.CallResult w e sig t c 0x123fe30 0x204342) := by
  have buf : SlotModel.FsRun.Resolve.Buffer (view c).regs[2] := by
    rw [out.buf]
    exact ⟨by decide,by decide⟩
  have name : SlotModel.FsRun.Resolve.NameBuf (view c).regs[9] := by
    rw [out.name]
    exact ⟨by decide,by decide⟩
  have sep : Separate (view c).regs[2] 256 (view c).regs[9] 61 := by
    rw [out.name,out.buf]
    decide
  obtain ⟨p,_,plan⟩ := resolve (k := t) (s := 0x123fe30) (ret := 0x204342) handler
    inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩ out.fetch (out.proc.trans entry.proc)
    buf inputs.layout inputs.tree inputs.back inputs.slot name sep out.outputs (by decide)
    inputs.cwd inputs.parents
  exact ⟨p,(plan.map (Q := Step w e sig) fun _ _ _ _ _ hit => .inr hit).weaken
    fun hit => hit.original⟩

theorem body (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 10 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (hm : restricted w h.cpu.external) :
    ∃ m, Resume.PlanCost e sig (Step w e sig) (14+m) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) := by
  have pc : (view h).pc = 0x204310 := mt.pc.trans hd.pc
  have handler : SlotModel.KernelHandler w e sig := SlotModel.kernelHandler call.env
  have front := follow (k := l) b handler rd kc (Direct.LoaderBoundary.AvoidCert.atPc pc
    (enter (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  apply RunGuardCold.Cost.bindVariable front
  rintro t c ⟨steps,first,z,inv,rel⟩
  have out := inv.transfer rel
  have inputs := resolveInputs src call pre ent hist fresh hd mt entry steps out.frame first.ready
  have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨p,run⟩ := lookup (t := t) resolve handler entry out inputs first.kernel hc
  suffices ∃ m, Resume.PlanCost e sig (Step w e sig) (p+m) t c (fun t' d =>
      EndAt w e sig b l h t' d ∧ (view d).regs[0] ≠ KernelObjects.Dispatch.kBlock) by
    obtain ⟨m,path⟩ := this
    exact ⟨p+m,path⟩
  apply RunGuardCold.Cost.bindVariable run
  intro u d result
  have second := resolveSegEnd b rd.world hc result
  obtain ⟨v,post,matchR⟩ := result.result
  have ready := out.resolved entry.ret post matchR
  have records := scratchRecords ready.frame
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => hp.input)
  have tabs : Frame FsRun.TableBytes a.cpu.external d.cpu.external :=
    ((RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp =>
      ⟨hp.records.input,SlotModel.FsRecovery.SysClose.tables_outside hp i⟩).trans
      (records.mono fun _ hp => hp.records)
  have tables := rt.fields tabs fun p lo hi _ =>
    result.ready.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have uid : memLoad (view d).ram (ProcessRun.fieldAddr i 700) 32 ≠ 0 := by
    have role : Inside FsRun.Records (ProcessRun.fieldAddr i 700) 4 := by
      unfold Inside
      rw [ProcessRun.field_nat i (by decide)]
      exact ⟨by omega,by omega,fun _ _ _ => by unfold FsRun.Records; omega⟩
    rw [records.load (n := 32) role]
    exact entry.uid
  obtain ⟨r,proof⟩ := finish tables.boot uid ready entry.proc
  refine ⟨r,(follow (k := u) b handler result.ready result.kernel proof).weaken ?_⟩
  rintro t' f ⟨_,last,z',done,matchF⟩
  have facts := ChmodDone.atReturn (w := w) (x := view h) ready entry.uid done matchF
    last.ready.present
  exact ⟨facts.endAt ((first.trans second).trans last),facts.value⟩

theorem wide (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip) (rp : Replied w e sig b j i ip t c) :
    RepliedW w e sig b j i ip t c := by
  obtain ⟨k,u,pre,ent,path,desc,frame,kp,dk,same,mx,words⟩ := rp.route
  have keep := frame.mono (Q := FreshKeepW i) fun _ hp => hp.1
  exact ⟨⟨k,u,pre,ent,path.map (fun _ _ _ _ _ hit => .inl hit),desc,keep,kp,dk,mx,words⟩,
    rp.reply,rp.top,rp.state,rp.ready,rp.kernel,rp.memory,rp.prior,rp.tables,rp.io,rp.dma,
    RunGuardCold.Fresh.channelsOf src call pre ent path keep same,
    RunGuardCold.Fresh.fixedOf src call pre ent path same⟩

theorem permitted (resolve : ResolvePrefix) : Permitted := by
  intro w e sig b j i n ip l h physical call arrived cap
  obtain ⟨k,a,pre,ent,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have allowed := allowedEntry physical.src ent fresh hd mt cap
  obtain ⟨m,run⟩ := body resolve physical.src call pre ent hist fresh hd mt allowed rd kc hm
  refine ⟨m,run.weaken ?_⟩
  rintro _ _ ⟨en,nb⟩
  have rp := RunGuardCold.Fresh.finishAt physical.src call pre ent hist rd kp dk fresh hd mt en
  exact ⟨wide physical.src call rp,nb⟩

end Chmod

theorem chmodRow (enter : Enter) (deny : Deny) (reply : WideReply)
    (resolve : ResolvePrefix) : ChmodRow := by
  intro w e sig b j i n ip t physical call num cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 10 at num
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact deny physical call (by rw [num]; unfold CheckedNumber; decide) cap lt
  rcases enter physical call num (by decide) lt with early | ⟨l,lo,hi,keep,arrived⟩
  · exact .inl early
  obtain ⟨m,run⟩ := Chmod.permitted resolve physical call arrived cap
  rcases run.history.toPrefix t (Nat.le_of_lt hi) with
    ⟨u,c,steps,ut,_,elapsed,rp,nb⟩ | ⟨c,steps⟩
  · have actual := (steps.traced rfl (cov.mono (Nat.le_of_lt hi))).2.1
    have frame := Update.trans keep (Chmod.span steps)
    subst c
    exact reply physical call rp nb (by omega) ut frame
  · have actual := (steps.traced rfl (cov.mono (Nat.le_of_lt hi))).2.1
    subst c
    exact .inl (Update.trans keep (Chmod.span steps))

end Kernel.Proofs.Direct.ProcessOutside
