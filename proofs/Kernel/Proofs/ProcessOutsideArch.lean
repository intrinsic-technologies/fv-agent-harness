import Kernel.Proofs.ProcessOutsideArchRoute
import Kernel.Proofs.SlotArchQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall PidStep)
open RunGuardCold.SysArch
open Assembly.Slice (CheckedTick UserResources)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

namespace Arch
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k n : Nat} {ip : Addr} {o : StepObs}

abbrev Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  WithMetadata (ArchStep w e sig)

theorem base (hit : NetRun.Audited (Schedule.BaseStep w e sig) k a c o) :
    Tick w e sig k a c o := by
  obtain ⟨hw,stable⟩ := baseStable hit.logged.1
  exact ⟨.inr hit.logged,stable.mono fun p hp => Direct.Inputs.stable hw
    (Save.Words.input p (.inr hp))⟩

theorem file (hw : valid w) (hit : Tick w e sig k a c o) : FileTick k a c o := by
  rcases hit with ⟨(pid | write),fr⟩
  · exact fileTickOfPid hw pid fr
  have stable := (baseStable write.1).2
  exact ⟨write.1.1.1.toStartCheck.priv.1,
    stable.mono fun _ hp => Direct.Inputs.stable hw (FsRun.Records.input (FsRun.TableBytes.records hp)),
    stable.mono fun _ hp => SlotModel.ProcessRun.ExecPre.pool_stable hw hp⟩

theorem driver (hit : WithMetadata (SlotModel.SysTransition.Driver.Framed.Step w e sig) k a c o) :
    Tick w e sig k a c o :=
  ⟨.inl (.inr hit.1.1.1.1),hit.2⟩

theorem accepted (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 21) (good : SlotModel.SysArch.Good (traceWith e sig b) j) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Tick w e sig) cost (j+1)
      (traceWith e sig b (j+1)) (AtAnswer w e sig b j i ip) := by
  obtain ⟨c0,_,first⟩ := h.entryDriverChecked
  refine ⟨c0+(204+(1+18)),by omega,?_⟩
  apply (first.history.map (Q := Tick w e sig) fun _ _ _ _ _ hit =>
    ⟨.inl (.inl hit.1.1),(SlotModel.SysTransition.Driver.Framed.entryFrame hit).mono
      fun p hp => Save.Words.input p (.inr hp)⟩).bind
  rintro k a ⟨pre0,_,src⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  have plan := Save.follow (k := k) (sig := sig) h.env src.selected
    (acceptedToBase src.origin nr good) (.refl _)
  apply (plan.history.map (Q := Tick w e sig) fun _ _ _ _ _ hit => driver hit).bind
  rintro t d ⟨path0,hi,sel,keep,data,z,out,mt⟩
  have path := SlotModel.SysTransition.Driver.Framed.Step.path
    (path0.map fun _ _ _ _ _ hit => hit.1)
  have tb := out
  obtain ⟨u,t',route,atBase,args⟩ := out
  have loc : Schedule.BaseAt d false t'.regs[7] := args.at_site (.prctl _) atBase.low mt
  apply ((Schedule.startBaseAudited (sig := sig) (k := t) (Schedule.basedSegments false _) h.env
    sel.ready sel.kernel loc (data.ordinary src.data)).history.map
    (Q := Tick w e sig) fun _ _ _ _ _ hit => base hit).bind
  rintro l c ⟨wrote0,len,post⟩
  have wrote : Span e sig (CheckedTick w e sig b) t d l c :=
    wrote0.map fun _ _ _ _ edge q => ArchStep.checked (.inr q.logged) edge b
  have wr : AtWrite w e sig b j i ip l c :=
    ⟨k,a,t,d,z,t'.regs[7],src,pre,path,hi,sel,keep,data,tb,mt,wrote,len,post⟩
  have sel' := Schedule.Selected.based sel post
  have regs : (view c).regs = z.regs := post.regs.trans mt.regs
  have pc : (view c).pc = 0x207530 := by
    have dpc : d.cpu.RIP = 0x20752e := mt.pc.trans args.pc
    change c.cpu.RIP = _
    rw [post.pc,dpc]
    rfl
  have fr : Frame Inputs z.ram (view c).ram := fun p hp =>
    (post.stable p (Direct.Inputs.stable sel.ready.world hp)).trans (mt.mem p hp)
  have plan2 := Save.follow (k := l) (sig := sig) h.env sel'
    (replyAt src.origin tb regs pc fr) (.refl _)
  apply (plan2.history.map (Q := Tick w e sig) fun _ _ _ _ _ hit => driver hit).weaken
  rintro q f ⟨path2,hi2,selF,keep2,data2,y,ans,my⟩
  exact ⟨l,c,wr,SlotModel.SysTransition.Driver.Framed.Step.path
    (path2.map fun _ _ _ _ _ hit => hit.1),hi2,selF,keep2,data2,y,ans,my⟩

end Arch

theorem archWithPeers : NumberWithPeers 21 := by
  intro w e sig b j i n ip ent call num
  have nr : regRax (traceWith e sig b j).cpu = 21 := BitVec.eq_of_toNat_eq (by rw [num]; rfl)
  by_cases bad : SlotModel.SysArch.Bad (traceWith e sig b) j
  · exact answerWithPeers (r := SlotModel.SysArch.einval)
      (cost := SlotModel.SysArch.rejectedCost (traceWith e sig b) j) ent call
      (by unfold SlotModel.SysArch.rejectedCost; omega) (fun src => Arch.rejectedAnswer src nr bad)
  obtain ⟨cost,pos,plan⟩ := Arch.accepted call nr (Classical.not_not.mp bad)
  have hb := ent.here.boot
  apply (plan.history.toPrefix.map (Q := FileTick) fun _ _ _ _ _ hit => Arch.file hb.1 hit).weaken
  rintro l f ⟨span,len,ans⟩
  have path := span.map (Q := ArchStep w e sig) fun _ _ _ _ _ hit => hit.1
  have src := ent.src
  have chk := (ent.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨roles,channels⟩ := archRegistry call path ch
  have fixA := (ProcessDescriptors.Fixed.call src.user.system.fixed
    ⟨j,Nat.le_refl _,call.call.entered.1⟩ call).files_span
    ⟨j,Nat.le_succ _,call.call.entered.1⟩ rfl call.covered path fun s => s.files
  obtain ⟨files,bal,ends,_⟩ := archFiles call src.user path
  have svc := archInterval call hb src.user chk src.registered path
  obtain ⟨_,_,_,_,_,_,y,sched,my,words⟩ := ans.parts
  have sel := ans.selected
  have ready : RunGuardCold.AnswerReady w e sig b (UserResources w) i 0 l f :=
    ⟨⟨j+1,_,cost,ent.here,by omega,path.map fun _ _ _ _ edge s => ArchStep.checked s edge b,len⟩,
      ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,
      ⟨my.pc.trans sched.pc,by rw [my.regs]; exact sched.sp,by rw [my.regs]; exact sched.tf,
        (my.mem.load (by direct_bounds)).trans sched.ret⟩,
      ⟨_,words.transfer my.mem⟩,ans.currentWord src.user,ans.runWord src.user,sel,ans.data,
      ans.conditions,
      ⟨roles,⟨owner,channels⟩,files,bal,ends,archTables call src.user path,sel.memory,
        svc.finish (ans.counters call),fixA⟩,
      svc.registration,ans.peers src,ans.resources hb src call path⟩
  exact ⟨⟨0,ready⟩,fun v ne => (heldKeep ans.outer v ne).mono fun _ hp => hp.held⟩

theorem archRow : Row (fun r => r = 21) := by
  intro _ _ _ _ _ _ _ _ _ ent call nr _ lt
  exact ofFilePlan ent lt ((archWithPeers ent call nr).weaken fun stop => stop.1)

end Kernel.Proofs.Direct.ProcessOutside
