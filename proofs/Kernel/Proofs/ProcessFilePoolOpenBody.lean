import Kernel.Proofs.ProcessFilePoolOpenJoint
import Kernel.Proofs.ProcessFilePoolOpenFront
import Kernel.Proofs.ProcessFilePoolOpenAbsent
import Kernel.Proofs.ProcessFilePoolOpenTail
import Kernel.Proofs.ProcessOutOpenRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open RunGuardCold.Fresh (HistKept SegEnd EndAtW BodyKeep CallerPrivate
  FreshKeepW toEntry openChannelsAt openFixedAt)
open SlotModel.FsRun.FamilyFiles (Scratch AllowedEntry)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k : Nat} {z : View} {p : Fin 16} {m : Ram} {rs : Direct.ProcessRun.Regs}

def Body : Prop :=
  ∀ {w e sig b j i n ip k a l h x y},
    Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i →
    IssuedCall w e sig b j i n ip →
    (regRax (traceWith e sig b j).cpu).toNat = 4 →
    Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
    AtDispatchEntry w e sig b j i ip k a →
    Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
    SlotModel.SysTransition.Fresh i (view a) y →
    SlotModel.SysTransition.Handler y 4 0x200cae x →
    Matches x (view h) → AllowedEntry i (view h) →
    SlotModel.Ready w e h → SlotModel.KernelState h → restricted w h.cpu.external →
    ∃ cost, 0 < cost ∧ Joint e sig Step cost l h (fun t c =>
      EndAtW w e sig b i l h t c ∧ (∃ owner, Direct.FsRun.Channels (traceWith e sig b) t owner) ∧
        ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) t ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)

theorem bodyPlan (clear : ClearFrames) (permission : ParentTest) (put : InodePutIntact)
    (handler : KernelHandler w e sig) (hrd : SlotModel.HighCert.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches z (view a))
    (res : OpenResolved rs m z) (proc : rs[7] = Direct.ProcessRun.entryAddr p)
    (rt : Direct.FsRun.RuntimeTables w z.ram)
    (uid : memLoad z.ram (Direct.ProcessRun.entryAddr p + 700) 32 ≠ 0) :
    ∃ cost, Joint e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ v, (OpenDone w rs p z v ∧ Frame (AwayKeep p) z.ram v.ram) ∧
        Matches v (view c)) := by
  obtain ⟨n0,cert⟩ := Kernel.Proofs.FilePoolOpen.Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.headA res proc
  refine jointStep (b := b) handler hrd.toReady kc hm mt cert ?_
  rintro l c y seg hc out rel
  rcases out with hx | hs
  · exact ⟨0,Joint.here ⟨seg,y,⟨doneHead hx rt,hx.ram.mono fun _ hq => (awayScratch hq).2⟩,rel⟩⟩
  apply attachJoint seg
  obtain ⟨c1,pl⟩ := Kernel.Proofs.FilePoolOpen.Kernel.Proofs.Direct.ProcessOutside.OpenVisit.splitPlan (b := b) (k := l) clear permission handler (Paths.pathHighReady hrd seg) seg.kernel hc
    rel res hs proc rt uid
  obtain ⟨c2,total⟩ := Joint.bindVariable pl
    (S := fun l' c' => SegEnd w e sig b l c l' c' ∧ ∃ v, (OpenDone w rs p z v ∧
      Frame (AwayKeep p) z.ram v.ram) ∧ Matches v (view c'))
    (by
    rintro l2 c2 ⟨s2,u,out,um⟩
    rcases out with hx | ⟨i,hi,ino,tl⟩ | made
    · exact ⟨0,Joint.here ⟨s2,u,⟨doneHead hx rt,hx.ram.mono fun _ hq => (awayScratch hq).2⟩,um⟩⟩
    · apply attachJoint s2
      obtain ⟨d,cost,tail⟩ := Kernel.Proofs.FilePoolOpenTail.Kernel.Proofs.Direct.ProcessOutside.OpenVisit.existingTailPlan (k := l2) (b := b)
        put handler s2.ready s2.kernel um rt res hs proc tl hi ino uid
      have fk : Frame (OpenKeep p) z.ram u.ram := by rw [tl.ram]; exact splitKeep hs
      have fa : Frame (AwayKeep p) z.ram u.ram := by rw [tl.ram]; exact splitAway hs
      have fc : Frame ChanKeep z.ram u.ram := by rw [tl.ram]; exact (splitFrame hs).mono chanTail
      refine ⟨cost,Joint.weaken (Joint.ofReturned tail) ?_⟩
      rintro l3 c3 ⟨s3,v,⟨out,rtv,fresh⟩,vm⟩
      exact ⟨s3,v,⟨doneOutcome hi fk fc out rtv fresh,fa.trans (outcomeAway hi out)⟩,vm⟩
    · apply attachJoint s2
      obtain ⟨made,safe⟩ := made
      obtain ⟨i,d,hi,cost,tail⟩ := Kernel.Proofs.FilePoolOpenTail.Kernel.Proofs.Direct.ProcessOutside.OpenVisit.createdTailPlan (k := l2) (b := b)
        put handler s2.ready s2.kernel um rt res hs proc made safe
      obtain ⟨_,_,_,_,_,hi',_,low,_,cl,names,ram⟩ := made.made
      have fk : Frame (OpenKeep p) z.ram u.ram := by rw [ram]; exact madeKeep hs hi' low cl names _
      have fa : Frame (AwayKeep p) z.ram u.ram := by rw [ram]; exact madeAway hs hi' low cl names _
      have fc : Frame ChanKeep z.ram u.ram := by
        rw [ram]; exact (madeFrame hs hi' low cl names _).mono chanTail
      refine ⟨cost,Joint.weaken (Joint.ofReturned tail) ?_⟩
      rintro l3 c3 ⟨s3,v,⟨out,rtv,fresh⟩,vm⟩
      exact ⟨s3,v,⟨doneOutcome hi fk fc out rtv fresh,fa.trans (outcomeAway hi out)⟩,vm⟩)
  exact ⟨c1+c2,total⟩

theorem body (resolve : ResolvePrefix) (clear : ClearFrames) (put : InodePutIntact)
    (permission : ParentTest) : Pool.Body := by
  intro w e sig b j i n ip k a l h x y src call nr pre ent hist fresh hd mt entry rd kc hm
  have number : regRax (traceWith e sig b j).cpu = 4 := BitVec.eq_of_toNat_eq nr
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have rtA : Direct.FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => Direct.FsRun.Records.input hp)
  have rth : Direct.FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields (frAH.mono fun _ hp =>
      ⟨Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (Direct.FsRun.Records.input ⟨by omega,by omega⟩)
  obtain ⟨c1,pos,front⟩ := Pool.frontPlan resolve src call pre ent hist fresh hd mt entry rd kc hm
  obtain ⟨m2,total⟩ := Joint.bindVariable front
    (S := fun t c => EndAtW w e sig b i l h t c ∧ (∃ owner, Direct.FsRun.Channels (traceWith e sig b) t owner) ∧
        ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) t ∧
      (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (by
    rintro t c ⟨s1,hmc,hrd,kcc,res⟩
    have rtZ : Direct.FsRun.RuntimeTables w (view c).ram := rth.frame (res.frame.mono fun q hq =>
      ⟨Direct.FsRun.Records.input hq,fun s => by
        unfold Direct.FsRun.Records at hq
        unfold Scratch Window at s
        omega⟩)
    have uidZ : memLoad (view c).ram (Direct.ProcessRun.entryAddr i + 700) 32 ≠ 0 := by
      have e7 := Kernel.Proofs.Direct.ProcessRun.field_nat i (off := 700) (by decide)
      have hi := i.isLt
      have ld := res.frame.load (a := Kernel.Proofs.Direct.ProcessRun.fieldAddr i 700) (n := 32)
        ⟨by omega,by omega,fun q lo up => ⟨Direct.FsRun.Records.input (by unfold Direct.FsRun.Records; omega),
          fun s => by unfold Scratch Window at s; omega⟩⟩
      intro z
      exact entry.uid (ld.symm.trans z)
    obtain ⟨m3,body⟩ := Pool.bodyPlan (b := b) (k := t) clear permission put (SlotModel.kernelHandler call.env) hrd kcc hmc
      ⟨rfl,rfl,rfl,Frame.refl _⟩ res entry.proc rtZ uidZ
    refine ⟨m3,Joint.weaken body ?_⟩
    rintro t2 c2 ⟨s2,v,⟨done,away⟩,vm⟩
    have seg := s1.trans s2
    have keepHC : Frame (fun q => Inputs q ∧ BodyKeep q ∧ ¬ CallerPrivate i q)
        h.cpu.external c2.cpu.external :=
      (((res.frame.mono fun _ hq => keepScratch (p := i) hq :
        Frame (OpenKeep i) (view h).ram (view c).ram)).trans done.keep).trans
        (vm.mem.mono fun _ hq => hq.1)
    have rtC : Direct.FsRun.RuntimeTables w c2.cpu.external :=
      done.tables.frame (vm.mem.mono fun _ hq => Direct.FsRun.Records.input hq)
    have en : EndAtW w e sig b i l h t2 c2 :=
      ⟨seg.body.map fun _ _ _ _ _ s => .inl s,seg.ready,seg.kernel,seg.kept,seg.data,
        seg.backing,seg.tables,seg.memory,seg.prior,seg.mx,
        by rw [vm.pc]; exact done.pc,by rw [vm.regs]; exact done.sp,
        by rw [vm.regs]; exact done.bx,by rw [vm.regs]; exact done.r15,keepHC,fun _ => rtC⟩
    have keepAC : Frame (FreshKeepW i) a.cpu.external c2.cpu.external :=
      (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (keepHC.mono fun _ hq => ⟨hq.1.1,by
        rcases hq.1.2.2 with low | drv | pt
        · exact .inl low
        · exact .inr (.inl drv)
        · exact .inr (.inr (.inl pt)),hq.2⟩)
    have tab : OpenChan i a.cpu.external c2.cpu.external :=
      (((done.chanOf.pre (res.frame.mono chanResolve)).pre (frAH.mono fun q hq =>
        ⟨chanInputs q hq,
          Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hq.1 i⟩)).post
        (vm.mem.mono chanInputs))
    have path : Span e sig (RunGuardCold.Fresh.Tick w e sig b) k a t2 c2 :=
      (hist.map fun _ _ _ _ _ s => Or.inr (Or.inl s)).trans seg.body
    exact ⟨en,openChannelsAt src call pre ent path keepAC rtA rtC tab,
      openFixedAt src call pre ent path rtA rtC tab number
        (ServiceNoFile.allowed src ent fresh hd mt entry),
      by rw [vm.regs]; exact done.value⟩)
  exact ⟨c1+m2,by omega,total⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
