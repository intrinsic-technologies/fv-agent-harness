import Kernel.Proofs.ChildRowWorkerCode
import Kernel.Proofs.ChildRowScalarEdges
import Kernel.Proofs.ChildRowSingleSpec
import Kernel.Proofs.ProcessPipeCallReadTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.ProcessPipeVector.Rows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {J : Addr → UInt8 → Prop} {a start : PlatformState}
  {C : Prop} {j u n : Nat} {i : Fin 16} {Q : View → Prop} {pending : Bool}

abbrev ReplyGuard (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (C : Prop) (J : Addr → UInt8 → Prop) :=
  CodeCheck (fun _ => False) J w e sig (TameKcR C (NonRow ParkKeep) e sig)

def TrackedReply (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (C : Prop) (J : Addr → UInt8 → Prop) (start : PlatformState) : Check := fun t a c o =>
  SingleStep start.cpu.external t a c o ∧ ReplyGuard w e sig C J t a c o

private def Unchanged (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (C : Prop) (J : Addr → UInt8 → Prop) : Check := fun t a c o =>
  Frame ChildKeep.AllRows a.cpu.external c.cpu.external ∧ ReplyGuard w e sig C J t a c o

private theorem keptGuard {t : Nat} {b c : PlatformState} {o : StepObs}
    (code : CodeCheck (fun _ => False) J w e sig (TameKcR C ChildKeep.ParkKeep e sig) t b c o) :
    ReplyGuard w e sig C J t b c o :=
  ⟨⟨code.1.1,⟨fun q v hit hq => code.check.1.1 q v hit (.inl hq.1),code.check.1.2⟩,
    code.check.2⟩,code.2⟩

private theorem finishSingle (handler : Trap.Handler w e sig)
    (safe : Direct.HighCert.Protects w J) (pre : Span e sig (Unchanged w e sig C J) u start j a)
    (prefixResult : ReadResult w e start (SysRead.ReadStop true Q) j a) :
    Resume.PlanCost e sig (TrackedReply w e sig C J start) 16 j a (ReadResult w e start Q) := by
  obtain ⟨⟨ready,seg,kept,data,cache,back,y,stop,same,fr⟩,kc⟩ := prefixResult
  have early : Frame ChildKeep.AllRows start.cpu.external a.cpu.external :=
    pre.fold (fun _ d => Frame ChildKeep.AllRows start.cpu.external d.cpu.external) (.refl _)
      fun _ _ _ _ old _ h => old.trans h.1
  have initial : Frame ChildKeep.AllRows start.cpu.external y.ram := by
    intro d hd
    have eq := same.mem d (Direct.HighCert.Support.inputs _ (FsRun.Records.input hd.records))
    exact eq.symm.trans (early d hd)
  unfold SysRead.ReadStop at stop
  rw [ite_eq_left rfl] at stop
  obtain ⟨p,len,sp,returnPc,x,pc,ptr,bx,pos,cap,le,call,st,rsp,words,done⟩ := stop
  have entry : ConsumeEntry p len y := ⟨pc,ptr,bx,pos,cap,le⟩
  have read := followCodeK (i := j) (I := fun _ _ => True)
    (schedulerCode (C := C) (ReadKeep.parked.avoid p) entry) handler
    ready seg same fr safe Direct.HighCert.Policy.none trivial
    (fun irq => ⟨SingleStep.pause irq,TameKcR.pause irq (fun _ hp => hp.1.nmi)⟩) kc
  refine Resume.PlanCost.bind (m := 10)
    (read.map (Q := TrackedReply w e sig C J start)
      (fun _ _ _ _ _ step => ⟨SingleStep.pre initial step.check.1,
        ⟨⟨step.1.1,step.check.2⟩,step.2⟩⟩)) ?_
  rintro l b ⟨⟨_,post,seg',kept',data',cache',back',z,commit,same',fr'⟩,kc'⟩
  have tail := returnRead (w := w) (C := C) (J := J) (K := ChildKeep.ParkKeep)
    (fun _ h => ChildKeep.ParkKeep.kstack h) call st rsp words bx commit done
  have guard : StackCopy.Certifies (fun _ _ _ _ => True) (fun _ => False) Trap.Segments w
      (fun _ => False) e sig := ⟨fun _ => trivial,fun h => h.elim⟩
  have path := followCodeUK (I := fun _ _ => True) (i := l)
    (ATrackUS.trapCodeS (e := e) (sig := sig) tail)
    handler post seg' same' fr' safe Direct.HighCert.Policy.none trivial
    (fun pause => TameKcS.pause pause fun _ h => ChildKeep.ParkKeep.nmi h) kc' guard
  refine Resume.PlanCost.weaken (Resume.PlanCost.map path ?_) ?_
  · intro t c d o _ step
    have code := step.1
    have projected : CodeCheck (fun _ => False) J w e sig
        (TameKcR C ChildKeep.ParkKeep e sig) t c d o :=
      ⟨⟨code.1.1,code.check.1.1⟩,code.2⟩
    exact ⟨SingleStep.frame (ChildKeep.AllRows.trap code.1.1.1 ready.world
      (fun q v mem hq => code.check.1.1.1.1 q v mem (.inr hq))),keptGuard projected⟩
  rintro _ _ ⟨⟨_,last,segments,kept'',data'',cache'',back'',result⟩,code⟩
  exact ⟨⟨last,segments,(kept.trans kept').trans kept'',(data.trans data').trans data'',
    (cache.trans cache').trans cache'',fun q hq => back'' q (back' q (back q hq)),result⟩,code⟩

theorem runTrackedReply (he : EnvValid c6iMetalLayout e) (ready : SlotModel.HighCert.Ready w e a)
    (seg : Trap.Segments a) (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (cert : PrefixTrack w C i n (view a) (SysRead.ReadStop pending Q))
    (pos : pending = false → 0 < n) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (TrackedReply w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) a) cost u a (ReadResult w e a Q) := by
  have handler : Trap.Handler w e sig := Trap.handler he
  have safe := SlotModel.UserCopy.Bulk.slotStores.protects ready.world true i
  have path := followCodeK (I := fun _ _ => True) (i := u)
    (ATrackTP.trapCodeR (e := e) (sig := sig) cert) handler
    ready seg (.refl _) (.refl _) safe Direct.HighCert.Policy.none trivial
    (fun irq => TameKcR.pause irq fun _ hp => ChildKeep.ParkKeep.nmi hp) kc
  let P := Unchanged w e sig C (SlotModel.UserCopy.Bulk.slotStores true i)
  have initialPlan : Resume.PlanCost e sig P n u a
      (ReadResult w e a (SysRead.ReadStop pending Q)) := by
    refine (path.map (Q := P) ?_).weaken ?_
    · intro _ _ _ _ _ step
      exact ⟨ChildKeep.AllRows.trap step.1.1.1 ready.world
        (fun q v mem hq => step.check.1.1 q v mem (.inr hq)),keptGuard step⟩
    rintro _ _ ⟨⟨_,res⟩,code⟩
    exact ⟨res,code⟩
  have lift : ∀ {t c d o}, P t c d o →
      TrackedReply w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) a t c d o :=
    fun fr => ⟨SingleStep.frame fr.1,fr.2⟩
  cases pending
  · exact ⟨n,pos rfl,initialPlan.map (fun _ _ _ _ _ h => lift h)⟩
  refine ⟨n+16,by omega,Resume.PlanCost.bind (m := 16)
    (initialPlan.history.map
      (Q := TrackedReply w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) a)
      (fun _ _ _ _ _ h => lift h)) ?_⟩
  rintro _ _ ⟨pre,_,result⟩
  exact finishSingle (C := C) handler safe pre result

end Kernel.Proofs.Direct.ChildRow
