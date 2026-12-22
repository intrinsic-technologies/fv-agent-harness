import Kernel.Proofs.ProcessPipeVectorReadStore
import Kernel.Proofs.ProcessPipeVectorInner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessPipeVector (CheckAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.SysRead.Secure.Vector (Picked Descriptor readPicked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {i : Fin 16} {start a : PlatformState}
  {j u : Nat} {Q : View → Prop}

theorem finishPicked (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (pre : Span e sig (CheckAt w e sig C J i (view start) false u start) u start j a)
    (post : ReadResult w e start (Picked true (Descriptor i (view start)) Q) j a) :
    Resume.PlanCost e sig (CheckAt w e sig C J i (view start) false u start) 16 j a
      (ReadResult w e start Q) := by
  obtain ⟨⟨ready,seg,kept,data,cache,back,y,cut,same,fr⟩,kc⟩ := post
  change SysRead.ReadStop true Q y ∧ Descriptor i (view start) y at cut
  obtain ⟨stop,desc⟩ := cut
  unfold SysRead.ReadStop at stop
  rw [ite_eq_left rfl] at stop
  obtain ⟨p,len,s,ret,x,pc,ptr,bx,pos,cap,le,call,st,sp,words,done⟩ := stop
  have entry : ConsumeEntry p len y := ⟨pc,ptr,bx,pos,cap,le⟩
  have read := consume (C := C) (j := j) handler safe ready seg same fr kc entry desc
  refine Resume.PlanCost.bind (m := 10) (read.map (fun _ _ _ _ _ hit =>
    ⟨SegCheck.prior (pre.map fun _ _ _ _ _ step => step.1) hit.1,hit.2⟩)) ?_
  rintro l b ⟨⟨last,seg',kept',data',cache',back',z,commit,same',fr'⟩,kc'⟩
  have tail := readReturnTrack (w := w) (C := C) (J := J) .parked call st sp words bx commit done
  have path := followCodeK (I := fun _ _ => True) (i := l)
    (ATrackTP.trapCodeR (e := e) (sig := sig) tail.toP)
    handler last seg' same' fr' safe Direct.HighCert.Policy.none trivial
    (fun irq => TameKcR.pause irq fun _ hp => hp.nmi) kc'
  refine (path.map (fun _ _ _ _ _ step => quiet ready.world step)).weaken ?_
  rintro _ _ ⟨⟨_,endReady,segments,kept'',data'',cache'',back'',result⟩,code⟩
  exact ⟨⟨endReady,segments,(kept.trans kept').trans kept'',(data.trans data').trans data'',
    (cache.trans cache').trans cache'',fun q hq => back'' q (back' q (back q hq)),result⟩,code⟩

theorem scalarRead : InnerRead := by
  intro w e sig C i s ret a x j he ready seg ci h st ctx fs arg hret kc channels fd
  obtain ⟨pending,n,cert⟩ := readPicked ready.world ci h st ctx fs arg
  have pos : pending = false → 0 < n := by
    rintro rfl
    rcases n with _ | n
    · cases cert with
      | done p =>
        change SysRead.Post i s ret (view a) (view a) at p
        exact absurd (p.back.pc.symm.trans h.pc) hret
    · omega
  have safe := UserCopy.Bulk.slotStores.protects ready.world true i
  have plan := Attributed.trackPlanK (sig := sig) (j := j) (i := i) (x := view a) (wr := false)
    he ready seg safe kc cert
  suffices ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (CheckAt w e sig C (UserCopy.Bulk.slotStores true i) i (view a) false j a) m j a
      (ReadResult w e a (SysRead.Post i s ret (view a))) by
    obtain ⟨m,positive,run⟩ := this
    exact ⟨m,positive,run.map fun _ _ _ _ _ step => ⟨step.1,step.2.outer channels fd⟩⟩
  cases pending
  · exact ⟨n,pos rfl,plan⟩
  refine ⟨n+16,by omega,plan.history.bind (m := 16) ?_⟩
  rintro _ _ ⟨pre,_,post⟩
  exact finishPicked (Trap.handler he) safe pre post

end Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
