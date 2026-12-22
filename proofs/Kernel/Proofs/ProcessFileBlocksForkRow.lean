import Kernel.Proofs.ProcessFileBlocksFork
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.FamilyForkQueueRow
import Kernel.Proofs.PrepMapSeekStore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall AtDispatchEntry Answer OutsideFork)
open SlotModel.ProcessRun (ForkLive pidFull call_frame root_frame openRefs_addr)
open SlotModel.ProcessRun.Family (tables_stage forkChosenLocal forkSuccessQueue ForkRunL)
open Kernel.Proofs.KernelObjects.Proc (inodeRefs)
open FsRun (Metadata TableBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

namespace Regular
variable {P : Ram → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n l m : Nat} {i c : Fin 16} {ip r : Addr}
variable (frame : ∀ {r s}, Frame Metadata r s → P r → P s)
  (increment : ∀ {r : Ram} {v : BitVec 32}, v.toNat < 256 → P r →
    P (memStore r (inodeRefs v) (memLoad r (inodeRefs v) 32 + 1)))

omit [Kernel.Proofs.NetworkConfig] in
include frame increment in
private theorem copyReply {rs : Direct.ProcessRun.Regs} {x d : View}
    (live : ForkLive w rs i c x d) (old : P x.ram) : P d.ram := by
  obtain ⟨y,t,eq,⟨z,⟨v,loaded,out⟩,_,store⟩,mt,_⟩ := live
  have before : Frame TableBytes x.ram v.ram := by
    intro q hp
    obtain ⟨aw,off,_⟩ := tables_stage (c := c) q hp
    refine (loaded.frame q off).trans ?_
    rw [eq]
    exact call_frame _ _ q aw
  have copied := frame (before.mono fun _ hp => .inl hp) old
  have done : P z.ram := by
    rcases out with ⟨_,_,a,u,bp,st⟩ | ⟨_,_,failed⟩
    · have fromCopy : Frame TableBytes v.ram u.ram := by
        intro q hp
        obtain ⟨_,_,child,root⟩ := tables_stage (c := c) q hp
        rw [st.root.ram]
        exact (root_frame _ c _ q root).trans (st.child.frame q child)
      rw [st.done.ram]
      exact forkTail frame increment (frame (fromCopy.mono fun _ hp => .inl hp) copied)
        st.diff st.small st.bound bp
    rw [failed.ram]
    exact copied
  refine frame ?_ done
  intro p hp
  have slot : TableBytes p := .inl hp
  have last := mt.mem p slot.records.input
  rw [store] at last
  exact last.trans (SlotModel.SysSeek.storeFrame i _ _ p (slot.call i))

include frame in
theorem framedResult (schedule : AfterAnswer P)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (cov : CoveredPrefix e sig b l) (next : NextUser (traceWith e sig b) j l)
    (old : P (traceWith e sig b j).cpu.external)
    (pos : 0 < m)
    (cert : ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      SlotModel.SysTransition.Driver.Framed.Safe.Proof m (view a) (Answer i (view a) r)) :
    P (traceWith e sig b l).cpu.external := by
  obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call fun src =>
    SlotModel.SysTransition.History.framedAnswerPlan src call.env (cert src)
  have hb := ent.here.boot
  obtain ⟨t,d,lo,hi,_,_,pids,len,_,_,out⟩ :=
    ProcessSwitch.byUser plan (fun step =>
      (SlotModel.SysTransition.Driver.Framed.Prefix.passive (b := b) hb.1 step).1.priv)
        rfl ent.here.covered next.order next.user
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call hb ent.src.user chk ent.src.registered pids
  have post : RunGuardCold.AnswerPost w e sig b j i r cost t d :=
    ⟨pids,len,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,
        svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call pids ent.src.user.system.fixed⟩,
      svc.registration,SlotModel.SysTransition.History.queuedPeer ent.src.peers out.queued⟩
  have ready := RunGuardCold.refusedReady ent.here ent.src call (by omega) post
  apply schedule ent ready cov next (by omega) hi
  refine frame (out.queued.frame.mono ?_) old
  intro q hq
  have tab : TableBytes q := .inl hq
  exact ⟨tab.records.input,tab.call i⟩

include frame increment in
theorem forkRow (schedule : AfterAnswer P) : CallRow P (fun nr => nr = 22) := by
  intro w e sig b k i n ip l ent call nr cov next old
  have ax : regRax (traceWith e sig b k).cpu = 22 := BitVec.eq_of_toNat_eq nr
  by_cases closed : ProcessRun.field (traceWith e sig b k) i ProcessRun.lm.procCanForkOff = 0
  · exact framedResult frame schedule ent call cov next old (m := 201) (r := 0xffffffffffffffff) (by decide)
      fun src => SlotModel.ProcessRun.ForkFramed.forkDeniedAnswer src.origin ax closed
  by_cases full : pidFull (traceWith e sig b k).cpu.external
  · refine framedResult frame schedule ent call cov next old (m := 203)
      (r := 0xfffffffffffffff5) (by decide) ?_
    intro j a src
    refine SlotModel.ProcessRun.ForkFramed.forkFullAnswer src.origin ax closed ?_
    unfold pidFull at full ⊢
    have same : memLoad (view a).ram 0x20d1f4 32 =
        memLoad (traceWith e sig b k).cpu.external 0x20d1f4 32 :=
      src.frame.load (n := 32) (by direct_bounds)
    rw [same]
    exact full
  have bound : Direct.LoaderBoundary.PidBound (traceWith e sig b k).cpu.external := by
    have same : memLoad (traceWith e sig b (k+1)).cpu.external 0x20d1f4 32 =
        memLoad (traceWith e sig b k).cpu.external 0x20d1f4 32 :=
      ent.log.frame.load (n := 32) ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        left
        change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
        omega⟩
    have atNext := ent.pid.bound
    unfold Direct.LoaderBoundary.PidBound at atNext ⊢
    rw [same] at atNext
    exact atNext
  obtain ⟨_,_,plan⟩ := forkChosenLocal ent.here ent.src ent.log call ax closed full bound
  have guarded := plan.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ edge tick =>
    (ForkRunL.checked call.env ent.here.boot.1 edge tick).2
  obtain ⟨t,f,lo,hi,_,act,route⟩ :=
    ProcessSwitch.byUser guarded (fun tick => tick.priv) rfl ent.here.covered next.order next.user
  rcases route with ⟨ready,_,fr⟩ | ⟨ready,_,fr⟩ | hand
  · exact schedule ent ready cov next (by omega) hi
      (frame ((OutsideFork.tables fr).mono fun _ hp => .inl hp) old)
  · exact schedule ent ready cov next (by omega) hi
      (frame ((forkSourceTables fr).mono fun _ hp => .inl hp) old)
  have dormant := ent.prior.2.1.1.1.dormant (.inl ent.src.user.cpu.ready.slot.user.cpl)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,userF,_⟩ := id hand
  obtain ⟨_,_,_,_,_,_,copy⟩ := forkSuccessQueue ent.here ent.src ent.log call dormant hand
  obtain ⟨u,d,after,le,_,_,ready,_,_,⟨_,live⟩,_⟩ :=
    ProcessSwitch.byUser copy (fun tick => tick.cpu.priv) act (cov.mono hi) hi next.user
  have before := frame ((forkSourceTables userF).mono fun _ hp => .inl hp) old
  exact schedule ent ready cov next (by omega) le (copyReply frame increment live before)

end Regular

theorem WriteLeaf.CheckedBlocks.forkRow (answer : Regular.AfterAnswer WriteLeaf.CheckedBlocks) :
    Regular.CallRow WriteLeaf.CheckedBlocks (fun nr => nr = 22) := by
  refine Regular.forkRow (P := WriteLeaf.CheckedBlocks) (fun fr old => old.frame fr) ?_ answer
  intro r v small old
  exact old.header small _ (openRefs_addr small) (by decide) (by decide)

end Kernel.Proofs.Direct.ProcessFiles
