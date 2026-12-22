import Kernel.Proofs.ProcessForkNoMem
import Kernel.Proofs.ProcessForkBirth
import Kernel.Proofs.ProcessForkSuccessCut
import Kernel.Proofs.FamilyForkTameWaiting

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (IssuedCall ForkNM)
open SlotModel.ProcessRun (copyRam ForkLive)
open SlotModel.ProcessRun.Family (ForkRunL ForkPoint StageReply SuccessTameTick forkResponse
  copyCapability forker_ne_zero copyIssueReads forkBirth chosenRecord chosenOtherWords forkSuccessReady)
open NetRun.DenialVisit
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f d : PlatformState} {p c : Fin 16} {j n h k t l : Nat} {ip : Addr} {z : View}

theorem forkLivePeers (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (src : ForkCopyFrom w e sig b j p ip h x c k f)
    (live : ForkLive w (view x).regs p c (view f) (view d)) :
    ForkPeers p (traceWith e sig b j) d := by
  intro i ne alive
  obtain ⟨nc,reads⟩ := forkPeerReads ent call src live alive
  have frame := chosenRecord live ne nc
  refine ⟨(peerSurvivor src.frame ne).trans (frame.mono ?_),reads,?_⟩
  · intro q hq
    have bounds := hq.bounds
    unfold Window at bounds ⊢
    omega
  · have pp : memLoad d.cpu.external (fieldAddr i 696) 32 = memLoad f.cpu.external (fieldAddr i 696) 32 := by
      apply frame.load
      unfold Inside Window
      rw [field_nat i (by decide)]
      exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
    exact (UInt32.toBitVec_inj.mp (((field_load d i (off := 696) (by decide)).symm.trans pp).trans
      (field_load f i (off := 696) (by decide)))).trans
      (role_eq ((ForkNM.guards src.frame).mono fun _ hp => .inr hp) i (off := 696) (by decide) (by decide))

theorem forkSuccessReceipt (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip) (nr : regRax (traceWith e sig b j).cpu = 22)
    (app : Applied (traceWith e sig b) j t) (le : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (path : Span e sig (ForkRunL w e sig b p) (j+1) (traceWith e sig b (j+1)) k f)
    (src : ForkCopyFrom w e sig b j p ip h x c k f) (lo : k < t)
    (mem : restricted w (traceWith e sig b t).cpu.external)
    (kept : SlotModel.Kept f (traceWith e sig b t)) (data : SlotModel.DataKept f (traceWith e sig b t))
    (point : ForkPoint w e z (traceWith e sig b t))
    (ok : Direct.UserImage.acceptable (copyRam f.cpu.external) p c)
    (span : Span e sig (SuccessTameTick w e sig b p c (NetRun.pidCounter f)) k f t (traceWith e sig b t))
    (post : StageReply (view x).regs p c (view f) z) :
    ForkReceipt w e sig b p ip j l := by
  have visit : ForkVisitAt w e sig b j p ip t (traceWith e sig b t) :=
    .inr ⟨k,f,path,h,x,c,src,lo,mem,kept,data,z,point,.inl ⟨ok,span,post⟩⟩
  obtain ⟨cv,actual,_⟩ := path.traced rfl call.covered
  have hw := ent.here.boot.1
  have cov := (span.traced actual cv).1
  obtain ⟨m,y,tail,tm,bound,_,sel,dma,_,dd,live,reads,stages⟩ :=
    forkResponse call.env src span mem kept data point (post.reply ok) rfl cov le user
  obtain ⟨u,a,pre,enter,head⟩ := src.entry.1
  obtain ⟨r,d0,scan,prep⟩ := src.route
  have can := copyCapability src
  have pn := forker_ne_zero enter.origin.roles (.inl enter.origin.runnable) can
  have all := span.trans (tail.map fun _ _ _ _ _ hit => hit.chosen hw _)
  have entry := (forkService ent).backedVisit.forgetBacking
  have dormant := entry.prior.2.dormant (.inl ent.src.user.cpu.ready.slot.user.cpl)
  obtain ⟨ready,pend,state,fr,words⟩ := forkSuccessReady ent.here ent.src ent.log call dormant
    ⟨u,a,r,d0,pre,enter,head,scan,prep⟩ src.entry.2 src.frame pn src.free src.selected src.data
    src.mx src.copy src.resources ok src.words all (by omega) sel dma dd live (stages post)
  have steps := (tail.traced rfl cov).2.2
  have reply := shrinkingReply (s := traceWith e sig b) (t := t) (m := m)
    fun u lo hi => (steps u lo hi).roleFrame hw
  have cut := forkSuccessCut ent call nr can path src all ready pend state live fr (reply m tm (Nat.le_refl _))
  obtain ⟨_,_,pid,ax⟩ := forkChildResult point post
  have atM := cut.cut.actual
  change (traceWith e sig b t).cpu.GPR[0] = (memLoad f.cpu.external 0x20d1f4 32).setWidth 64 at ax
  rw [← ax] at cut words
  apply cut.receipt visit entry app tm bound reply reads words (forkLivePeers ent call src live)
  intro _
  refine ⟨c,src.big,?_,pid,forkBirth call src ok live (copyIssueReads ent call src),?_⟩
  · have frame := tail.fold (fun _ z => Frame RoleBytes (traceWith e sig b t).cpu.external
        z.cpu.external) (Frame.refl _) fun _ _ _ _ old _ hit => old.trans (hit.roleFrame hw)
    change field (traceWith e sig b t) c lm.procPidOff = field (traceWith e sig b m) c lm.procPidOff
    rw [atM]
    exact (role_eq frame c (off := 692) (by decide) (by decide)).symm
  · change field (traceWith e sig b j) p lm.procPidOff = field (traceWith e sig b m) p lm.procPidOff
    rw [atM]
    have pm : memLoad y.cpu.external (fieldAddr p 692) 32 = memLoad f.cpu.external (fieldAddr p 692) 32 :=
      (chosenOtherWords hw src.diff all).2
    have pf := (ForkNM.guards src.frame).mono (Q := RoleBytes) fun _ hp => .inr hp
    exact UInt32.toBitVec_inj.mp (((field_load _ p (off := 692) (by decide)).symm.trans
      (pf.load (n := 32) (role_inside p (off := 692) (by decide) (by decide))).symm).trans
        (pm.symm.trans (field_load y p (off := 692) (by decide))))

end Kernel.Proofs.Direct.ProcessFiles
