import Kernel.Proofs.NetRunTxBell
import Kernel.Proofs.EgressRunStartup
import Kernel.Proofs.NetRunTx

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b u v d c : PlatformState} {o : StepObs} {k j h p t l : Nat}
  {live : List Ena.RxCompletion} {x y : View} {f : ByteArray}

theorem flag_eq (fr : Frame Untouched u.cpu.external v.cpu.external) :
    ramReadU32 v.cpu.external MacLog.flag = ramReadU32 u.cpu.external MacLog.flag := by
  apply MacLog.flag_frame
  intro i
  have pos : (MacLog.flagAddr i).toNat = 0x62a9d8 + i.val := by
    change (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 i.val).toNat = _
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
  refine fr (MacLog.flagAddr i) ⟨Workspace.input (.inl (by omega)),?_⟩
  unfold Window
  omega

theorem count_eq {a : Addr} (fr : Frame Untouched u.cpu.external v.cpu.external)
    (lo : 0x62a988 ≤ a.toNat) (hi : a.toNat ≤ 0x62a990) :
    ramReadU64 v.cpu.external a = ramReadU64 u.cpu.external a := by
  rw [← Direct.PrepMap.load64 (a := a) v.cpu.external (by omega),
    ← Direct.PrepMap.load64 (a := a) u.cpu.external (by omega)]
  apply fr.load
  refine ⟨by omega,by omega,?_⟩
  intro q l r
  refine ⟨Workspace.input (.inl (by omega)),?_⟩
  unfold Window
  omega

theorem counts (fr : Frame Untouched u.cpu.external v.cpu.external) :
    EgressRun.frameCount v = EgressRun.frameCount u ∧
      EgressRun.byteCount v = EgressRun.byteCount u :=
  ⟨congrArg BitVec.toNat (count_eq (a := 0x62a988) fr (by decide) (by decide)),
   congrArg BitVec.toNat (count_eq (a := 0x62a990) fr (by decide) (by decide))⟩

theorem rank_constant {obs : TraceEvents} (order : k ≤ l)
    (silent : ∀ t, k ≤ t → t < l → Tx.txDoorbellWrites (obs t) = []) :
    Tx.publishedCount obs l = Tx.publishedCount obs k := by
  induction order with
  | refl => rfl
  | @step i le ih =>
    rw [Direct.EgressRun.published_succ,silent i le (Nat.lt_succ_self _)]
    exact ih (fun t lo hi => silent t lo (Nat.lt_succ_of_lt hi))

namespace BellAt
variable [Kernel.Proofs.NetworkConfig]
variable (a : BellAt w e sig b h p live x k u l d c o)
include a

theorem silent (atK : traceWith e sig b k = u) (cov : CoveredPrefix e sig b k) :
    ∀ t, k ≤ t → t < l → Tx.txDoorbellWrites (obsWith e sig b t) = [] := by
  intro t lo hi
  have step := (a.prior.traced atK cov).2.2 t lo hi
  unfold Tx.txDoorbellWrites
  rw [step.silent.2.2]
  rfl

theorem rank (atK : traceWith e sig b k = u) (cov : CoveredPrefix e sig b k)
    (start : p = Tx.publishedCount (obsWith e sig b) k) :
    p = Tx.publishedCount (obsWith e sig b) l :=
  start.trans (rank_constant (Nat.le_trans (Nat.le_add_right k 16) a.bound) (a.silent atK cov)).symm

theorem actual (atK : traceWith e sig b k = u) (cov : CoveredPrefix e sig b k) :
    traceWith e sig b l = d ∧ obsWith e sig b l = o ∧
    traceWith e sig b (l+1) = c ∧ CoveredPrefix e sig b (l+1) := by
  obtain ⟨cover,atL,_⟩ := a.prior.traced atK cov
  obtain ⟨post,dest,obs⟩ := a.edge.actual atL cover
  exact ⟨atL,obs,dest,post⟩

theorem publication (atK : traceWith e sig b k = u) (cov : CoveredPrefix e sig b k)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned u)
    (start : p = Tx.publishedCount (obsWith e sig b) k)
    (size : x.regs[2].toNat = f.size)
    (valid : Tx.validated KernelLinkMap.pinned pin w (traceWith e sig b) (obsWith e sig b) l 0 f) :
    Tx.publication KernelLinkMap.pinned pin w (traceWith e sig b) (obsWith e sig b) l p 0 f := by
  obtain ⟨atL,event,_,_⟩ := a.actual atK cov
  have fields := a.ready.fields
  change Direct.EgressRun.Fields d.cpu.external p _ at fields
  rw [← atL] at fields
  refine fields.publication ?_ ?_ ?_ (a.rank atK cov start) ?_ valid
  · have bound := (PacketFilter.allowedEgressFrame_spec valid.1).2.1
    rw [BitVec.toNat_setWidth,size]
    omega
  · rw [atL]
    exact a.ready.pc
  · rw [atL]
    exact fun off => up ((flag_eq a.frame).symm.trans off)
  · rw [event]
    exact a.event

theorem ofDecision {call verdict budget : Nat} {entry root first paid : PlatformState}
    (start : EgressRun.Call entry f) (atCall : traceWith e sig b call = entry)
    (cov : CoveredPrefix e sig b call)
    (path : Span e sig (EgressRun.Holds f) call entry k u)
    (before : call < verdict) (point : EgressRun.Point w e sig b root y verdict first)
    (filter : EgressRun.Filtered (effectiveCfg pin w.deviceMac) f y)
    (caller : Caller x y) (run : EgressRun.Decision w e sig b root y 0x123fef0 verdict budget paid)
    (next : paid.cpu.RIP = 0x209534) (nz : regRax paid.cpu ≠ 0)
    (le : budget ≤ k) (fr : Frame Inputs (traceWith e sig b budget).cpu.external u.cpu.external)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned u)
    (pos : p = Tx.publishedCount (obsWith e sig b) k) :
    Tx.publication KernelLinkMap.pinned pin w (traceWith e sig b) (obsWith e sig b) l p 0 f := by
  obtain ⟨cover,atK,_⟩ := path.traced atCall cov
  have bound := (PacketFilter.allowedEgressFrame_spec (filter.accept (run.paid next nz).1)).2.1
  have len : x.regs[2].toNat = f.size := by rw [← caller.bx,filter.size]
  apply a.publication atK cover up pos len
  have kept : Frame Untouched (traceWith e sig b budget).cpu.external d.cpu.external :=
    (fr.mono (Q := Untouched) fun _ hp => hp.1).trans a.frame
  have same := counts kept
  have order := a.bound
  apply EgressRun.validated start atCall cov (path.trans (a.heldPayload bound)) before
    point filter run next nz (by omega)
  · rw [a.active.scheduled.actual]
    exact same.1
  · rw [a.active.scheduled.actual]
    exact same.2

end BellAt

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
