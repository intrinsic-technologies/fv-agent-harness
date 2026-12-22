import Kernel.Proofs.FamilyVmRxCopyFree
import Kernel.Proofs.HighCopyStackRxFrame
import Kernel.Proofs.IngressRunMaskSites
import Kernel.Proofs.RunServiceSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

variable {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState} {k h : Nat}
  {live : List RxCompletion} {c : RxCompletion} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem Running.midFree (a : Running e sig b k h live x)
    (bus : BusStep e (raiseSignal (sig k) x) t)
    (mem : Frame RxRegion x.cpu.external t.external.ram)
    (events : Ordinary (barEvents x.nic.cfg t.external.ram)) (used : c ∈ live) :
    ¬ Kernel.Proofs.Checked.RxBufferPostedMidStep e (raiseSignal (sig k) x) c.id := by
  rw [RunIngress.posted_iff bus]
  have free := (a.ring.frame mem).midFree a.dma events used (e.nicInput x.stepNum)
  rw [(raised_fields (sig k) x).1,(raised_fields (sig k) x).2.2.1]
  intro hit
  exact Bool.false_ne_true (free.symm.trans hit)

end Kernel.Proofs.Direct.RunService

namespace Kernel.Proofs.Direct.RunIngress.RxCopy
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open IngressFilter
open Direct.SlotModel.StackOnly.HighCert (RxWindow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k h u : Nat} {o : StepObs} {live : List RxCompletion} {pkt : RxCompletion} {cap : Addr}
  {f : ByteArray} {acc : ByteArray → Bool}

def RxDeliveredAt (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (u : Nat)
    (pkt : RxCompletion) (cap : Addr) (f : ByteArray) : Prop :=
  CoveredPrefix e sig b u ∧ ∀ p, RxWindow pkt cap p → ∃ g : Generation,
    g.id = pkt.id ∧ f ∈ (obsWith e sig b g.time).rxFrames ∧ Live (fun _ => true) e sig b u p g

def RxLive (acc : ByteArray → Bool) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (pkt : RxCompletion) (cap : Addr) (k : Nat) : Prop :=
  CoveredPrefix e sig b k ∧ ∀ p, RxWindow pkt cap p → ∃ g : Generation,
    g.id = pkt.id ∧ Live acc e sig b k p g

omit [Kernel.Proofs.NetworkConfig] in
theorem RxDeliveredAt.toLive (h : RxDeliveredAt e sig b u pkt cap f) (ok : acc f = true) :
    RxLive acc e sig b pkt cap u := by
  refine ⟨h.1,fun p hp => ?_⟩
  obtain ⟨g,gid,mem,lv⟩ := h.2 p hp
  exact ⟨g,gid,lv.past,⟨lv.delivery.1,⟨f,mem,ok⟩,lv.delivery.2.2⟩,lv.committed,lv.middle⟩

theorem rxAccept {whole : Bool} {a z v : View}
    (ret : Returned (effectiveCfg pin w.deviceMac) f a z)
    (flag : a.regs[15] = if whole then 1 else 0)
    (mask : SlotModel.NetRun.Rx.Masked z v) (copy : v.pc = 0x2097c5) : accept w f = true :=
  (run_valid _ _).symm.trans ((mask.complete ret flag).mp copy).2

omit [Kernel.Proofs.NetworkConfig] in
theorem RxLive.edge (inv : RunService.Active e sig b h live k x) (used : pkt ∈ live)
    (edge : Edge e sig k x y o) (safe : RunService.Preserves e sig k x y o)
    (l : RxLive acc e sig b pkt cap k) : RxLive acc e sig b pkt cap (k+1) := by
  obtain ⟨cov,bytes⟩ := l
  obtain ⟨tail,run⟩ := inv
  have atK : traceWith e sig b k = x := run.actual
  have cov' := (edge.actual atK cov).1
  obtain ⟨⟨tail',next⟩,_⟩ := run.edge edge safe
  have endFree : ¬ RxBufferPosted y.nic pkt.id := by
    unfold RxBufferPosted
    rw [next.ring.no_reuse (c := pkt) (by simp [used])]
    exact Bool.false_ne_true
  have edge' := edge
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge'
  have events := safe.events
  change RunService.Ordinary (barEvents (raiseSignal (sig k) x).nic.cfg t.external.ram) at events
  rw [(raised_fields _ _).1] at events
  have mid := run.midFree bus (safe.bus bus) events (c := pkt) (by simp [used])
  refine ⟨cov',fun p hp => ?_⟩
  obtain ⟨g,gid,lv⟩ := bytes p hp
  refine ⟨g,gid,(live_edge cov atK edge).mpr ⟨?_,.inr ⟨lv,?_⟩⟩⟩
  · rw [gid]; exact endFree
  · rw [gid]; exact mid

end Kernel.Proofs.Direct.RunIngress.RxCopy
