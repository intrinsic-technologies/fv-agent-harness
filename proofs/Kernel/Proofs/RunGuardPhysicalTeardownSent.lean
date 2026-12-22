import Kernel.Proofs.RunGuardPhysicalTeardownBell
import Kernel.Proofs.DmaRunBootHead
import Kernel.Proofs.RunGuardPhysicalTeardownSentFrame
import Kernel.Proofs.RunGuardPhysicalTeardownSentControl
import Kernel.Proofs.NicBarNetTxTeardownVisit
import Kernel.Proofs.VisitTxSendBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
open SlotModel.NetRun
open SlotModel.NetRow (SentAt)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

variable {A B : Prop} {l : Nat}

open SlotModel.NetRow.VisitTx (FailedCut)
open SlotModel.NetRow.VisitTx.Teardown (Tick)

def SentState (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop :=
  11 ≤ x.nic.dev.adminHead ∧ ∃ j p f, SentTrack False w e sig b j p f k x

theorem SentState.failed {a : PlatformState} (cut : FailedCut w e sig b j a k x) : SentState w e sig b k x := by
  obtain ⟨t,p,_,f,_,_,_,fly⟩ := cut.failed
  have flight := fly.flight
  have head := flight.idle.head
  rw [flight.actual] at head
  refine ⟨head,t,p,f,⟨⟨flight.actual,flight.cover,fly.regs,flight.origin.pub,
    flight.earlier,?_,flight.posted,.start flight.phase,flight.receiver⟩,flight.origin⟩⟩
  rw [← flight.actual]
  exact flight.origin.wire

theorem sentEffects (hw : valid w) (edge : Edge e sig k x y o) (s : Tick w e sig k x y o) :
    x.cpu.CPL = 0 ∧ RegisterStep e sig k x y o ∧ (∀ u ∈ o.mmioWrites, u.offset = Reg.aqDb) ∧
    ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧ Frame Source x.cpu.external m := by
  have checked : SetupStep e sig k x y o ∨ NicBar.SlotRetirement w e sig 0x209e16 Reg.aqDb 0 k x y o := by
    rcases s with leaf | flag | ⟨_,_,admin⟩
    · exact .inl (.kernel leaf.1.1.kernel)
    · exact .inl (.kernel flag.1)
    · exact adminStep hw edge admin
  rcases checked with basic | slot
  · refine ⟨basic.priv,basic.register,?_,basic.source⟩
    rw [basic.empty]
    intro u mem
    contradiction
  have hit : Reg.aqDb ∈ triggers := by decide
  have fr := Direct.NetRun.bar_preserves (m := x.cpu.external)
    (by decide : Reg.aqDb + 4 ≤ 0x2000) ((NicBar.Source.reg 0).value (view x))
  refine ⟨slot.before.live.core.priv,.slot slot hit (by decide),?_,
    _,slot.ram,fr.mono fun _ hp => hp.1⟩
  rw [slot.trigger hit]
  split
  · intro _ mem
    contradiction
  · intro u mem
    rw [List.mem_singleton.mp mem] <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem sentHead (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (edge : Edge e sig k x y o) (events : ∀ u ∈ o.mmioWrites, u.offset = Reg.aqDb) :
    x.nic.dev.adminHead ≤ y.nic.dev.adminHead := by
  obtain ⟨cpu,step,rfl,rfl⟩ := retired_iff.mp edge
  let a := raiseSignal (sig k) x
  have eq : a.nic = x.nic := (raised_fields _ _).1
  have pin' : a.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [eq,dma]
  have le := (DmaRun.boot_tick pin' (e.nicInput a.stepNum) (e.rxFrames a.stepNum)
    a.nic.dev cpu.external.ram (fun u h => by rw [events u h]; decide)).1
  rw [← eq]
  exact le

theorem SentState.step (old : SentState w e sig b k x) (hb : Booted pin w e b)
    (edge : Edge e sig k x y o) (s : Tick w e sig k x y o)
    (safe : Preserves e sig k x y o) :
    SentAt w e sig b k ∧ RunIngress.ServiceAt e (steppedWith e sig b k) ∧
      SentState w e sig b (k+1) y := by
  obtain ⟨head,j,p,f,packet⟩ := old
  obtain ⟨priv,_,events,source⟩ := sentEffects hb.1 edge s
  have silent : Tx.txDoorbellWrites o = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u h
    rw [events u h]
    decide
  have dma : x.nic.cfg.dma = c6iMetalLayout.nicDma := by
    have nic : (steppedWith e sig b k).nic = x.nic := (raised_fields _ _).1.trans
      (congrArg PlatformState.nic packet.actual)
    rw [← nic]
    exact (DmaRun.config hb sig k).1
  have next := packet.step (B := False) hb edge priv safe silent source fun _ _ eq =>
    packet.phase.prepareAdmin head (by rw [eq]; exact events)
  exact ⟨next.2.1,next.2.2,Nat.le_trans head (sentHead dma edge events),j,p,f,next.1⟩

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
