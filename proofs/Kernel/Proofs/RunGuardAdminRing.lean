import Kernel.Proofs.FlowCertNoticeNotify
import Kernel.Proofs.FlowCertAdminHandle
import Kernel.Proofs.DmaRunPollEarly
import Kernel.Proofs.NicBarControlTail
import Kernel.Proofs.NicBarEventBytes

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions FlowCert NicBar
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState}
  {k : Nat} {o : StepObs} {cfg : Ena.Config} {m : Ram}

theorem earlyNotice (s : Kernel.Proofs.Checked.Ena.Step cfg m) (u : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (poll : DmaRun.EarlyPoll cfg s.nic s.ram) :
    NicAdmin.Early (serviceControl s u).nic ∧ Notice s.nic.adminHead s (serviceControl s u) := by
  have early := poll.early
  rw [control_split,show readPhase s u = s by simp only [readPhase,early.read]]
  have admin : NicAdmin.Early (NicBar.adminPhase s u).nic ∧
      Notice s.nic.adminHead s (NicBar.adminPhase s u) := by
    unfold NicBar.adminPhase
    split
    · rename_i n live
      split
      · have next := poll.single n live
        obtain ⟨head,bytes⟩ := poll.pending (by simp [live])
        rw [next]
        let t := withCtrl s {s.nic.ctrl with adminTail := none}
        have et : NicAdmin.Early t.nic :=
          ⟨early.read,early.tx,early.rx,early.tail,early.pending,early.pool,early.credit,
            early.openAQ,early.extra,early.fresh,early.configured,early.empty,early.host⟩
        have initial : Notice s.nic.adminHead s t :=
          ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
        exact ⟨(NicAdmin.Early.notify (s := t) dma poll.admin et head bytes u).early,
          initial.trans (FlowCert.notice t u dma poll.admin rfl (Nat.lt_trans head (by decide)))⟩
      · exact ⟨early,.refl _ _⟩
    · exact ⟨early,.refl _ _⟩
  rw [eventSuffix,offerEvent_disabled _ u (.inr admin.1.configured)]
  simp only [sendEvent,admin.1.empty]
  exact admin

theorem earlyRing (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (s : Kernel.Proofs.Checked.Ena.Step x.nic.cfg m)
    (handled : o.mmioWrites.foldl handle (beginStep x.nic.cfg x.nic.dev m) = s)
    (poll : DmaRun.EarlyPoll x.nic.cfg s.nic s.ram)
    (ring : EventRing s.nic s.ram 0 false) : EventRing y.nic.dev y.cpu.external 0 false := by
  let u := e.nicInput (raiseSignal (sig k) x).stepNum
  obtain ⟨done,kept⟩ := earlyNotice s u dma poll
  have raised := (raised_fields (sig k) x).1
  have ctrl := control_tail edge ret (by rw [raised]; exact dma)
  rw [raised,handled] at ctrl
  have tail := ctrl done.tail done.pending (.inl (.empty done.pool done.rx))
  exact tail.ring (kept.ring ring)

private theorem bellControl (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : UInt32) :
    Frame ControlMem s.ram (handle s ⟨Reg.aqDb,v⟩).ram := by
  have keep := control_write s sentinel.toNat (off := Reg.aqDb) (by unfold OtherWord; decide)
  simp only [handle,show (Reg.aqDb == Reg.devCtl) = false by decide,
    show (Reg.aqDb == Reg.mmioRead) = false by decide,beq_self_eq_true,
    Bool.false_eq_true,ite_false,ite_true]
  repeat' split
  all_goals exact keep

theorem bellPage (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : UInt32) :
    Frame EventPage s.ram (handle s ⟨Reg.aqDb,v⟩).ram :=
  (bellControl s v).mono fun _ hp => .inr (.inr hp)

theorem earlyBellRing (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (v : UInt32)
    (event : o.mmioWrites = [⟨Reg.aqDb,v⟩]) (value : v.toNat = x.nic.dev.adminHead+1)
    (early : NicAdmin.Early x.nic.dev) (head : x.nic.dev.adminHead < 3)
    (run : x.nic.dev.resetting = false) (free : x.nic.dev.ctrl.adminTail = none)
    (regs : AdminRegs x.nic.cfg m)
    (bytes : NicAdmin.AqBytes m x.nic.dev.adminHead (NicAdmin.earlyWire x.nic.dev.adminHead))
    (ring : EventRing x.nic.dev m 0 false) : EventRing y.nic.dev y.cpu.external 0 false := by
  let s := beginStep x.nic.cfg x.nic.dev m
  let a := handle s ⟨Reg.aqDb,v⟩
  obtain ⟨arm,ar⟩ := adminHandle s v run free regs early.openAQ
  change a.nic = armAdmin x.nic.dev v.toNat at arm
  refine earlyRing edge ret dma a (by rw [event]; rfl) ?_ ?_
  · rw [arm]
    refine ⟨ar,?_,?_,?_⟩
    · intro n hit
      exact (Option.some.inj hit).symm.trans value
    · exact ⟨early.read,early.tx,early.rx,early.tail,early.pending,early.pool,early.credit,
        early.openAQ,early.extra,early.fresh,early.configured,early.empty,early.host⟩
    intro _
    refine ⟨head,bytes.frame (by omega) ?_⟩
    refine (bellControl s v).mono fun _ hp => .inr (.inl ?_)
    unfold Window enaAqBase enaDmaBase at hp
    unfold Window
    omega
  · rw [arm]
    exact ring.transport rfl rfl rfl rfl (bellPage s v)

end Kernel.Proofs.Direct.RunGuardCold
