import Kernel.Proofs.IngressRunInterrupt
import Kernel.Proofs.RunServicePreserves
import Kernel.Proofs.UserAccessHoles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {a b x y : PlatformState} {k : Nat} {t u : BusCpu} {I : Invariant} {J : Strengthening}
  {p : Addr} {eff : Effect}

structure FilterStep (a : PlatformState) (t : BusCpu) : Prop where
  kernel : t.CPL = 0
  port : NoPort a.cpu.traceEventsRev t.traceEventsRev
  uart : t.external.writesRev = []
  stores : t.external.storesRev = [] ∨
    (t.external.storesRev.reverse.map Prod.fst).Perm (nmiFrameAddresses awsInterruptProfile)
  keep : Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p) a.cpu.external t.external.ram
  backed : PrivateBacked a.cpu.external → PrivateBacked t.external.ram

namespace FilterStep

omit [Kernel.Proofs.NetworkConfig] in
theorem read (h : Realizes (input e a) t eff)
    (priv : a.cpu.CPL = 0) (wr : eff.write = .none) : FilterStep a t := by
  have bus : t.external = (input e a).external := by rw [h.bus,wr]; rfl
  refine ⟨Eq.trans (congrArg (·.CPL) h.fixed) priv,h.port,?_,?_,?_,?_⟩
  · rw [bus]; rfl
  · exact .inl (by rw [bus]; rfl)
  · rw [bus]; exact .refl _
  · rw [bus]; exact id

omit [Kernel.Proofs.NetworkConfig] in
theorem push (priv : t.CPL = 0) (log : NoPort a.cpu.traceEventsRev t.traceEventsRev)
    (push : t.external = InterruptFrame.pushed a.cpu (input e a).external) : FilterStep a t := by
  refine ⟨priv,log,?_,.inr ?_,?_,?_⟩
  · rw [push,InterruptFrame.quiet]; rfl
  · rw [push]; exact InterruptFrame.stores _ _ rfl
  · rw [push]; exact InterruptFrame.frame a.cpu (input e a).external
  · intro h
    rw [push]
    exact h.pushed _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem runEntry (e : PlatformEnv) (a : PlatformState) :
    FilterStep a (RunNmi.enter (input e a)) :=
  push rfl ⟨["store","store","store","store","store","load","load","load","load"],rfl⟩
    (RunNmi.enter_bus e a)

omit [Kernel.Proofs.NetworkConfig] in
theorem journal (h : FilterStep a t) (bus : BusStep e a t) :
    storesAt e a = [] ∨
    ((storesAt e a).map Prod.fst).Perm (nmiFrameAddresses awsInterruptProfile) := by
  rw [bus.stores]
  rcases h.stores with none | perm
  · exact .inl (by rw [none]; rfl)
  · exact .inr perm

end FilterStep

omit [Kernel.Proofs.NetworkConfig] in
theorem frame_private (hit : NmiFrameBytes awsInterruptProfile p) : Excluded p := by
  refine .inr (.inl ⟨⟨?_,hit.2⟩,hit.1⟩)
  rw [InterruptFrame.inside] at hit
  change 0x1208000 ≤ p.toNat
  omega

theorem Reached.liveOutside (h : Reached I w e sig b k x)
    (live : Kernel.Proofs.Checked.LiveAcceptedRxByte (accept w) e sig b k p) :
    ¬ NmiFrameBytes awsInterruptProfile p := by
  obtain ⟨g,gen⟩ := live_iff.mp live
  obtain ⟨t,_,_,obs⟩ := retired_iff.mp (next_actual gen.delivery.retired)
  have hit := gen.delivery.2.2
  rw [obs] at hit
  let z := steppedWith e sig b g.time
  have writable : z.nic.cfg.writable p := Service.journal_support z.nic.cfg z.nic.dev
    t.external.ram (e.rxFrames z.stepNum) (e.nicInput z.stepNum)
    ⟨.payload g.pos g.id,p,g.value⟩ hit
  have cfg := DmaRun.config h.initial sig g.time
  unfold Ena.Config.writable Ena.Config.bar0Range at writable
  rw [cfg.1,cfg.2] at writable
  exact fun frame => InterruptFrame.off_nic h.initial.1 frame writable

theorem Context.filterEffects (h : Context I (Stage J) w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (a : FilterStep (raiseSignal (sig k) x) t) (d : FilterStep (raiseSignal (sig k) y) u)
    (next : let l := (complete e (raiseSignal (sig k) x) t).1
            let r := (complete (withRx e rx) (raiseSignal (sig k) y) u).1
            Together l r ∨ J w e rx sig b (k+1) l r) :
    Effects (Stage J) w e rx sig b k x y t u := by
  have fx := a.keep
  have fy := d.keep
  have ba := a.backed
  have bd := d.backed
  rw [(raised_fields (sig k) x).2.2.2.2.1] at fx ba
  rw [(raised_fields (sig k) y).2.2.2.2.1] at fy bd
  have cpu (p) (hp : ¬ Excluded p ∨ Kernel.Proofs.Checked.LiveAcceptedRxByte (accept w) e sig b k p) :
      RxPair.CpuByte x y t.external.ram u.external.ram p := by
    have sep : ¬ NmiFrameBytes awsInterruptProfile p :=
      hp.elim (fun outside hit => outside (frame_private hit)) h.left.liveOutside
    exact .inr ⟨fx p sep,fy p sep⟩
  have other : PrivateBacked y.cpu.external :=
    fun p hp => (h.pair.extra.backing p).mpr (pre p hp)
  have post := h.nextStage left right cpu (ba pre) (bd other) next
  refine h.effectsOfCpu left (fun p hp => (ba pre p hp).trans (bd other p hp).symm)
    cpu (a.kernel.trans d.kernel.symm) ?_
    (a.port.empty.1.trans d.port.empty.1.symm) (a.port.empty.2.trans d.port.empty.2.symm)
    (a.uart.trans d.uart.symm) post
  intro user
  exact absurd (a.kernel.symm.trans user) (by decide)

end Kernel.Proofs.Direct.RunIngress
