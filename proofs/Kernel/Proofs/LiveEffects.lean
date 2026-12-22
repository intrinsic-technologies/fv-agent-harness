import Kernel.Proofs.LiveCertificateReady
import Kernel.Proofs.RunSecurityBus

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Live
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i j : Nat} {a b c : PlatformState} {t u : BusCpu} {o : StepObs}

structure Retirement (e : PlatformEnv) (a : PlatformState) (t : BusCpu)
    (c : PlatformState) (o : StepObs) : Prop where
  bus : BusStep e a t
  result : complete e a t = (c,o)
  retired : retiredMemory e a = some t.external.ram
  stores : storesAt e a = t.external.storesRev.reverse
  uart : o.uartWrites = t.external.writesRev.reverse
  portReads : o.portReads = extractNewPortReads a.cpu.traceEventsRev.length t.traceEventsRev
  portWrites : o.portWrites = extractNewPortWrites a.cpu.traceEventsRev.length t.traceEventsRev
  mmio : o.mmioWrites = Kernel.Proofs.Checked.Ena.barEvents a.nic.cfg t.external.ram
  nic : c.nic = (RunSecurity.service e a t.external.ram).nic
  tx : o.txFrames = (RunSecurity.service e a t.external.ram).tx
  rx : o.rxFrames = (RunSecurity.service e a t.external.ram).rx
  journal : o.deviceJournal = Kernel.Proofs.Checked.Platform.deviceJournal e a t.external.ram
  ram : c.cpu.external = Ena.replayWrites t.external.ram o.deviceJournal
  frame : Frame (fun p => ¬ a.nic.cfg.deviceWritable p) t.external.ram c.cpu.external
  cpu : c.cpu = {t with external := c.cpu.external}
  cursor : c.rxCursor = a.rxCursor + o.rxFrames.length
  time : c.tsc = tscAfter e a 1
  index : c.stepNum = a.stepNum + 1
  cfg : c.nic.cfg = a.nic.cfg

structure EffectStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  safe : Ring0StepSafe e (raiseSignal (sig i) b)
  privateStep : PrivateStep w e (raiseSignal (sig i) b) c o
  frame : Frame (Fixed w) b.cpu.external c.cpu.external
  precise : Service.Precise w c
  cfg : c.nic.cfg = b.nic.cfg
  round : Resume.Delivered b c → ∃ z r, Resume.RoundTrip w e sig i b c z o r
  retirement : ∃ t, Retirement e (raiseSignal (sig i) b) t c o

omit [Kernel.Proofs.NetworkConfig] in
theorem Retirement.ofBus (bus : BusStep e a t) :
    Retirement e a t (complete e a t).1 (complete e a t).2 :=
  ⟨bus,rfl,bus.ram,bus.stores,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    RunSecurity.service_ram e a t,
    ena_frame a.nic.cfg a.nic.dev t.external.ram (e.rxFrames a.stepNum) (e.nicInput a.stepNum),
    rfl,rfl,rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Retirement.ofStep (step : Kernel.Proofs.Checked.Platform.step e a = .next c o) :
    ∃ t, Retirement e a t c o := by
  obtain ⟨u,hu,rfl,rfl⟩ := retired_iff.mp step
  exact ⟨u,.ofBus hu⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Retirement.step (h : Retirement e a t c o) : Kernel.Proofs.Checked.Platform.step e a = .next c o := by
  rw [h.bus.retire,h.result]

omit [Kernel.Proofs.NetworkConfig] in
theorem EffectStep.edge (h : EffectStep w e sig i b c o) : Edge e sig i b c o := by
  obtain ⟨t,ret⟩ := h.retirement
  exact ret.step

omit [Kernel.Proofs.NetworkConfig] in
theorem EffectStep.ofEdge (edge : Edge e sig i b c o)
    (safe : Ring0StepSafe e (raiseSignal (sig i) b))
    (privateStep : PrivateStep w e (raiseSignal (sig i) b) c o)
    (frame : Frame (Fixed w) b.cpu.external c.cpu.external)
    (precise : Service.Precise w c)
    (round : Resume.Delivered b c → ∃ z r, Resume.RoundTrip w e sig i b c z o r) :
    EffectStep w e sig i b c o :=
  ⟨safe,privateStep,frame,precise,edge.timing.2.2.1,round,Retirement.ofStep edge⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Tracked.edge (h : Tracked w e sig i b c o) : Edge e sig i b c o := by
  let a := raiseSignal (sig i) b
  have self : StatesAgreeOutside (w.inPayload 3) a a :=
    ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  cases h.fileStep with
  | service _ _ step => exact step
  | independent replay =>
    obtain ⟨z,step,out,_,keep⟩ := replay.paired a self
    have ram : c.cpu.external = z.cpu.external := by
      apply Std.ExtHashMap.ext_getElem?
      intro p
      by_cases key : w.inPayload 3 p
      · change peek c.cpu.external p = peek z.cpu.external p
        rw [h.frame p (.inr (.inl key)),keep p key]
        exact congrArg (fun m => peek m p) (raised_fields (sig i) b).2.2.2.2.1.symm
      · exact out.2.2.2.2.2 p key
    have eq : c = z := by
      have full := states_of_mem out
      rw [← ram] at full
      exact full
    exact eq.symm ▸ step

theorem EffectStep.ofBus (ready : Ready w e b)
    (bus : BusStep e (raiseSignal (sig i) b) t) (ring : t.CPL = 0 ∨ t.CPL = 3)
    (privateStep : PrivateStep w e (raiseSignal (sig i) b)
      (complete e (raiseSignal (sig i) b) t).1 (complete e (raiseSignal (sig i) b) t).2)
    (fixed : Frame (Fixed w) b.cpu.external t.external.ram)
    (tail : Service.Shadow.Coherent b.nic.cfg t.external.ram Ena.Reg.acqTail)
    (round : Resume.Delivered b (complete e (raiseSignal (sig i) b) t).1 →
      ∃ z r, Resume.RoundTrip w e sig i b (complete e (raiseSignal (sig i) b) t).1 z
        (complete e (raiseSignal (sig i) b) t).2 r) :
    EffectStep w e sig i b (complete e (raiseSignal (sig i) b) t).1
      (complete e (raiseSignal (sig i) b) t).2 := by
  have raised := ready.raise (sig i)
  have cs : (raiseSignal (sig i) b).cpu.CS = kcs := raised.cpu.core.cs
  have coherent : Service.Shadow.Coherent (raiseSignal (sig i) b).nic.cfg
      t.external.ram Ena.Reg.acqTail := by
    rw [(raised_fields (sig i) b).1]
    exact tail
  have frame := device_frame_on bus.retire bus.ram raised.dma raised.bar
    (fixed_disjoint ready.cpu.world)
  have post := Service.after_mmio (e := e) (t := t) ready.cpu.world raised.precise.dma coherent
  exact ofEdge bus.retire (bus.safe (by rw [cs]; rfl) ring)
    privateStep (fixed.trans frame) post.2 round

theorem EffectStep.ofBusFree (ready : Ready w e b)
    (bus : BusStep e (raiseSignal (sig i) b) t) (ring : t.CPL = 0 ∨ t.CPL = 3)
    (privateStep : PrivateStep w e (raiseSignal (sig i) b)
      (complete e (raiseSignal (sig i) b) t).1 (complete e (raiseSignal (sig i) b) t).2)
    (fixed : Frame (Fixed w) b.cpu.external t.external.ram)
    (tail : Service.Shadow.Coherent b.nic.cfg t.external.ram Ena.Reg.acqTail)
    (free : t.Event_Blocked.NMI_BLOCKED = false) :
    EffectStep w e sig i b (complete e (raiseSignal (sig i) b) t).1
      (complete e (raiseSignal (sig i) b) t).2 :=
  ofBus ready bus ring privateStep fixed tail fun delivered =>
    Bool.noConfusion (free.symm.trans delivered.2)

omit [Kernel.Proofs.NetworkConfig] in
theorem EffectStep.rearmed (h : EffectStep w e sig i b c o) :
    Service.Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external := by
  obtain ⟨t,_,rfl,_⟩ := retired_iff.mp h.edge
  exact Service.rearmed _ _ t

omit [Kernel.Proofs.NetworkConfig] in
theorem EffectStep.tail (h : EffectStep w e sig i b c o) (world : valid w) :
    Service.Tail w c :=
  Service.Shadow.Correct.tail world ⟨h.precise.ready,h.rearmed.current⟩

end Kernel.Proofs.Direct.Live
