import Kernel.Proofs.HighCertPublic
import Kernel.Proofs.HighCertSlotWitness

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c : PlatformState} {o : StepObs} {x : View} {op : Form} {pc : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {s t u : BusCpu} {eff : Effect}

theorem replayKey {other : Uart.Bus} (hw : valid w) (safe : Protects w J)
    (h : Realizes s t eff) (j : Realizes {s with external := other} u eff)
    (r : residue t = residue u) (al : Allowed s.external.ram eff.write)
    (journal : Journal J eff.write)
    (same : Frame (fun p => ¬ w.inPayload 3 p) s.external.ram other.ram)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) :
    Replay (w.inPayload 3) t u other := by
  have wr := al.log s.external
  have wr' := al.log other
  refine ⟨⟨h.full j r,?_,?_⟩,?_,?_⟩
  · rw [h.bus,j.bus,wr.2,wr'.2,out]
  · rw [h.bus,j.bus,Write.projection,Write.projection]
    exact fun p hp => (Write.pair (z := eff.write) same p hp).symm
  · rw [j.bus,Write.projection]
    exact fun p hp => journal.frame hw safe _ p (.inr (.inl hp))
  · rw [h.bus,j.bus,wr.1,wr'.1,log]

theorem Origin.key (site : Origin D J x pc op) (hw : valid w)
    (safe : Protects w J) (pub : PublicAt w D x op)
    (cpu : letI : Bindings := bindAt e b; Input (input e b))
    (back : FlowCert.DmaBacked b.cpu.external)
    (vmx : b.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (ip : x.pc = pc) (same : Matches D x (view b)) (g : op.guard x)
    (actual : BusStep e b t) {y : PlatformState}
    (paired : StatesAgreeOutside (w.inPayload 3) b y) :
    ∃ u, BusStep e y u ∧ Replay (w.inPayload 3) t u (input e y).external := by
  letI : Bindings := bindAt e b
  obtain ⟨allowed,log,t',step,book,raw⟩ :=
    site.checked b.tsc rfl (input e b) cpu back vmx ip same g
  have uniq : t' = t := RunSecurity.bus_unique (e := e) (a := b) step actual
  subst t'
  let alt := (input e y).external
  let s := {input e b with external := alt}
  have fr : Frame (fun p => ¬ w.inPayload 3 p) b.cpu.external y.cpu.external :=
    fun p hp => (paired.2.2.2.2.2 p hp).symm
  have cpu' := cpu.alternate alt (fr.mono (outside_payload hw 3))
  have back' : FlowCert.DmaBacked y.cpu.external := by
    intro p hp
    have low := hp.bounds
    have out : ¬ w.inPayload 3 p := by rw [payload_iff hw]; omega
    rw [fr p out]
    exact back p hp
  obtain ⟨gy,eq⟩ := pub hw same g y.cpu.external fr
  have other : Origin D J (project s) pc op := site.change eq
  obtain ⟨_,_,u,step',book',raw'⟩ :=
    other.checked b.tsc rfl s cpu' back' vmx (same.pc.trans ip) (.refl _) gy
  have eval : ∀ sample, op.eval (project s) sample = op.eval x sample := eq
  rw [eval] at raw'
  refine ⟨u,?_,replayKey hw safe raw raw' (book.trans book'.symm) allowed log fr rfl rfl⟩
  unfold BusStep
  rw [← paired.2.2.1,← paired.2.2.2.2.1]
  exact step'

theorem Origin.privateStep (site : Origin D J x pc op) (hw : valid w)
    (safe : Protects w J) (pub : PublicAt w D x op)
    (cpu : letI : Bindings := bindAt e b; Input (input e b))
    (back : FlowCert.DmaBacked b.cpu.external)
    (vmx : b.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (ip : x.pc = pc) (same : Matches D x (view b)) (g : op.guard x)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (step : Kernel.Proofs.Checked.Platform.step e b = .next c o) : PrivateStep w e b c o := by
  obtain ⟨t,actual,rfl,rfl⟩ := retired_iff.mp step
  constructor
  intro y paired
  obtain ⟨u,hu,rel⟩ := site.key hw safe pub cpu back vmx ip same g actual paired
  obtain ⟨obs,post⟩ := Service.paired_key hw e paired dma bar
    rel.agree.cpu rel.agree.uart rel.agree.ram
  have cfg := congrArg NicState.cfg paired.1
  refine ⟨_,?_,post,?_,?_⟩
  · rw [obs]
    exact hu.retire
  · rw [actual.stores,hu.stores,rel.journal]
  · have hf : Frame (w.inPayload 3) y.cpu.external u.external.ram := rel.untouched
    exact hf.trans (device_frame_on hu.retire hu.ram
      (cfg ▸ dma) (cfg ▸ bar) (key_disjoint hw))

theorem Issued.protectedFrame (h : Issued J e b t eff) (hw : valid w)
    (safe : Protects w J) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : b.nic.cfg.mmioBase = w.nicMmioBase) (svc : Served w e b t c o) :
    Frame (Fixed w) b.cpu.external c.cpu.external := by
  have keep : Frame (Fixed w) b.cpu.external t.external.ram := by
    rw [h.ram]
    exact h.recorded.frame hw safe _
  exact keep.trans (device_frame_on svc.exactStep h.uniform.1.ram dma bar (fixed_disjoint hw))

theorem Witness.live [NetworkConfig] (h : Witness D J w e sig i b c o x pc op)
    (safe : Protects w J) (pub : PublicAt w D x op) : Live.Tracked w e sig i b c o := by
  obtain ⟨t,issued,svc⟩ := h.bus
  have a := h.ready.raise (sig i)
  have hw := a.cpu.world
  have same : Matches D x (view (raiseSignal (sig i) b)) := by rw [view_raise]; exact h.same
  have keep := issued.protectedFrame hw safe a.dma a.bar svc
  rw [(raised_fields (sig i) b).2.2.2.2.1] at keep
  refine ⟨svc.safe,h.site.privateStep hw safe pub (a.cpuInput h.clear) a.backed a.cpu.vmx
    h.ip same h.guard a.dma a.bar svc.exactStep,svc.noMmio,svc.quiet,svc.uart,
    keep,svc.precise,svc.cfg.trans (congrArg NicState.cfg (raised_fields (sig i) b).1),?_⟩
  intro delivered
  have free := (issued.ready a svc).cpu.free
  rw [delivered.2] at free
  contradiction

end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule HighCert.replayKey
slot_rule HighCert.Origin.key
slot_rule HighCert.Origin.privateStep
slot_rule HighCert.Issued.protectedFrame

theorem Witness.live [NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
    {b c : PlatformState} {o : StepObs} {x : View} {op : Form} {pc : Addr}
    {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (h : Witness D J w e sig i b c o x pc op)
    (safe : Protects w J) (pub : PublicAt w D x op) : Live.Tracked w e sig i b c o := by
  obtain ⟨t,issued,svc⟩ := h.bus
  have a := h.ready.raise (sig i)
  have same : Matches D x (view (raiseSignal (sig i) b)) := by rw [view_raise]; exact h.same
  have keep := issued.protectedFrame a.world safe a.dma a.bar svc
  rw [(raised_fields (sig i) b).2.2.2.2.1] at keep
  refine ⟨svc.safe,h.site.privateStep a.world safe pub (a.cpuInput h.clear) a.aperture a.vmx
    h.ip same h.guard a.dma a.bar svc.exactStep,svc.noMmio,svc.quiet,svc.uart,
    keep,svc.precise,svc.cfg.trans (congrArg NicState.cfg (raised_fields (sig i) b).1),?_⟩
  intro delivered
  have free := (issued.ready a svc).free
  rw [delivered.2] at free
  contradiction

end Kernel.Proofs.Direct.SlotModel.HighCert
