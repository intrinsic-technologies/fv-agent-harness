import Kernel.Proofs.FlowCertService
import Kernel.Proofs.FlowCertPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

inductive Evidence (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check
  | ordinary {i b c o n x Q} : Live.Ready w e b → DmaBacked b.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig i) b) → DmaCert (n+1) x Q → Matches x (view b) →
      Evidence w e sig i b c o
  | enter {i b d c o r} : Nmi.LiveRoundTrip w e sig i b d c o r → Evidence w e sig i b d o
  | leave {i b d c o r} : Nmi.LiveRoundTrip w e sig i b d c o r → Evidence w e sig (i+1) d c r

structure Tracked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  live : Live.Tracked w e sig i b c o
  ring : b.cpu.CPL = 0
  evidence : Evidence w e sig i b c o

structure Phase (w : InitialWorld) where
  pre : PlatformState → Prop
  kept : Addr → Prop
  scratch : ∀ p, kept p → ¬ NmiFrameBytes awsInterruptProfile p
  raise : ∀ {b}, pre b → ∀ s, pre (raiseSignal s b)
  tick : ∀ {e b t c o}, pre b → BusStep e b t → Nmi.LiveServiced w e b t c o →
    Frame b.nic.cfg.bar0Range.contains b.cpu.external t.external.ram →
    pre c ∧ Frame kept t.external.ram c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {b c d : PlatformState} {o r : StepObs}
variable {t : BusCpu} {sig : SignalSchedule} {i : Nat} {stage : Phase w}

structure Reset (start b : PlatformState) : Prop where
  ready : DmaCold.Ready b
  nic : b.nic = start.nic
  cursor : b.rxCursor = start.rxCursor

def reset (w : InitialWorld) (start : PlatformState) : Phase w where
  pre := Reset start
  kept p := ¬ NmiFrameBytes awsInterruptProfile p
  scratch _ hp := hp
  raise := by
    intro b h s
    exact ⟨h.ready.raise s,(raised_fields s b).1.trans h.nic,
      (raised_fields s b).2.2.2.1.trans h.cursor⟩
  tick := by
    intro e b t c o h step svc bar
    obtain ⟨u,hu,rfl,rfl⟩ := retired_iff.mp svc.exactStep
    have eq := RunSecurity.bus_unique hu step
    subst u
    have out := DmaCold.tickBar h.ready step bar
    exact ⟨⟨out.ready,out.nic.trans h.nic,out.cursor.trans h.cursor⟩,out.frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem backedAfter (svc : Nmi.LiveServiced w e b t c o) (step : BusStep e b t)
    (back : DmaBacked t.external.ram) : DmaBacked c.cpu.external := by
  obtain ⟨u,hu,rfl,rfl⟩ := retired_iff.mp svc.exactStep
  have eq := RunSecurity.bus_unique hu step
  subst u
  exact DmaBacked.complete (t := t) back e b

theorem phasePause (h : Live.Ready w e b) (pre : stage.pre b) (back : DmaBacked b.cpu.external)
    (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Resume.Detour e sig (Tracked w e sig) i b (i+2) c ∧ stage.pre c ∧
    DmaBacked c.cpu.external ∧ Frame stage.kept b.cpu.external c.cpu.external := by
  have save := Nmi.enter_frame e (raiseSignal (sig i) b)
  have bar := Service.bar_support h.cpu.world (raiseSignal (sig i) b).nic.cfg
    (save.mono fun _ dev hit => InterruptFrame.off_nic h.cpu.world hit dev)
  obtain ⟨mid,f⟩ := stage.tick (stage.raise pre _) trip.uniformEnter.1 trip.enter bar
  obtain ⟨post,g⟩ := stage.tick (stage.raise mid _) trip.uniformLeave.1 trip.leave (Frame.refl _)
  have sp := save.mono stage.scratch
  have saved : DmaBacked (Nmi.deliveryCpu e sig i b).external.ram := by
    intro p hp
    rw [save p (fun hit => InterruptFrame.off_nic h.cpu.world hit (.inl hp)),
      (raised_fields (sig i) b).2.2.2.2.1]
    exact back p hp
  have after := backedAfter trip.enter trip.uniformEnter.1 saved
  have eq : (Nmi.restoreCpu e sig i b d).external.ram = d.cpu.external :=
    (raised_fields (sig (i+1)) d).2.2.2.2.1
  have final := backedAfter trip.leave trip.uniformLeave.1 (eq.symm ▸ after)
  have ring : d.cpu.CPL = 0 := by rw [trip.enter.cpu]; exact trip.raised.core.priv
  rw [(raised_fields (sig i) b).2.2.2.2.1] at sp
  rw [eq] at g
  exact ⟨trip.trip.detour ⟨.enter trip,h.cpu.core.priv,.enter trip⟩
    ⟨.leave trip,ring,.leave trip⟩,post,final,sp.trans (f.trans g)⟩

end Kernel.Proofs.Direct.FlowCert
