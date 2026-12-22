import Kernel.Proofs.UserRunSaved
import Kernel.Proofs.TrapLandingPlan
import Kernel.Proofs.SlotModelTrapCert

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure Context (w : InitialWorld) (e : PlatformEnv) (c : PlatformState) : Prop where
  world : valid w
  env : EnvValid c6iMetalLayout e
  code : Immutable c.cpu.external
  present : Present c.cpu.external
  precise : Service.Precise w c
  dma : c.nic.cfg.dma = c6iMetalLayout.nicDma
  bar : c.nic.cfg.mmioBase = w.nicMmioBase

variable {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {c : PlatformState}

theorem Context.ofAt {I : Invariant} {sig : SignalSchedule} {k : Nat} {b : PlatformState}
    (p : RunSecurity.At I w e sig b k c) (present : Present c.cpu.external)
    (precise : Service.Precise w c) : Context w e c :=
  ⟨p.boot.1,p.boot.2.1,(boot_immutable p.boot).frame (p.intact.frame.mono fun _ hp => .inl hp),
    present,precise,(congrArg (·.dma) p.cfg).trans (entry p.boot).dma,
    (congrArg (·.mmioBase) p.cfg).trans (entry p.boot).bar⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem core_normalized (h : UserRun.Trap i c) (he : EnvValid c6iMetalLayout e) (tick : Nat) :
    Direct.Schedule.SlotCore (mkStepBindings e.staticBindings tick) (input e (normalized c)) :=
  let s := h.atTime he tick
  let m := s.machine
  ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    s.cs,s.code,s.mode,s.rpl,s.priv,s.debug,s.seg,s.mapping,s.stack⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem core_tick (h : UserRun.Trap i c) (he : EnvValid c6iMetalLayout e) (tick : Addr) :
    Direct.Schedule.SlotCore (mkStepBindings e.staticBindings tick) (input e (normalized c)) := by
  have m := core_normalized h he tick.toNat
  change Direct.Schedule.SlotCore (mkStepBindings e.staticBindings (BitVec.ofNat 64 tick.toNat))
    (input e (normalized c)) at m
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at m
  exact m

theorem Context.ready (ctx : Context w e c) (h : UserRun.Trap i c) :
    Ready w e (normalized c) :=
  let ts := h.tables e
  ⟨⟨ctx.world,ctx.code,ctx.present,h.run,h.aet,h.masked,h.free,h.vmx,h.event,
    ⟨ts.gdtr,ts.idtr,ts.tr,ts.ldtr,ts.installed⟩,h.memory.nmi,h.nt,h.vm,
    ⟨ctx.precise.dma,ctx.precise.ready⟩,ctx.dma,ctx.bar⟩,core_tick h ctx.env⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem segments (h : UserRun.Trap i c) : Trap.Segments (normalized c) := by
  rcases h.ss with kernel | null
  · exact .inl (.kernel h.cs kernel)
  · exact .inr ⟨h.cs,null⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding
