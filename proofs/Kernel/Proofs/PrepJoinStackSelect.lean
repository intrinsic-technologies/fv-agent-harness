import Kernel.Proofs.PrepJoinIssue
import Kernel.Proofs.PrepJoinSegment
import Kernel.Proofs.PrepJoinShadow
import Kernel.Proofs.PrepJoinEarlySites
import Kernel.Proofs.DirectRegs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s u : GrubBoot.State} {cpu : RamState}

def stackStep (s : GrubBoot.State) : GrubBoot.State :=
  ⟨Seg.stackResult s.cpu,s.pci,s.index + 1⟩

def unblocked (s : GrubBoot.State) : GrubBoot.State := {s with cpu := Shadow.clear s.cpu}

def xorStep (s : GrubBoot.State) : GrubBoot.State :=
  ⟨Shadow.result s.cpu,s.pci,s.index + 1⟩

def setStack (t : X86.State Unit) : X86.State Unit :=
  {t with
    SS := DescriptorRead.kss
    Event_Blocked := {t.Event_Blocked with MOVSS_BLOCKING := false}}

omit [Kernel.Proofs.NetworkConfig] in
theorem setStack_eq (ss : z.SS = DescriptorRead.kss)
    (off : z.Event_Blocked.MOVSS_BLOCKING = false) : setStack z = z := by
  unfold setStack
  rw [← ss,← off]

theorem stack_ip (h : PrepCert.Boundary e hw cpu) (ip : cpu.RIP = 0x2001de) :
    (Seg.stackResult cpu).RIP = 0x2001e0 := by
  change (if !false && !cpu.Repeat_String_Operation && !cpu.«MSRLIST::In_Process» then
    BitVec.add cpu.RIP 2#64 else cpu.RIP) = _
  rw [show cpu.Repeat_String_Operation = false from h.run.repeatClear,
    show cpu.«MSRLIST::In_Process» = false from h.run.msr,ip]
  rfl

theorem stack_ready (h : Ready w l orig e hw z s) (ip : s.cpu.RIP = 0x2001de) :
    Ready w l orig e hw z (unblocked (stackStep s)) := by
  have eq : fixedPart (Shadow.clear (Seg.stackResult s.cpu)) = fixedPart s.cpu :=
    setStack_eq (z := fixedPart s.cpu) h.ctx.ss h.boundary.run.movss
  have stable : stablePart (Shadow.clear (Seg.stackResult s.cpu)) = z := by
    change setStack (beforeFetch (stablePart s.cpu)) = z
    rw [show beforeFetch (stablePart s.cpu) = stablePart s.cpu by rw [h.stable,h.fetch]]
    exact (setStack_eq (z := stablePart s.cpu) h.ctx.ss h.boundary.run.movss).trans h.stable
  refine ⟨h.boundary.advance eq h.boundary.code (Frame.refl _),
    h.ctx.transfer eq (Frame.refl _) (Frame.refl _) h.ctx.rsp,
    ⟨h.safe.ring,?_,h.safe.ram⟩,stable,h.fetch,h.returned,h.vector,h.pci,h.upper,h.bank,h.df,h.flags⟩
  change inText (Seg.stackResult s.cpu).RIP
  rw [stack_ip h.boundary ip]
  exact Shadow.encoded.1

omit [Kernel.Proofs.NetworkConfig] in
theorem raw_core {inst : Bindings} (h : PrepRam.Core inst (Shadow.clear cpu)) :
    PrepRam.Core inst cpu := by
  have m := h.machine
  exact ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    h.cs,h.priv,h.debug,h.seg,h.stack,h.root,h.tables⟩

theorem blocked_xor (hb : PrepCert.Boundary e hw (Shadow.clear cpu))
    (ip : cpu.RIP = 0x2001e0) (on : cpu.Event_Blocked.MOVSS_BLOCKING = true)
    (pci : Pci) (k : Nat) :
    letI := GrubBoot.bindings e hw pci k
    X86.Machine.step cpu = some (.next (Shadow.result cpu)) := by
  letI inst := GrubBoot.bindings e hw pci k
  have m := raw_core (hb.atTime pci k)
  have q := hb.run
  have c : CpuReady cpu := ⟨m.cs ▸ kcs_flat,⟨m.machine.lme,m.machine.lma⟩,
    by rw [m.machine.cr4]; exact ⟨rfl,rfl⟩,⟨m.debug⟩,hb.aet⟩
  have core : ReadyToStepCore (Shadow.neutral (Shadow.clear cpu)) :=
    ⟨c.cs,c.efer.lma,c.cr4,c.debug,c.aet,rfl,q.active,q.sti,q.movss,q.singleStep,
      q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf⟩
  have f := m.machine.env.features cpu
  exact Shadow.step cpu core c ⟨f _,f _,f _,f _,f _,f _⟩ m on hb.event q.repeatClear
    (PrepRam.encodedAt hb.code (by rw [ip]; exact Shadow.encoded))
    (by rw [ip,PrepRam.limit]; decide)

theorem xor_realizes (hb : PrepCert.Boundary e hw (Shadow.clear cpu)) :
    PrepCert.Realizes (Shadow.clear cpu) (Shadow.result cpu)
      ((Form.xor32 0xc0).eval (PrepCert.project (Shadow.clear cpu)) (PrepCert.sampleAt cpu 2 0)) := by
  refine ⟨?_,?_,rfl,rfl,rfl,.same⟩
  · exact fixedPart_afterStep_writeOutputs (Shadow.clear cpu) 2 (n := 32) 0
      (fun t => xorSpec (oracleBit t.oracle) ((Operand.reg 0).read t)
        ((Operand.reg 0).read t)) 1 (BitVec.add cpu.RIP 2#64)
  · change (if !false && !cpu.Repeat_String_Operation && !cpu.«MSRLIST::In_Process» then
      BitVec.add cpu.RIP 2#64 else cpu.RIP) = BitVec.add cpu.RIP 2#64
    rw [show cpu.Repeat_String_Operation = false from hb.run.repeatClear,
      show cpu.«MSRLIST::In_Process» = false from hb.run.msr]
    rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem ip2001e0 : Site 0x2001e0 (Form.xor32 0xc0) :=
  ⟨Run.ofVerified (PrepCert.Form.xor32_ok _ rfl) Shadow.encoded,by decide,
    ⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,fun _ _ => rsp_set (by decide),
    local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by prep_df⟩

theorem xor_ready (h : Ready w l orig e hw z (unblocked s)) (ip : s.cpu.RIP = 0x2001e0) :
    Ready w l orig e hw z (xorStep s) ∧ (xorStep s).cpu.RIP = 0x2001e2 ∧
      (xorStep s).cpu.GPR[0] = 0 := by
  have rt := xor_realizes (cpu := s.cpu) h.boundary
  have dest : ((Form.xor32 0xc0).eval (PrepCert.project (Shadow.clear s.cpu))
      (PrepCert.sampleAt s.cpu 2 0)).pc = 0x2001e2 := by
    change BitVec.add s.cpu.RIP 2#64 = _
    rw [ip]
    rfl
  refine ⟨h.advance ip2001e0 (PrepCert.sampleAt s.cpu 2 0) rfl rfl rt ?_ trivial,
    rt.pc.trans dest,?_⟩
  · change inText ((Form.xor32 0xc0).eval (PrepCert.project (Shadow.clear s.cpu))
      (PrepCert.sampleAt s.cpu 2 0)).pc
    rw [dest]
    unfold inText
    decide
  · change (Shadow.result s.cpu).GPR[0] = 0
    rw [rt.regs]
    direct_regs [Form.xor32]

structure Blocked (w : InitialWorld) (l : Loader) (orig : Ram) (e : PlatformEnv)
    (hw : Hardware) (z : X86.State Unit) (m : Ram) (s : GrubBoot.State) : Prop where
  ready : Ready w l orig e hw z (unblocked s)
  on : s.cpu.Event_Blocked.MOVSS_BLOCKING = true
  ip : s.cpu.RIP = 0x2001e0
  frame : Frame (fun p => ¬ PrepNmi.Scratch true p) m s.cpu.external

theorem loadSS (he : EnvValid c6iMetalLayout e) (h : Ready w l orig e hw z s)
    (ip : s.cpu.RIP = 0x2001de) (ax : s.cpu.GPR[0].setWidth 16 = 0x10) :
    Stage e hw (PrepPlan.Safe w l orig) s (Blocked w l orig e hw z s.cpu.external) := by
  apply h.interruptible he (by unfold terminal; rw [ip]; decide)
  intro u hu same a clear
  letI := GrubBoot.bindings e hw u.pci u.index
  have r := hu.raise a
  have pc : (raised a u).cpu.RIP = 0x2001de := by
    rcases a with _ | (_ | _) <;> exact same.pc.trans ip
  have regs : (raised a u).cpu.GPR = s.cpu.GPR := by
    rcases a with _ | (_ | _) <;> exact same.regs
  have step := Seg.movSS (r.boundary.armed u.pci u.index clear) r.boundary.code r.ctx pc
    (by rw [regs]; exact ax)
  have live : terminal u = false := by
    unfold terminal
    rw [show u.cpu.RIP = 0x2001de from same.pc.trans ip]
    decide
  have log : NoPort u.cpu.traceEventsRev (stackStep (raised a u)).cpu.traceEventsRev := by
    rw [← PrepPlan.raised_trace a u.cpu]
    exact .memory "load"
  have k := stack_ready r pc
  refine ⟨stackStep (raised a u),PrepPlan.Move.noPort live step log.empty.1 log.empty.2,
    ⟨k.safe.ring,k.safe.text,k.safe.ram⟩,k,rfl,stack_ip r.boundary pc,?_⟩
  rcases a with _ | (_ | _) <;> exact same.mem

theorem Blocked.run {m : Ram} (b : Blocked w l orig e hw z m s) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Ready w l orig e hw z t ∧ t.cpu.RIP = 0x2001e2 ∧ t.cpu.GPR[0] = 0 ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) m t.cpu.external) := by
  have safe := b.ready.safe
  refine Stage.step ⟨safe.ring,safe.text,safe.ram⟩ ?_
  intro a
  have ha : Ready w l orig e hw z (unblocked (raised a s)) := by
    have hu := b.ready.raise a
    rcases a with _ | (_ | _) <;> exact hu
  have pc : (raised a s).cpu.RIP = 0x2001e0 := by rcases a with _ | (_ | _) <;> exact b.ip
  have on : (raised a s).cpu.Event_Blocked.MOVSS_BLOCKING = true := by
    rcases a with _ | (_ | _) <;> exact b.on
  have step := blocked_xor (cpu := (raised a s).cpu) ha.boundary pc on s.pci s.index
  have live : terminal s = false := by unfold terminal; rw [b.ip]; decide
  have log : NoPort s.cpu.traceEventsRev (xorStep (raised a s)).cpu.traceEventsRev := by
    rw [← PrepPlan.raised_trace a s.cpu]
    exact .same
  obtain ⟨k,dest,zero⟩ := xor_ready ha pc
  refine ⟨xorStep (raised a s),PrepPlan.Move.noPort live step log.empty.1 log.empty.2,
    k.safe,k,dest,zero,?_⟩
  rcases a with _ | (_ | _) <;> exact b.frame

theorem selectStack (he : EnvValid c6iMetalLayout e) (h : Ready w l orig e hw z s)
    (ip : s.cpu.RIP = 0x2001da) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Ready w l orig e hw z t ∧ t.cpu.RIP = 0x2001e2 ∧ t.cpu.GPR[0] = 0 ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) s.cpu.external t.cpu.external) := by
  refine (h.issue he ip2001da ip trivial (fun _ => ⟨?_,trivial⟩)).bind ?_
  · change inText (BitVec.add s.cpu.RIP 4#64)
    rw [ip]
    unfold inText; decide
  rintro u ⟨hu,q,m⟩
  have pc : u.cpu.RIP = 0x2001de := by
    refine m.pc.trans ?_
    change BitVec.add s.cpu.RIP 4#64 = _
    rw [ip]
    rfl
  have ax : u.cpu.GPR[0].setWidth 16 = 0x10 := by
    have regs : u.cpu.GPR = ((Selectors.movAx 0x10).eval (PrepCert.project s.cpu) q).regs := m.regs
    rw [regs]
    exact Selectors.movAx_value _ _ _
  apply (loadSS he hu pc ax).bind
  intro v b
  apply b.run.weaken
  rintro t ⟨ready,dest,zero,frame⟩
  exact ⟨ready,dest,zero,m.mem.trans frame⟩

end Kernel.Proofs.Direct.PrepJoin.Early
