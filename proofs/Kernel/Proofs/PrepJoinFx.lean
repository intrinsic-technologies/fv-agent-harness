import Kernel.Proofs.FxStateInit
import Kernel.Proofs.PrepCertLoader
import Kernel.Proofs.PrepMsr

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin.Fp
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {s t u : GrubBoot.State} {cpu : RamState} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem ip200335 : PrepCert.Site 0x200335 (PrepCert.Form.call 0x7186) :=
  ⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by intro x q; rfl⟩

def target (x : View) : View :=
  ⟨0x2074c0,x.put 4 0x123fff8,x.flags,memStore x.ram 0x123fff8 (0x20033a#64)⟩

def returned (x : View) : View := {target x with pc := 0x2074c4}

omit [Kernel.Proofs.NetworkConfig] in
theorem call (bank : Backed x.ram ⟨0x100000,0x3ff00000⟩)
    (ip : x.pc = 0x200335) (sp : x.regs[4] = 0x1240000) :
    PrepCert.Cert w l 1 x (fun y => y = target x) := by
  have slot : x.sp - 8 = 0x123fff8 := by
    change x.regs[4] - 8 = _
    rw [sp]
    rfl
  refine PrepCert.Cert.call ip200335 0x2074c0 0x20033a rfl rfl
    (by unfold inText; decide) ip ?_ ?_ (.done ?_)
  · rw [slot]
    exact PrepRam.stack_store bank (by decide) (by decide)
  · rw [slot]
    exact PrepRam.stack_permit _ (by decide) (by decide)
  · rw [slot]
    rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem core {inst : Bindings} (h : PrepRam.Core inst cpu) :
    PrepRam.Core inst (FxState.initResult cpu) := by
  have m := h.machine
  exact ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    h.cs,h.priv,h.debug,h.seg,h.stack,h.root,h.tables⟩

theorem boundary (h : PrepCert.Boundary e hw cpu) :
    PrepCert.Boundary e hw (FxState.initResult cpu) := by
  have q := h.run
  exact ⟨h.code,fun p k => core (h.atTime p k),
    ⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
      rfl,q.msr⟩,h.aet,h.masked,h.free,h.vmx,h.event⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem context (c : PrepNmi.Context false cpu) :
    PrepNmi.Context false (FxState.initResult cpu) :=
  ⟨⟨c.tables.gdtr,c.tables.idtr,c.tables.tr,c.tables.ldtr,c.tables.installed⟩,
    c.backed,c.ss,c.vmx,c.nt,c.vm,by simp⟩

def reset (s : X86.State Unit) : X86.State Unit :=
  {beforeFetch s with
    Repeat_String_Operation := false
    MXCSR := 0x1f80, FP87_Control := 0x37f, FP87_Status := 0, FP87_Tag_Word := 0xffff
    FP87_FOP := 0, FP87_FIP := 0, FP87_FDP := 0, FP87_FCS := 0, FP87_FDS := 0
    FP87 := default, ZMM := Vector.replicate 32 (0#512)}

omit [Kernel.Proofs.NetworkConfig] in
theorem fixed {initial : RamState} (h : stablePart cpu = PrepMsr.beforeFx initial)
    (hv : VectorBound cpu) : Fixed (FxState.initResult cpu) := by
  refine ⟨?_,hv⟩
  change {reset (stablePart cpu) with ZMM := xmmPart (bootZmm cpu.ZMM)} = _
  rw [h, xmmPart_boot]
  rfl

theorem nextIp (h : PrepCert.Boundary e hw cpu) (ip : cpu.RIP = 0x2074c0) :
    (FxState.initResult cpu).RIP = 0x2074c4 := by
  change (if !false && !false && !cpu.«MSRLIST::In_Process» then
    BitVec.add cpu.RIP 4#64 else cpu.RIP) = _
  rw [show cpu.«MSRLIST::In_Process» = false from h.run.msr,ip]
  rfl

def next (a : Option AsyncSignal) (s : GrubBoot.State) : GrubBoot.State :=
  ⟨FxState.initResult (raiseCpuSignal a s.cpu),s.pci,s.index+1⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem live (h : PrepCert.Matches (target x) (PrepCert.project t.cpu)) :
    terminal t = false := by
  unfold terminal
  rw [show t.cpu.RIP = 0x2074c0 from h.pc]
  decide

theorem retire {initial : RamState}
    (r : PrepCert.Retained w l orig e hw (PrepMsr.beforeFx initial) s t)
    (m : PrepCert.Matches (target (PrepCert.project s.cpu)) (PrepCert.project t.cpu))
    (image : s.cpu.GPR[7] = 0x20c040) (a : Option AsyncSignal)
    (clear : (raiseCpuSignal a t.cpu).Current_Event ≠ .NMI_Event) :
    PrepPlan.Move e hw a t (next a t) ∧
    PrepCert.Retained w l orig e hw (initialized c6iMetalLayout) s (next a t) ∧
    PrepCert.Matches (returned (PrepCert.project s.cpu)) (PrepCert.project (next a t).cpu) := by
  letI := GrubBoot.bindings e hw t.pci t.index
  have hb := r.boundary.raise a
  have st := raised_state r.stable a
  have regs : (raiseCpuSignal a t.cpu).GPR = (target (PrepCert.project s.cpu)).regs := by
    rcases a with _ | (_ | _) <;> exact m.regs
  have ip : (raiseCpuSignal a t.cpu).RIP = 0x2074c0 := by
    rcases a with _ | (_ | _) <;> exact m.pc
  have arg : (raiseCpuSignal a t.cpu).GPR[7] = 0x20c040 := by
    rw [regs]
    change (Vector.set s.cpu.GPR 4 0x123fff8)[7] = _
    simpa using image
  have step := FxState.restore_init_inherited _ (hb.armed t.pci t.index clear) hb.code ip arg
    (congrArg (·.CR0) st) (congrArg (·.CR4) st)
  have log : NoPort t.cpu.traceEventsRev (next a t).cpu.traceEventsRev := by
    rw [← PrepPlan.raised_trace a t.cpu]
    exact FxState.init_noPort _
  have fx := fixed st (r.vector.raise a)
  have pc : (next a t).cpu.RIP = 0x2074c4 := nextIp hb ip
  have safe : PrepPlan.Safe w l orig (next a t) := by
    have text : inText (next a t).cpu.RIP := by rw [pc]; unfold inText; decide
    rcases a with _ | (_ | _) <;> exact ⟨r.safe.ring,text,r.safe.ram⟩
  refine ⟨PrepPlan.Move.noPort (live m) step log.empty.1 log.empty.2,
    ⟨boundary hb,context (r.context.raise a),safe,fx.eq,fx.vector,r.pci,?_,?_,?_,?_⟩,
    pc,regs,?_,?_⟩
  · rcases a with _ | (_ | _) <;> exact r.upper
  · rcases a with _ | (_ | _) <;> exact r.df
  · rcases a with _ | (_ | _) <;> exact r.flags
  · rcases a with _ | (_ | _) <;> exact r.present
  · rcases a with _ | (_ | _) <;> exact m.flags
  · rcases a with _ | (_ | _) <;> exact m.mem

theorem restore (he : EnvValid c6iMetalLayout e) (h : PrepMsr.CallReady e hw w l orig u s)
    (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun v =>
      PrepCert.Retained w l orig e hw (initialized c6iMetalLayout) s v ∧
      PrepCert.Matches (returned (PrepCert.project s.cpu)) (PrepCert.project v.cpu)) := by
  have cert := call (w := w) (l := l) (x := PrepCert.project s.cpu) bank h.ip h.rsp
  obtain ⟨initial,state⟩ := h.state
  apply (cert.liftAt he h.boundary h.safe h.context state h.vector rfl rfl).bind
  intro t atFx
  obtain ⟨_,rfl,m⟩ := atFx.out
  refine Stage.interruptible (fun v =>
    PrepCert.Retained w l orig e hw (PrepMsr.beforeFx initial) s v ∧
    PrepCert.Matches (target (PrepCert.project s.cpu)) (PrepCert.project v.cpu))
    ⟨atFx.toRetained,m⟩ (fun cur => cur.1.safe) ?_ ?_
  · intro v cur a clear
    obtain ⟨move,hv,out⟩ := retire cur.1 cur.2 h.image a clear
    exact ⟨_,move,hv.safe,hv,out⟩
  · intro v cur a b pending
    obtain ⟨d,q,enter,ok,leave,last,hb,ctx,r,clear⟩ :=
      PrepNmi.roundtrip he cur.1.boundary cur.1.safe cur.1.context (live cur.2) a b pending
    exact ⟨d,q,enter,ok,leave,⟨cur.1.resume rfl last hb ctx r,
      cur.2.trans (PrepCert.restored r)⟩,clear⟩

end Kernel.Proofs.Direct.PrepJoin.Fp
