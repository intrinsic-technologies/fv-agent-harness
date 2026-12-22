import Kernel.Proofs.NetRunTest
import Kernel.Proofs.BootContinuationHigh
import Kernel.Proofs.HighCertPrivate
import Kernel.Proofs.SlotModelKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c : PlatformState} {o : StepObs} {pc p : Addr} {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem probe_public {code k bits am v} (bound : Inside Direct.FlowCert.Dma p (bits/8)) :
    Direct.HighCert.Public w (probe p code k bits am v) := by
  intro hw x m fr g
  have off : Inside (fun q => ¬ w.inPayload 3 q) p (bits/8) := by
    apply bound.mono
    intro q dma
    change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000 at dma
    rw [payload_iff hw]
    omega
  change IngressFilter.Low x.ram (x.ea am k) p (bits/8) at g
  refine ⟨⟨g.eq,g.bounds,?_⟩,fun _ => ?_⟩
  · intro j hj
    change (peek m (p + BitVec.ofNat 64 j)).isSome = true
    rw [fr _ (off.byte j hj)]
    exact g.present j hj
  · simp only [probe,fr.load (n := bits) off]

omit [Kernel.Proofs.NetworkConfig] in
theorem probe_guard {x : View} {code k bits am v}
    (back : Direct.FlowCert.DmaBacked x.ram)
    (bound : Inside Direct.FlowCert.Dma p (bits/8)) (atP : x.ea am k = p) :
    (probe p code k bits am v).guard x :=
  ⟨atP,bound.mono (fun _ hp => .inr (.inr (.inl hp))),fun j hj => back _ (bound.byte j hj)⟩

structure Sampled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc : Addr) (op : Form) (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  site : HighCert.Site (fun _ => True) pc op
  ready : HighCert.Ready w e b
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  ip : b.cpu.RIP = pc
  guard : op.guard (view b)
  none : ∀ sample, (op.eval (view b) sample).write = .none
  bus : ∃ t, HighCert.Issued (fun _ _ => False) e (raiseSignal (sig i) b) t
      (op.eval (view b) (reading e sig op i b)) ∧
    HighCert.Served w e (raiseSignal (sig i) b) t c o

namespace Sampled
variable (h : Sampled w e sig pc op i b c o)
include h

theorem edge : Edge e sig i b c o := by
  obtain ⟨_,_,svc⟩ := h.bus
  exact svc.exactStep

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) := by
  obtain ⟨_,issued,_⟩ := h.bus
  exact MacLog.Replays.realizes issued.uniform.1 issued.raw

theorem stores : storesAt e (raiseSignal (sig i) b) = [] := by
  obtain ⟨_,issued,_⟩ := h.bus
  rw [issued.log,h.none]
  rfl

theorem after : HighCert.Ready w e c ∧ Kept b c ∧ DataKept b c ∧
    c.cpu.CS = b.cpu.CS ∧ c.cpu.SS = b.cpu.SS ∧ Resume.Carries sig i b c := by
  obtain ⟨_,issued,svc⟩ := h.bus
  have eq := issued.fixed svc
  refine ⟨issued.ready (h.ready.raise _) svc,
    (Kept.raise b _).trans (Kept.ofFixed eq (issued.tables h.ready.world svc)),
    (DataKept.raise b _).trans (.fixed eq),?_,?_,?_⟩
  · rcases hs : sig i with _ | (_ | _) <;> rw [hs] at eq <;> exact congrArg (·.CS) eq
  · rcases hs : sig i with _ | (_ | _) <;> rw [hs] at eq <;> exact congrArg (·.SS) eq
  · intro pending
    exact Eq.trans (congrArg (·.Current_Event) eq).symm pending

theorem frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  obtain ⟨_,issued,svc⟩ := h.bus
  have e := issued.ram
  rw [h.none,(raised_fields (sig i) b).2.2.2.2.1] at e
  rw [← show _ = b.cpu.external from e]
  exact svc.frame.mono (fun _ hp => hp.2)

theorem result :
    Direct.HighCert.Matches (fun _ => False)
      ((op.eval (view b) (reading e sig op i b)).apply (view b)) (view c) := by
  obtain ⟨_,issued,svc⟩ := h.bus
  refine ⟨Eq.trans (congrArg (·.RIP) svc.cpu) issued.raw.pc,
    Eq.trans (congrArg (·.GPR) svc.cpu) issued.raw.regs,
    Eq.trans (congrArg (·.RFLAGS) svc.cpu) issued.raw.flags,?_⟩
  change Frame _ ((op.eval (view b) (reading e sig op i b)).write.ram b.cpu.external) c.cpu.external
  rw [h.none]
  exact Direct.HighCert.Support.frame h.ready.world h.frame (fun _ hp => hp.2.elim)

theorem live (pub : Direct.HighCert.Public w op) : Live.Tracked w e sig i b c o := by
  obtain ⟨_,issued,svc⟩ := h.bus
  have a := h.ready.raise (sig i)
  have origin : HighCert.Origin (fun _ => True) (fun _ _ => False) (view b) pc op :=
    .memory h.site (by
      intro q p v mem
      rw [h.none] at mem
      exact (List.not_mem_nil mem).elim)
  have safe : Direct.HighCert.Protects w (fun _ _ => False) := fun _ _ f => f.elim
  have same : HighCert.Matches (fun _ => True) (view b) (view (raiseSignal (sig i) b)) := by
    rw [view_raise]
    exact .refl _
  have keep := issued.protectedFrame a.world safe a.dma a.bar svc
  rw [(raised_fields (sig i) b).2.2.2.2.1] at keep
  refine ⟨svc.safe,origin.privateStep a.world safe (pub.atView h.site.stable)
    (a.cpuInput h.clear) a.aperture a.vmx h.ip same h.guard a.dma a.bar svc.exactStep,
    svc.noMmio,svc.quiet,svc.uart,keep,svc.precise,
    svc.cfg.trans (congrArg NicState.cfg (raised_fields (sig i) b).1),?_⟩
  intro delivered
  have free := (issued.ready a svc).free
  rw [delivered.2] at free
  contradiction

theorem modelReplay (hm : restricted w b.cpu.external) : BootPair.ModelReplay w e sig i b := by
  have ha := h.ready.raise (sig i)
  obtain ⟨_,_,_,_,mem,rip,_⟩ := raised_fields (sig i) b
  obtain ⟨_,_,xs⟩ := BootPair.slotHighReexec ha.world (mem.symm ▸ hm)
    (ha.cpuInput h.clear) ha.vmx h.site h.site.present (rip.trans h.ip) (by
      rw [view_raise]
      exact h.guard)
  intro s source start model J x ctx
  exact BootPair.ModelReplay.reexec xs ctx

end Sampled

theorem sample (site : HighCert.Site (fun _ => True) pc op)
    (pre : HighCert.Ready w e b) (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (ip : b.cpu.RIP = pc) (g : op.guard (view b))
    (none : ∀ q, (op.eval (view b) q).write = .none) :
    ∃ c o, Sampled w e sig pc op i b c o := by
  have origin : HighCert.Origin (fun _ => True) (fun _ _ => False) (view b) pc op :=
    .memory site (by
      intro q p v mem
      rw [none] at mem
      exact (List.not_mem_nil mem).elim)
  have a := pre.raise (sig i)
  have rel : HighCert.Matches (fun _ => True) (view b) (view (raiseSignal (sig i) b)) := by
    rw [view_raise]
    exact .refl _
  obtain ⟨t,issued⟩ := origin.issue (e := e) (a.cpuInput clear) a.aperture a.vmx ip rel g
  rw [(raised_fields (sig i) b).2.1] at issued
  exact ⟨_,_,site,pre,clear,ip,g,none,t,issued,issued.service a⟩

end Kernel.Proofs.Direct.SlotModel.NetRun
