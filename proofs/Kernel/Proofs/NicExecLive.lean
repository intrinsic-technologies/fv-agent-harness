import Kernel.Proofs.LiveSample

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c d : PlatformState} {i n : Nat} {x : View} {o : StepObs}
variable {pc : Addr} {op : Form} {Q : View → Prop}

inductive Quiet (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Nat → PlatformState → PlatformState → StepObs → Prop where
  | issue {pc : Addr} {op : Form} {i : Nat} {b c : PlatformState} {o : StepObs} : Site pc op → Live.Witness w e sig pc op i b c o → Quiet w e sig i b c o
  | enter {i : Nat} {b d c : PlatformState} {o r : StepObs} : Live.Ready w e b → Nmi.LiveRoundTrip w e sig i b d c o r →
      Quiet w e sig i b d o
  | leave {i : Nat} {b d c : PlatformState} {o r : StepObs} : Nmi.LiveRoundTrip w e sig i b d c o r → Quiet w e sig (i+1) d c r

theorem Quiet.tracked (h : Quiet w e sig i b c o) : Live.Tracked w e sig i b c o := by
  cases h with
  | issue _ step => exact step.tracked
  | enter _ trip => exact .enter trip
  | leave trip => exact .leave trip

theorem Quiet.ring (h : Quiet w e sig i b c o) : b.cpu.CPL = 0 := by
  cases h with
  | issue _ step => exact step.ready.cpu.core.priv
  | enter ready _ => exact ready.cpu.core.priv
  | leave trip =>
    letI : Bindings := bindAt e b
    exact (trip.paused.cpu b.tsc).armed.model.priv

theorem Quiet.uniform (h : Quiet w e sig i b c o) :
    ∃ t, InterruptReplay.Uniform e (raiseSignal (sig i) b) t := by
  cases h with
  | issue _ step =>
    obtain ⟨t,issued,_⟩ := step.issued
    exact ⟨t,issued.uniform⟩
  | enter _ trip => exact ⟨_,trip.uniformEnter⟩
  | leave trip => exact ⟨_,trip.uniformLeave⟩

private theorem writable (h : Live.Ready w e b) {p : Addr} (hp : b.nic.cfg.writable p) :
    NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold Ena.Config.writable Ena.Config.bar0Range at hp
  rw [h.dma,h.bar] at hp
  exact hp

theorem Quiet.retired (h : Quiet w e sig i b c o) :
    ∃ m, retiredMemory e (raiseSignal (sig i) b) = some m ∧
      Frame b.nic.cfg.writable b.cpu.external m := by
  cases h with
  | issue _ step =>
    obtain ⟨t,issued,bus,_⟩ := step.issued
    refine ⟨_,bus.ram,?_⟩
    have fr := issued.frame
    rw [(raised_fields (sig i) b).2.2.2.2.1] at fr
    exact fr.mono fun _ hp => Workspace.device step.ready.cpu.world (writable step.ready hp)
  | enter ready trip =>
    refine ⟨_,trip.uniformEnter.1.ram,?_⟩
    have fr := Nmi.enter_frame e (raiseSignal (sig i) b)
    rw [(raised_fields (sig i) b).2.2.2.2.1] at fr
    exact fr.mono fun _ hp hit => InterruptFrame.off_nic ready.cpu.world hit (writable ready hp)
  | @leave k a d c u r trip =>
    refine ⟨_,trip.uniformLeave.1.ram,?_⟩
    change Frame b.nic.cfg.writable b.cpu.external (raiseSignal (sig (k+1)) b).cpu.external
    rw [(raised_fields (sig (k+1)) b).2.2.2.2.1]
    exact Frame.refl _

theorem Quiet.dma (h : Quiet w e sig i b c o) (edge : Edge e sig i b c o)
    (cfg : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (pre : ∀ p, c6iMetalLayout.nicDma.contains p → (peek b.cpu.external p).isSome) :
    ∀ p, c6iMetalLayout.nicDma.contains p → (peek c.cpu.external p).isSome := by
  obtain ⟨m,ret,frame⟩ := h.retired
  obtain ⟨t,_,eq,_,_,_,journal,_⟩ := cpu_retirement edge
  have mem := Option.some.inj (eq.symm.trans ret)
  intro p hp
  rw [← journal,mem,Service.replay_byte]
  cases Service.lastStore o.deviceJournal p with
  | some => rfl
  | none =>
    have ok : b.nic.cfg.writable p := .inl (cfg.symm ▸ hp)
    exact (frame p ok).symm ▸ pre p hp

theorem dmaThrough {j : Nat} (steps : Span e sig (Quiet w e sig) i b j c)
    (cfg : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (pre : ∀ p, c6iMetalLayout.nicDma.contains p → (peek b.cpu.external p).isSome) :
    ∀ p, c6iMetalLayout.nicDma.contains p → (peek c.cpu.external p).isSome := by
  have result := steps.fold (fun _ a => a.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    ∀ p, c6iMetalLayout.nicDma.contains p → (peek a.cpu.external p).isSome) ⟨cfg,pre⟩
    (fun _ _ _ _ h edge q => ⟨by rw [q.tracked.cfg,h.1],q.dma edge h.1 h.2⟩)
  exact result.2

omit [Kernel.Proofs.NetworkConfig] in
private theorem writeBoth {m m' : Ram} (f : Frame (Resume.StableByte w) m m') (v : Write) :
    Frame (Resume.StableByte w) (v.ram m) (v.ram m') := by
  cases v with
  | none => exact f
  | store a x => exact f.storeBoth a x

theorem stableResult (site : Site pc op) (h : Live.Witness w e sig pc op i b c o)
    (hx : Matches x (view b)) (guard : op.guard x)
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Frame (Resume.StableByte w)
      ((op.eval x (reading e sig op i b)).apply x).ram c.cpu.external := by
  obtain ⟨t,issued,service⟩ := h.service
  have eq := issued.ram
  rw [(raised_fields (sig i) b).2.2.2.2.1,(site.stable hx guard).2] at eq
  have post := service.frame
  rw [eq] at post
  exact (writeBoth fr _).trans (post.mono fun _ hp => hp.2)

end Kernel.Proofs.Direct.NicExec
