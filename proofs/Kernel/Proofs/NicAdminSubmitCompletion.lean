import Kernel.Proofs.NicAdminSubmitWatch
import Kernel.Proofs.NicExecCqStage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {i j h : Nat} {o : StepObs} {t : BusCpu} {p : Addr}

def Completion (h : Nat) (p : Addr) :=
  DmaRun.AcqArea p ∨ h < 10 ∧ RunService.CqPage p

omit [Kernel.Proofs.NetworkConfig] in
theorem Completion.bounds (hp : Completion h p) :
    0x1602000 ≤ p.toNat ∧ p.toNat < 0x1606000 := by
  rcases hp with hp | ⟨_,hp⟩
  · change 0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800 at hp
    omega
  · unfold RunService.CqPage Window at hp
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Completion.dma (hp : Completion h p) : c6iMetalLayout.nicDma.contains p := by
  have := hp.bounds
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Completion.aqWrite (m : Ram) (h off : Nat) {n : Nat} (v : BitVec n)
    (fit : off+n/8 ≤ 64) :
    Frame (Completion h) m (memStore m (Tx.adminSqEntryAddr h + bump off) v) := by
  have base : (Tx.adminSqEntryAddr h).toNat = 0x1601000+64*(h%32) :=
    addr_nat (n := 0x1601000+64*(h%32)) (by omega)
  have here := addr_sum (Tx.adminSqEntryAddr h) off (by omega)
  unfold bump
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp _ _
  have := hp.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Completion.header (m : Ram) (h : Nat) (op : BitVec 8) :
    Frame (Completion h) m (Submit.header m h op) := by
  have first := aqWrite m h 0 (BitVec.ofNat 16 h) (by decide)
  rw [show bump 0 = 0#64 by rfl,BitVec.add_zero] at first
  exact first.trans (aqWrite _ h 2 op (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem Completion.offBody (hp : Completion h p) :
    offWords (Tx.adminSqEntryAddr h) 1 16 p := by
  have base : (Tx.adminSqEntryAddr h).toNat = 0x1601000+64*(h%32) :=
    addr_nat (n := 0x1601000+64*(h%32)) (by omega)
  have := hp.bounds
  unfold offWords Window
  omega

structure ReadyToSubmit (h : Nat) (x : PlatformState) : Prop where
  dma : x.nic.cfg.dma = c6iMetalLayout.nicDma
  free : x.nic.dev.ctrl.adminTail = none
  empty : h < 10 → NicExec.NoBuffers x
  quiet : FlowCert.AdminQuiet x

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadyToSubmit.early (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (idle : AdminIdle x.nic.dev) (admin : NicBar.AdminRegs x.nic.cfg x.cpu.external)
    (aenq : NicBar.AenqRegs x.nic.cfg x.cpu.external) : ReadyToSubmit h x :=
  ⟨dma,idle.free,fun _ => ⟨dma,idle.early.pool,idle.pending,admin,aenq,idle.early.read,
      idle.early.tail,idle.early.pending⟩,
    ⟨dma,⟨idle.early.read,idle.free,idle.early.tail,idle.early.pending⟩,aenq,
      .inl ⟨idle.early.pool,idle.pending⟩⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadyToSubmit.raise (pre : ReadyToSubmit h x) (s : Option AsyncSignal) :
    ReadyToSubmit h (raiseSignal s x) := by
  have eq := (raised_fields s x).1
  exact ⟨by rw [eq,pre.dma],by rw [eq,pre.free],fun lo => (pre.empty lo).raise s,
    pre.quiet.raise s⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadyToSubmit.service (pre : ReadyToSubmit h x) (e : PlatformEnv)
    (t : BusCpu) (quiet : barEvents x.nic.cfg t.external.ram = [])
    (bar : Frame x.nic.cfg.bar0Range.contains x.cpu.external t.external.ram) :
    let y := (complete e x t).1
    ReadyToSubmit h y ∧ Frame (Completion h) t.external.ram y.cpu.external := by
  obtain ⟨post,kept⟩ := pre.quiet.service e t quiet (bar.mono fun _ hp => hp.bar x.nic.cfg)
  have rx := fun lo => (pre.empty lo).completeQuiet e t quiet bar
  exact ⟨⟨post.dma,post.idle.admin,fun lo => (rx lo).1,post⟩,
    fun p hp => hp.elim (fun acq => kept p (.inr (.inl acq))) fun used => (rx used.1).2 p used.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadyToSubmit.tick (pre : ReadyToSubmit h x) (bus : BusStep e x t)
    (svc : Nmi.LiveServiced w e x t y o)
    (bar : Frame x.nic.cfg.bar0Range.contains x.cpu.external t.external.ram) :
    ReadyToSubmit h y ∧ Frame (Completion h) t.external.ram y.cpu.external := by
  obtain ⟨u,hu,rfl,rfl⟩ := retired_iff.mp svc.exactStep
  have eq := RunSecurity.bus_unique hu bus
  subst u
  exact pre.service e t svc.quiet.2.2 bar

theorem ReadyToSubmit.step (pre : ReadyToSubmit h x) (edge : Edge e sig i x y o)
    (chk : PollEdge w e sig i x y o) :
    ReadyToSubmit h y ∧ Frame (Completion h) x.cpu.external y.cpu.external := by
  obtain ⟨r,cpu,fr⟩ := chk.cpu
  obtain ⟨u,hu,rfl,rfl⟩ := retired_iff.mp edge
  rw [← Option.some.inj (hu.ram.symm.trans cpu)] at fr
  have same := raised_fields (sig i) x
  have bar : Frame (raiseSignal (sig i) x).nic.cfg.bar0Range.contains
      (raiseSignal (sig i) x).cpu.external u.external.ram := by
    rw [same.1,same.2.2.2.2.1]
    exact fr.mono fun _ hp => .inr hp
  obtain ⟨next,after⟩ := (pre.raise (sig i)).service e u chk.pre.live.quiet.2.2 bar
  refine ⟨next,Frame.trans (fr.mono ?_) after⟩
  intro p hp
  left
  rw [pre.dma]
  exact hp.dma

theorem ReadyToSubmit.through (pre : ReadyToSubmit h x)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) i x j y) :
    ReadyToSubmit h y ∧ Frame (Completion h) x.cpu.external y.cpu.external := by
  refine path.fold (fun _ z => ReadyToSubmit h z ∧ Frame (Completion h) x.cpu.external z.cpu.external)
    ⟨pre,.refl _⟩ ?_
  rintro _ _ _ _ ⟨ready,fr⟩ edge chk
  obtain ⟨post,after⟩ := ready.step (w := w) edge (.inl chk.1)
  exact ⟨post,fr.trans after⟩

def completionPhase (w : InitialWorld) (h : Nat) : Phase w where
  pre := ReadyToSubmit h
  kept p := AdminKept w p ∨ Completion h p
  scratch := by
    rintro p (hp|hp)
    · exact (adminPhase w).scratch p hp
    · have := hp.bounds
      rw [InterruptFrame.inside]
      omega
  raise := fun ready s => ready.raise s
  tick := by
    intro e x t y o ready bus svc bar
    obtain ⟨post,acq⟩ := ready.tick bus svc bar
    have admin := ((adminPhase w).tick ready.quiet bus svc bar).2
    exact ⟨post,fun p hp => hp.elim (admin p) (acq p)⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
