import Kernel.Proofs.QueueBootAdminFrame
import Kernel.Proofs.NicAdminSubmitArmed
import Kernel.Proofs.EgressRunCqBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit.AdminPages
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert Kernel.Proofs.Checked.Ena EgressRun
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y z : PlatformState} {t : BusCpu} {i j h : Nat} {p : Addr} {o : StepObs}

theorem quietSpan (path : Span e sig (NicExec.Quiet w e sig) i x j y)
    (pre : AdminQuiet x) (idle : Unposted x.nic.dev) :
    Unposted y.nic.dev ∧ Frame CqBytes x.cpu.external y.cpu.external := by
  refine (path.fold (fun _ a => AdminQuiet a ∧ Unposted a.nic.dev ∧
    Frame CqBytes x.cpu.external a.cpu.external) ⟨pre,idle,.refl _⟩ ?_).2
  rintro k a c r ⟨admin,up,mem⟩ edge chk
  obtain ⟨m,ret,cpu⟩ := chk.retired
  obtain ⟨next,_,covered⟩ := admin.edge edge ret chk.tracked.quiet.2.2
    (cpu.mono fun _ hp => .inr (hp.bar a.nic.cfg))
  obtain ⟨post,fr⟩ := step edge admin.dma up chk.tracked.quiet.2.2
    (CqCpu.quiet chk admin.dma) covered
  exact ⟨next,post,mem.trans fr⟩

def Page (h : Nat) (p : Addr) := Completion h p ∨ CqBytes p

omit [Kernel.Proofs.NetworkConfig] in
theorem Page.bounds (hp : Page h p) :
    0x1602000 ≤ p.toNat ∧ p.toNat < 0x1606000 := by
  rcases hp with old | tx
  · exact old.bounds
  · unfold CqBytes Window at tx
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Page.aqWrite (m : Ram) (h off : Nat) {n : Nat} (v : BitVec n)
    (fit : off+n/8 ≤ 64) :
    Frame (Page h) m (memStore m (Tx.adminSqEntryAddr h + bump off) v) := by
  have base : (Tx.adminSqEntryAddr h).toNat = 0x1601000+64*(h%32) :=
    addr_nat (n := 0x1601000+64*(h%32)) (by omega)
  have here := addr_sum (Tx.adminSqEntryAddr h) off (by omega)
  unfold bump
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp _ _
  have := hp.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Page.header (m : Ram) (h : Nat) (op : BitVec 8) :
    Frame (Page h) m (Submit.header m h op) := by
  have first := aqWrite m h 0 (BitVec.ofNat 16 h) (by decide)
  rw [show bump 0 = 0#64 by rfl,BitVec.add_zero] at first
  exact first.trans (aqWrite _ h 2 op (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem Page.offBody (hp : Page h p) :
    offWords (Tx.adminSqEntryAddr h) 1 16 p := by
  have base : (Tx.adminSqEntryAddr h).toNat = 0x1601000+64*(h%32) :=
    addr_nat (n := 0x1601000+64*(h%32)) (by omega)
  have := hp.bounds
  unfold offWords Window
  omega

structure Start (h : Nat) (x : PlatformState) : Prop where
  ready : ReadyToSubmit h x
  idle : Unposted x.nic.dev

def phase (w : InitialWorld) (h : Nat) : Phase w where
  pre := Start h
  kept p := AdminKept w p ∨ Page h p
  scratch := by
    rintro p (hp|hp)
    · exact (adminPhase w).scratch p hp
    · have := hp.bounds
      rw [InterruptFrame.inside]
      omega
  raise := by
    intro b start s
    exact ⟨start.ready.raise s,by rw [(raised_fields s b).1]; exact start.idle⟩
  tick := by
    intro e b t c o start bus svc bar
    obtain ⟨post,acq⟩ := start.ready.tick bus svc bar
    have admin := ((adminPhase w).tick start.ready.quiet bus svc bar).2
    obtain ⟨u,hu,rfl,rfl⟩ := retired_iff.mp svc.exactStep
    have eq := RunSecurity.bus_unique hu bus
    subst u
    obtain ⟨idle,fr⟩ := quietService e t start.ready.quiet start.idle svc.quiet.2.2 bar
    exact ⟨⟨post,idle⟩,fun p hp => hp.elim (admin p) fun v => v.elim (acq p) (fr p)⟩

structure Held (h : Nat) (x y : PlatformState) : Prop where
  ready : Start h y
  mem : Frame (Page h) x.cpu.external y.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Held.trans (left : Held h x y) (right : Held h y z) : Held h x z :=
  ⟨right.ready,left.mem.trans right.mem⟩

theorem Start.through (start : Start h x)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) i x j y) : Held h x y := by
  obtain ⟨ready,acq⟩ := start.ready.through path
  obtain ⟨idle,fr⟩ := quietSpan (w := w) (path.map fun _ _ _ _ _ chk => chk.1.1)
    start.ready.quiet start.idle
  exact ⟨⟨ready,idle⟩,fun p hp => hp.elim (acq p) (fr p)⟩

end Kernel.Proofs.Direct.NicAdmin.Submit.AdminPages
