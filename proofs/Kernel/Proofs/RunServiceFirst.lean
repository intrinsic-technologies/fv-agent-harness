import Kernel.Proofs.RunServicePreparing
import Kernel.Proofs.RunServiceSetup
import Kernel.Proofs.RunServiceEmpty
import Kernel.Proofs.NicBarRxRing

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {t : BusCpu} {k j : Nat} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem Preparing.step (a : Preparing e sig b k x)
    (bus : BusStep e (raiseSignal (sig k) x) t)
    (mem : Frame CqPage x.cpu.external t.external.ram)
    (quiet : barEvents x.nic.cfg t.external.ram = [])
    (regs : Frame NicBar.ConfigBytes x.cpu.external t.external.ram) :
    let y := (complete e (raiseSignal (sig k) x) t).1
    Preparing e sig b (k+1) y ∧ Frame NicBar.RxRing t.external.ram y.cpu.external := by
  have nic := (raised_fields (sig k) x).1
  have pre : UnpostedRx x.nic.dev :=
    ⟨a.empty.queue,a.empty.pool,a.empty.pending,a.empty.backlog⟩
  have before := a.programmed.frame regs (fun ne => (ne a.idle.admin).elim)
  obtain ⟨empty,enabled,kept,idle,programmed⟩ :=
    before_post e (x := raiseSignal (sig k) x) t (by rw [nic]; exact a.dma)
      (by rw [nic]; exact pre) (by rw [nic]; exact a.enabled) (by rw [nic]; exact quiet)
      (by rw [nic]; exact a.idle) (by rw [nic]; exact before)
  refine ⟨⟨a.toScheduled.next bus,enabled,⟨empty.queue,empty.pool,empty.pending,empty.backlog⟩,
    (a.zero.frame mem).frame (kept.mono ?_),programmed,idle⟩,kept.mono ?_⟩
  · intro p hp
    unfold CqPage Window at hp
    unfold Window
    omega
  · intro p hp
    change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at hp
    unfold Window
    omega

theorem Preparing.quiet (a : Preparing e sig b k x)
    (edge : Edge e sig k x y o) (q : NicExec.Quiet w e sig k x y o) :
    Preparing e sig b (k+1) y ∧ Frame NicBar.RxRing x.cpu.external y.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  obtain ⟨m,eq,fr⟩ := q.retired
  obtain rfl := Option.some.inj (bus.ram.symm.trans eq)
  have dma : Frame c6iMetalLayout.nicDma.contains x.cpu.external t.external.ram :=
    fr.mono (by intro p hp; left; rw [a.dma]; exact hp)
  have idle := q.tracked.quiet.2.2
  change barEvents (raiseSignal (sig k) x).nic.cfg t.external.ram = [] at idle
  rw [(raised_fields _ _).1] at idle
  obtain ⟨next,kept⟩ := a.step bus (dma.mono fun _ hp => cq_dma hp)
    idle (fr.mono fun _ hp => .inr (NicBar.ConfigBytes.bar x.nic.cfg hp))
  exact ⟨next,(dma.mono (fun _ hp => NicBar.RxRing.dma hp)).trans kept⟩

theorem Preparing.through (a : Preparing e sig b k x)
    (path : Span e sig (NicExec.Quiet w e sig) k x j y) :
    Preparing e sig b j y ∧ Frame NicBar.RxRing x.cpu.external y.cpu.external := by
  refine path.fold (fun i z => Preparing e sig b i z ∧
    Frame NicBar.RxRing x.cpu.external z.cpu.external) ⟨a,.refl _⟩ ?_
  intro _ _ _ _ prev edge q
  obtain ⟨next,kept⟩ := prev.1.quiet edge q
  exact ⟨next,prev.2.trans kept⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Preparing.firstProgrammed (a : Preparing e sig b k x)
    (store : t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb 32) :
    let u := handled x.nic.cfg x.nic.dev t.external.ram
    Programmed x.nic.cfg u.nic u.ram := by
  rw [store]
  exact a.programmed.rxDoor a.armed.events 32

omit [Kernel.Proofs.NetworkConfig] in
theorem Preparing.first (a : Preparing e sig b k x)
    (bus : BusStep e (raiseSignal (sig k) x) t)
    (store : t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb 32)
    (entries : NicBar.RxEntries x.cpu.external 32) :
    ∃ live, Running e sig b (k+1) 0 live (complete e (raiseSignal (sig k) x) t).1 := by
  have posted : NicBar.RxEntries t.external.ram 32 := by
    rw [store]
    exact entries.frame (NicBar.rx_bar _ _)
  apply a.toScheduled.install bus store a.zero a.enabled a.empty.queue a.empty.pending
    a.empty.backlog (NicBar.firstPool t.external.ram)
  · have ids : (NicBar.firstPool t.external.ram).map poolId = List.range 32 := posted.ids
    rw [ids]
    decide
  · exact posted.wires
  · exact NicBar.rx_handle (beginStep x.nic.cfg x.nic.dev t.external.ram)
      a.dma a.empty a.enabled.1 a.enabled.2 posted
  · exact a.programmed

end Kernel.Proofs.Direct.RunService
