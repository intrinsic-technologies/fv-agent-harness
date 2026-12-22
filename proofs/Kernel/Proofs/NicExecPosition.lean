import Kernel.Proofs.NicExecReportJoin
import Kernel.Proofs.ConsoleRunFollow
import Kernel.Proofs.RunColdRetention
import Kernel.Proofs.NicBarRxCheck
import Kernel.Proofs.MacLogCold

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c : PlatformState} {i j k : Nat} {o : StepObs} {p : Addr}
  {r : Regs} {v : BitVec 32} {on : Bool}

def BeforeConsole : Check :=
  fun _ b c o => b.cpu.CPL = 0 ∧ o.uartWrites = [] ∧ c.cpu.CR3 = b.cpu.CR3

theorem Quiet.beforeConsole (q : Quiet w e sig i b c o) : BeforeConsole i b c o :=
  ⟨q.ring,q.tracked.uart,q.cr3⟩

theorem beforeBar (h : NicBar.Checked w e sig i b c o) : BeforeConsole i b c o := by
  refine ⟨h.ring,h.uart,?_⟩
  rcases h with irq | ⟨_,_,_,store⟩
  · exact irq.quiet.cr3
  · exact store.ready.root.trans store.before.root.symm

theorem beforeFlow (edge : Edge e sig i b c o) (h : FlowCert.Guarded w e sig i b c o) :
    BeforeConsole i b c o :=
  ⟨h.1.ring,h.1.live.uart,NicBar.Rx.sameRoot edge h.1⟩

theorem beforeLoad (h : NicAdmin.LoadCheck w e sig i b c o) : BeforeConsole i b c o := by
  rcases h with irq | ⟨_,_,load⟩
  · exact irq.quiet.beforeConsole
  · obtain ⟨_,issue,svc⟩ := load.issued
    exact ⟨load.before.cpu.core.priv,load.tracked.uart,
      Eq.trans (congrArg (·.CR3) (issue.fixed svc)) (raised_fields (sig i) b).2.2.2.2.2.2.2.1⟩

theorem InitCheck.beforeConsole (h : InitCheck w e sig i b c o) : BeforeConsole i b c o :=
  h.elim (fun q => q.1.beforeConsole) beforeBar

theorem StopStep.beforeConsole (h : StopStep w e sig i b c o) : BeforeConsole i b c o :=
  h.elim (fun q => q.1.beforeConsole) beforeBar

theorem AdminCheck.beforeConsole (h : AdminCheck w e sig i b c o) (edge : Edge e sig i b c o) :
    BeforeConsole i b c o :=
  h.elim (beforeFlow edge) fun rest => rest.elim beforeBar fun q => q.1.beforeConsole

omit [Kernel.Proofs.NetworkConfig] in
theorem busPreserved (hw : valid w) (hp : Console.BusArea p) : Preserved w p := by
  refine ⟨Console.bus_stable hw p hp,?_⟩
  rcases hp with table | uart
  · unfold BootPT.area at table
    unfold NicMemory Window
    rw [nic_addr hw]
    change ¬ DeviceSafe p ∧ _ ∧ _
    unfold DeviceSafe
    omega
  · refine ⟨Console.uart_not_nic hw p uart,?_⟩
    change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at uart
    unfold Window
    omega

structure Serial (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (i : Nat) (b : PlatformState) : Prop where
  pos : Console.Position w e sig b₀ i b
  empty : Console.Writes (obsWith e sig b₀) i = []

theorem Start.serial (h : Start w e b) (hb : Booted pin w e b₀)
    (atB : ColdPhase.At w e sig b₀ i b) : Serial w e sig b₀ i b := by
  have time := Nmi.timed hb atB.actual (Nat.le_refl i)
  rw [atB.reached.actual] at time
  obtain ⟨le,silent⟩ := Console.Silent.ofSpan atB.path (b₀ := b₀) rfl covered_zero
    (fun _ q => by rw [q.cold.quiet])
  refine ⟨⟨h.live,⟨h.root,h.boot,h.slots,?_⟩,atB.reached.covered,atB.reached.actual,
    time.1,time.2,?_⟩,(silent.writes le).trans Console.Writes.zero⟩
  · intro p uart
    have away : ¬ RunMac.LocalStore p := by
      rintro (ws | frame)
      · exact outside_mmio (w := w) hb.1 p (Support.workspace ws) (.inr uart)
      · exact (Console.uart_stable (w := w) hb.1 p uart).1 frame
    change (peek b.cpu.external p).isSome
    rw [RunCold.retained hb atB.path p away]
    exact Console.Backed.boot hb _ uart
  · intro j lt
    exact MacLog.PreUser.ofColdPath (Nmi.cold atB.actual) hb j (Nat.le_of_lt lt)

theorem Serial.through (h : Serial w e sig b₀ i b)
    (path : Span e sig BeforeConsole i b j c) (live : Live.Ready w e c)
    (frame : Frame (Preserved w) b.cpu.external c.cpu.external) : Serial w e sig b₀ j c := by
  have bus := frame.mono fun _ hp => busPreserved h.pos.ready.cpu.world hp
  have old := h.pos.map.alternate (input e c).external (bus.mono fun _ => Or.inl)
    (bus.mono fun _ => Or.inr)
  have inv := path.fold (fun k a =>
      a.stepNum = k ∧ a.tsc = e.clock.sample k ∧ a.cpu.CR3 = b.cpu.CR3)
    ⟨h.pos.index,h.pos.clock,rfl⟩ (by
      intro k a y o x edge q
      have time := edge.clock x.1 x.2.1
      exact ⟨time.1,time.2,q.2.2.trans x.2.2⟩)
  obtain ⟨cov,atJ,checks⟩ := path.traced h.pos.atIndex h.pos.covered
  obtain ⟨le,silent⟩ := Console.Silent.ofSpan path h.pos.atIndex h.pos.covered (fun _ q => q.2.1)
  refine ⟨⟨live,⟨inv.2.2.trans old.root,old.boot,old.slots,old.page⟩,cov,atJ,inv.1,inv.2.1,
    h.pos.prior.through ?_⟩,(silent.writes le).trans h.empty⟩
  intro k lo hi
  rw [(checks k lo hi).1]
  decide

end Kernel.Proofs.Direct.NicExec
