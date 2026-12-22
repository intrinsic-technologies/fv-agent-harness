import Kernel.Proofs.NetRunFirst
import Kernel.Proofs.RamfsScheduled
import Kernel.Proofs.ColdGuardPagingNicTx
import Kernel.Proofs.RegistryNicFrame
import Kernel.Proofs.UserRunAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k i j : Nat} {o : StepObs} {p : Addr} {s : Fin 16}
  {x y z : View} {m n : Ram} {ip sp fl ret : Addr}

structure Uncharged (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (a : PlatformState) : Prop where
  before : EgressRun.BeforeTx e sig b k a
  budget : Frame BudgetBytes b.cpu.external a.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem BudgetBytes.input (hp : BudgetBytes p) : Inputs p := by
  unfold BudgetBytes Window at hp
  exact Inputs.bss (by unfold inBSS; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem BudgetBytes.nic (hp : BudgetBytes p) (hw : valid w) : Registry.nicFixed w p := by
  unfold BudgetBytes Window at hp
  exact Registry.nic_fixed_below hw (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem BudgetBytes.stable (hp : BudgetBytes p) (s : Fin 16) : UserRun.Stable s p := by
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold BudgetBytes Window at hp
  omega

theorem Uncharged.advance (h : Uncharged e sig b i a) (hb : Booted pin w e b)
    (span : Span e sig EgressRun.QuietTx i a j c) (f : Frame BudgetBytes a.cpu.external c.cpu.external) :
    Uncharged e sig b j c := ⟨h.before.span hb span,h.budget.trans f⟩

theorem afterPaging (h : RunCold.Exit w e sig b k) :
    Frame BudgetBytes b.cpu.external (traceWith e sig b k).cpu.external := by
  apply h.1.2.2.2.data.mono
  intro p hp
  unfold BudgetBytes Window at hp
  exact ⟨.inr (by unfold inBSS; omega),by unfold Window; omega⟩

theorem afterRamfs (h : Ramfs.Returned w e sig b k i a) (hb : Booted pin w e b) :
    Uncharged e sig b i a := by
  refine ⟨(h.afterAt.mac hb).beforeTx hb,(afterPaging h.paging).trans ?_⟩
  apply h.out.frame.mono
  intro p hp
  refine ⟨BudgetBytes.input hp,?_⟩
  unfold BudgetBytes Window at hp
  unfold Ramfs.intact Allocation.Region Window
  omega

theorem afterResponse (h : Ramfs.Returned w e sig b k i a) (hb : Booted pin w e b)
    (out : RunGuardCold.Response w e sig b i a j c) : Uncharged e sig b j c :=
  ⟨out.mac.beforeTx hb,(afterRamfs h hb).budget.trans
    (out.boot.read.frame.mono fun _ hp => BudgetBytes.nic hp hb.1)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem BudgetBytes.restore (hp : BudgetBytes p) (s : Fin 16) :
    SlotModel.Schedule.OutsideRestore s p := by
  unfold BudgetBytes Window at hp
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Schedule.stackTF Window
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  omega

theorem Uncharged.retire (h : Uncharged e sig b k a) (hb : Booted pin w e b)
    (bar : Kernel.Proofs.Checked.Ena.barEvents a.nic.cfg a.cpu.external = [])
    (trans : UserRun.Transition w e sig b k a s c o) : Uncharged e sig b (k+1) c := by
  obtain ⟨t,r,pair⟩ := trans.retirement
  have cfg : a.nic.cfg = b.nic.cfg := by rw [← h.before.state,RunIngress.trace_cfg]
  have fr := UserRun.stable hb.1 r.writes r.step (cfg.symm ▸ (entry hb).dma)
    (cfg.symm ▸ (entry hb).bar)
  have quiet : EgressRun.QuietTx k a c o := by
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [show o = _ from congrArg Prod.snd pair,UserRun.mmio_empty hb.1 bar r.writes]
    rfl
  refine ⟨(h.before.edge hb trans.edge quiet).2,h.budget.trans ?_⟩
  rw [show c = _ from congrArg Prod.fst pair]
  exact fr.mono fun _ hp => BudgetBytes.stable hp s

end Kernel.Proofs.Direct.NetRun
