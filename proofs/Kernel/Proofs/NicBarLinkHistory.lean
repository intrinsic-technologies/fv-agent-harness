import Kernel.Proofs.NicBarLinkPass
import Kernel.Proofs.NicAdminSample
import Kernel.Proofs.NicBarRxHistory
import Kernel.Proofs.NicBarPublished
import Kernel.Proofs.NicExecTicks
import Kernel.Proofs.BootContinuationPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c y : PlatformState} {i j k : Nat} {o : StepObs} {R : Resume.Post}

private theorem flagStep (hb : Booted pin w e b) (h : RxHistory w e sig b i x k a)
    (edge : Edge e sig k a c o) (cpu : RunMac.BeforeStore e (raiseSignal (sig k) a)) :
    ramReadU32 c.cpu.external MacLog.flag = ramReadU32 a.cpu.external MacLog.flag := by
  have dma := h.mac.history.dma
  have bar := h.mac.history.bar
  rw [h.tx.state] at dma bar
  apply MacLog.flag_frame
  intro t
  have input := Inputs.bss (MacLog.flag_bss t)
  exact cpu.cpu.unchangedRead edge dma bar (regionOutside hb.1 _ (.inl (.inr (.inr input))))
    (MacLog.select.empty.mpr (cpu.skip.flag t))

theorem nextHistory (hb : Booted pin w e b) (h : RxHistory w e sig b i x k a)
    (zero : FlagZero (traceWith e sig b) k) (edge : Edge e sig k a c o)
    (check : NicAdmin.ReadCheck w e sig k a c o) (idle : EgressRun.QuietTx k a c o) :
    RxHistory w e sig b i x (k+1) c ∧ FlagZero (traceWith e sig b) (k+1) := by
  have step := (NicAdmin.ReadCheck.issued edge check).1
  have flag := flagStep hb h edge step
  have cpu : RunMac.BeforeStore e (steppedWith e sig b k) := by
    change RunMac.BeforeStore e (raiseSignal (sig k) (traceWith e sig b k))
    rw [h.tx.state]
    exact step
  obtain ⟨checks,adopted⟩ := h.mac.step hb.1 cpu.cpu cpu.protect cpu.skip.bytes
  have next := (h.tx.edge hb edge idle).2
  refine ⟨⟨next,adopted,flag.trans h.flag,?_⟩,?_⟩
  · intro l lo hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with prev | rfl
    · exact h.steps l lo prev
    · exact ⟨checks,h.tx.authority hb edge idle⟩
  · intro t hi
    rcases Nat.lt_or_eq_of_le hi with old|rfl
    · exact zero t (Nat.le_of_lt_succ old)
    rw [next.state,flag,← h.tx.state]
    exact zero k (Nat.le_refl _)

theorem checkedHistory (hb : Booted pin w e b) (tx : EgressRun.BeforeTx e sig b i x)
    (mac : EgressRun.Adopted w e sig b i) (zero : FlagZero (traceWith e sig b) i)
    (path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x j y)
    (idle : Span e sig EgressRun.QuietTx i x j y) :
    RxHistory w e sig b i x j y ∧ FlagZero (traceWith e sig b) j := by
  have log := (idle.traced tx.state tx.cover).2.2
  refine (path.fold (fun k a => i ≤ k ∧ (k ≤ j →
    RxHistory w e sig b i x k a ∧ FlagZero (traceWith e sig b) k))
    ⟨Nat.le_refl _,fun _ => ⟨⟨tx,mac,rfl,fun _ lo hi => by omega⟩,zero⟩⟩ ?_).2 (Nat.le_refl _)
  rintro k a c o ⟨lo,prior⟩ edge check
  refine ⟨Nat.le_succ_of_le lo,?_⟩
  intro hi
  obtain ⟨before,flag⟩ := prior (Nat.le_of_succ_le hi)
  have silent := log k lo hi
  obtain ⟨_,atNext,obs⟩ := edge.actual before.tx.state before.tx.cover
  rw [before.tx.state,atNext,obs] at silent
  exact nextHistory hb before flag edge check.1 silent

theorem Pass.history (out : Pass w e sig b i x j y) (hb : Booted pin w e b)
    (tx : EgressRun.BeforeTx e sig b i x) (mac : EgressRun.Adopted w e sig b i)
    (zero : FlagZero (traceWith e sig b) i)
    (path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x j y) :
    RxHistory w e sig b i x j y ∧ FlagZero (traceWith e sig b) j := by
  apply checkedHistory hb tx mac zero path
  apply out.writes.map
  intro _ _ _ o _ hit
  unfold EgressRun.QuietTx Tx.txDoorbellWrites
  rcases hit with quiet|⟨v,sent⟩
  · rw [quiet]; rfl
  · rw [sent]; rfl

theorem ticks (b : PlatformState)
    (path : Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x R) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) i x
      (fun j y => R j y ∧ Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x j y) := by
  have tracked := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x)
    path (.zero _ _) (fun edge check prior =>
      ⟨(Assembly.Tick.nicRead (b := b) check.1).replay,prior.snoc edge check⟩)
  exact tracked.map fun _ _ _ _ _ p => ⟨.nicRead p.1.1,p.1.2⟩

end Kernel.Proofs.Direct.NicBar.LinkPoll
