import Kernel.Proofs.NicBarNetIntervals
import Kernel.Proofs.NicAdminMacSameSignals
import Kernel.Proofs.BootContinuationFirstTimed
import Kernel.Proofs.AssemblySliceJoined
import Kernel.Proofs.RunGuardAdminPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution EgressRun
open NicAdmin.Mac (SameSignals)
open RunGuardCold (adminPath)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n i : Nat}

theorem beforeFirstTx (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i) :
    BeforeTx e sig b i (traceWith e sig b i) := by
  obtain ⟨⟨_,_,_,done⟩,_⟩ := Assembly.Slice.installedAtFirst hb (adminPath hb sig) first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,dev,_,_,launch,_⟩ := done
  obtain ⟨_,_,_,_,pick,_,_,entry⟩ := launch.via
  have mid := dev.before.span hb (pick.map fun _ _ _ _ _ s =>
    silent s.1.1.launch.live.quiet.2.2)
  exact mid.span hb (entry.path.map fun _ _ _ _ _ s => silent s.1.live.quiet.2.2)

omit [Kernel.Proofs.NetworkConfig] in
theorem quietOfCount {obs : TraceEvents} (zero : Tx.publishedCount obs i = 0)
    (lt : k < i) : Tx.txDoorbellWrites (obs k) = [] := by
  induction i with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ j ih =>
    rw [published_succ] at zero
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
    · exact ih (by omega) earlier
    · exact List.length_eq_zero_iff.mp (by omega)

theorem firstBeyond (hb : Booted pin w e b) (past : Console.PreUser (traceWith e sig b) n) :
    ∃ alt i, SameSignals sig alt n ∧ Resume.Ceases alt n ∧ n ≤ i ∧
      Kernel.Proofs.Checked.FirstUser (traceWith e alt b) i := by
  let alt : SignalSchedule := fun t => if t < n then sig t else none
  have same : SameSignals sig alt n := fun _ lt => (ite_eq_left lt).symm
  have stop : Resume.Ceases alt n := by
    intro t lo
    simp only [alt,ite_eq_right (Nat.not_lt.mpr lo)]
    intro bad
    contradiction
  obtain ⟨i,_,_,first,_⟩ := BootPair.firstArrival
    (Assembly.Slice.adminStartup hb (adminPath hb alt)) stop
  refine ⟨alt,i,same,stop,?_,first⟩
  apply Nat.le_of_not_lt
  intro lt
  apply past i lt
  rw [same.state (Nat.le_of_lt lt)]
  exact first.1

theorem quietBeforeUser (hb : Booted pin w e b)
    (past : Console.PreUser (traceWith e sig b) n) (lt : k < n) :
    Tx.txDoorbellWrites (obsWith e sig b k) = [] := by
  obtain ⟨_,_,same,_,bound,first⟩ := firstBeyond hb past
  rw [same.obs lt]
  exact quietOfCount (beforeFirstTx hb first).publications (Nat.lt_of_lt_of_le lt bound)

theorem beforeUserTx (hb : Booted pin w e b)
    (path : Span e sig (Assembly.Tick w e sig b) 0 b n (traceWith e sig b n)) :
    ∀ k, k ≤ n → BeforeTx e sig b k (traceWith e sig b k) := by
  have steps := ((path.map (Q := fun t a c o =>
    Edge e sig t a c o ∧ a.cpu.CPL = 0) fun _ _ _ _ edge hit =>
      ⟨edge,hit.kernel⟩).traced (b₀ := b) rfl covered_zero).2.2
  have past : Console.PreUser (traceWith e sig b) n := by
    intro t lt
    rw [(steps t (Nat.zero_le _) lt).2]
    decide
  intro j lo
  induction j with
  | zero => exact BeforeTx.boot hb sig
  | succ j ih =>
    exact ((ih (Nat.le_of_succ_le lo)).edge hb (steps j (Nat.zero_le _) lo).1
      (quietBeforeUser hb past lo)).2

end Kernel.Proofs.Direct.NetRun
