import Kernel.Proofs.HighCopyStackSecure

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf
open Direct.HighCopy (RxLog TxLog rxAt CheckedStores Logged)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {art : KernelArtifact}
variable {j k t n nr : Nat} {b c : PlatformState} {K : Check} {J : Addr → UInt8 → Prop}
variable {D : Addr → Prop} {m : Ram} {slot : Fin 16} {va buf s ret len : Addr}
variable {pkt : RxCompletion} {R : Resume.Post}

theorem checked_span
    (span : Span e sig K k (traceWith e sig b k) t c)
    (start : CoveredPrefix e sig b k)
    (req : Transport.request lm art (traceWith e sig b) j k nr)
    (every : ∀ {i x y o}, K i x y o → y.cpu.CPL = 0 ∧ CheckedStores e sig J i x y o)
    (stores : ∀ {i writes}, Transport.request lm art (traceWith e sig b) j i nr →
      Logged J writes → Transport.ioStores lm art (traceWith e sig b) i writes) :
    Transport.request lm art (traceWith e sig b) j t nr ∧
    ∀ u, k ≤ u → u < t → Transport.ioStores lm art (traceWith e sig b) u
      (storesAt e (steppedWith e sig b u)) := by
  have checks := (span.traced rfl start).2.2
  have le : k ≤ t := span.fold (fun r _ => k ≤ r) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  have ring : ∀ u, k ≤ u → u ≤ t → (traceWith e sig b u).cpu.CPL = 0 := by
    intro u hu ht
    rcases Nat.lt_or_eq_of_le hu with lt | rfl
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
      exact (every (checks v (by omega) (by omega))).1
    · exact (req.2.2.2.2 _ req.1 (Nat.le_refl _)).1
  have current (u : Nat) (hu : k ≤ u) (ht : u ≤ t) :=
    Direct.HighCopy.request_through req hu (fun i a d => ring i a (Nat.le_trans d ht))
      (fun i a d => (every (checks i a (Nat.lt_of_lt_of_le d ht))).2.1)
  exact ⟨current t le (Nat.le_refl _),fun u hu ht =>
    stores (current u hu (Nat.le_of_lt ht)) (every (checks u hu ht)).2.2⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Secure.receive_span
    (span : Span e sig (Secure D (RxLog m slot va buf n) w e sig) k (traceWith e sig b k) t c)
    (start : CoveredPrefix e sig b k)
    (req : Transport.request lm art (traceWith e sig b) j k 35) :
    Transport.request lm art (traceWith e sig b) j t 35 ∧
    ∀ u, k ≤ u → u < t → Transport.ioStores lm art (traceWith e sig b) u
      (storesAt e (steppedWith e sig b u)) :=
  checked_span (J := RxLog m slot va buf n) span start req
    (fun step => ⟨step.trace.priv.2,step.trace.rx⟩)
    (fun _ log => Direct.HighCopy.rx_ioStores log)

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
