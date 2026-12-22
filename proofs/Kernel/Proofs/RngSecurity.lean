import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.RngInit
import Kernel.Proofs.ColdConsole

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Kernel.Spec.Guarantees.Definitions
open RunIngress
variable {w v : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
variable {sig : SignalSchedule} {k n : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem ColdPath.privatePrefix (h : ColdPath w e sig b n) : PrivatePrefix w e sig b n :=
  fun _ hk => (h.atStep hk).secret

theorem ColdPath.secret (h : ColdPath w e sig b n) (hb : Booted pin w e b)
    (hc : Booted pin v e c) (shape : SameShape w v) :
    MatchedBoundary e b e c sig n ∧ ObsEqWith e sig b c n ∧
    (∀ k ≤ n, StatesAgreeOutside (fun p => ∃ id, ProtectedFile w id ∧ w.inPayload id p)
      (traceWith e sig b k) (traceWith e sig c k)) ∧
    ∀ k < n, storesAt e (steppedWith e sig b k) = storesAt e (steppedWith e sig c k) := by
  have p := h.privatePrefix
  obtain ⟨cov,obs,states,stores⟩ := p.run (boot_pair hb hc shape)
  rw [protected_payload hb.1]
  refine ⟨⟨cov,iff_of_false (h.noGap hb) ?_⟩,obs,states,stores⟩
  intro gap
  have eq : (traceWith e sig b n).cpu.CPL = (traceWith e sig c n).cpu.CPL :=
    congrArg (·.CPL) (states n (Nat.le_refl _)).2.2.2.2.1
  rw [h.ring hb,gap_at_user gap] at eq
  contradiction

theorem ColdPath.ingress (h : ColdPath w e sig b n) (hb : Booted pin w e b) (rx : Rx) :
    MatchedBoundary e b (withRx e rx) b sig n ∧
    (∀ k < n, SameOutputs (obsWith e sig b k) (obsWith (withRx e rx) sig b k)) ∧
    ∀ k ≤ n, runWith (withRx e rx) sig b k = runWith e sig b k := by
  have path := Span.map h (Q := ColdRx e sig) (fun _ _ _ _ _ p => p.rx)
  have all := path.rxPrefix rx
  obtain ⟨eq,cov⟩ := all n (Nat.le_refl _)
  refine ⟨⟨cov,iff_of_false (h.noGap hb) ?_⟩,?_,fun k hk => (all k hk).1⟩
  · intro gap
    have same : traceWith (withRx e rx) sig b n = traceWith e sig b n := congrArg Prod.fst eq
    have ring := gap_at_user gap
    rw [same,h.ring hb] at ring
    contradiction
  · intro k hk
    have same : traceWith (withRx e rx) sig b k = traceWith e sig b k :=
      congrArg Prod.fst (all k (Nat.le_of_lt hk)).1
    have obs := (((h.atStep hk).rx rx).actual same (all k (Nat.le_of_lt hk)).2).2.2
    rw [obs]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

namespace Rng

structure Security (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) : Prop where
  path : ColdPath w e sig b n
  covered : CoveredPrefix e sig b n
  intact : ∀ k ≤ n, Intact w b (traceWith e sig b k) ∧
    restricted w (traceWith e sig b k).cpu.external
  reads : ∀ k < n, CpuNoMmioReads w e (steppedWith e sig b k)
  console : ∀ k < n, BootConsoleStep Kernel.Proofs.selectedDestination w e (traceWith e sig b) (obsWith e sig b)
    k (CoveredPrefix e sig b (k+1))
  egress : ∀ k < n, EmittedFramesAllowed (effectiveCfg pin w.deviceMac) (obsWith e sig b k) ∧
    NoPortIo (obsWith e sig b k) ∧ CpuNicQuiet (obsWith e sig b k) ∧ OutputsEmpty (obsWith e sig b k)
  host : ∀ {v c}, Booted pin v e c → SameShape w v →
    MatchedBoundary e b e c sig n ∧ ObsEqWith e sig b c n ∧
    (∀ k ≤ n, StatesAgreeOutside (fun p => ∃ id, ProtectedFile w id ∧ w.inPayload id p)
      (traceWith e sig b k) (traceWith e sig c k)) ∧
    ∀ k < n, storesAt e (steppedWith e sig b k) = storesAt e (steppedWith e sig c k)
  ingress : ∀ rx : Rx, MatchedBoundary e b (withRx e rx) b sig n ∧
    (∀ k < n, SameOutputs (obsWith e sig b k) (obsWith (withRx e rx) sig b k)) ∧
    ∀ k ≤ n, runWith (withRx e rx) sig b k = runWith e sig b k

theorem Security.ofPath (hb : Booted pin w e b) (path : ColdPath w e sig b n)
    (last : inText (traceWith e sig b n).cpu.RIP) : Security w e sig b n := by
  refine ⟨path,path.covered,?_,fun _ hk => (path.atStep hk).noMmio,
    fun _ hk => path.console hk _ _,fun _ hk => path.egress hk,
    fun hc shape => path.secret hb hc shape,
    path.ingress hb⟩
  intro k hk
  apply (path.sub hk).intact hb
  rcases Nat.eq_or_lt_of_le hk with rfl | lt
  · exact last
  · exact (path.atStep lt).text

end Rng
end Kernel.Proofs.Direct
