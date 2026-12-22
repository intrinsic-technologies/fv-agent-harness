import Kernel.Proofs.ReplayPublic
import Kernel.Proofs.ReplayIngress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Kernel.Spec.Guarantees.Definitions
variable {w v : InitialWorld} {e : PlatformEnv} {b₀ b c x y : PlatformState}
variable {sig : SignalSchedule} {k n : Nat} {o : StepObs}

structure ColdEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  text : inText b.cpu.RIP
  quiet : o = {}
  safe : Ring0StepSafe e (raiseSignal (sig k) b)
  noMmio : CpuNoMmioReads w e (raiseSignal (sig k) b)
  frame : Frame (Fixed w) b.cpu.external c.cpu.external
  priv : c.cpu.CPL = 0
  masked : interruptFlag c.cpu = 0
  stores : ∀ p u, (p,u) ∈ storesAt e (raiseSignal (sig k) b) →
    Workspace p ∨ NmiFrameBytes awsInterruptProfile p
  secret : PrivateStep w e (raiseSignal (sig k) b) c o
  rx : ColdRx e sig k b c o

theorem Ordinary.cold (ord : Ordinary w e sig k b c o) (edge : Edge e sig k b c o) :
    ColdEdge w e sig k b c o := by
  have recv := ord.rx edge
  obtain ⟨q,text,_,rt,h⟩ := ord
  refine ⟨text,q,rt.safe,h.noMmio,?_,rt.post.core.priv,rt.post.masked,
    fun _ _ m => .inl (rt.store m),h.privateStep edge,recv⟩
  rw [← (raised_fields (sig k) b).2.2.2.2.1]
  exact rt.fixedMemory

def ColdPath (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) :=
  Span e sig (ColdEdge w e sig) 0 b n (traceWith e sig b n)

omit [Kernel.Proofs.NetworkConfig] in
theorem ColdPath.atStep (h : ColdPath w e sig b n) (hk : k < n) :
    ColdEdge w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) :=
  (Span.traced h (b₀ := b) rfl covered_zero).2.2 k (Nat.zero_le _) hk

omit [Kernel.Proofs.NetworkConfig] in
theorem ColdPath.sub (h : ColdPath w e sig b n) (hk : k ≤ n) : ColdPath w e sig b k := by
  have both := Span.map h (Q := fun i a d o => Edge e sig i a d o ∧ ColdEdge w e sig i a d o)
    (fun _ _ _ _ edge p => ⟨edge,p⟩)
  have tr := (both.traced (b₀ := b) rfl covered_zero).2.2
  induction k with
  | zero => exact .zero _ _
  | succ k ih =>
    obtain ⟨edge,chk⟩ := tr k (Nat.zero_le _) hk
    exact .snoc (ih (by omega)) edge chk

omit [Kernel.Proofs.NetworkConfig] in
theorem ColdPath.covered (h : ColdPath w e sig b n) : CoveredPrefix e sig b n :=
  (Span.traced h (b₀ := b) rfl covered_zero).1

theorem ColdPath.ring (h : ColdPath w e sig b n) (hb : Booted pin w e b) :
    (traceWith e sig b n).cpu.CPL = 0 := by
  cases n with
  | zero => exact (Boundary.boot hb).core.priv
  | succ k => exact (h.atStep (Nat.lt_succ_self k)).priv

theorem ColdPath.noGap (h : ColdPath w e sig b n) (hb : Booted pin w e b) :
    ¬ UserGap e (steppedWith e sig b n) := by
  intro gap
  have ring := gap_at_user gap
  rw [h.ring hb] at ring
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem ColdPath.frame (h : ColdPath w e sig b n) :
    Frame (Fixed w) b.cpu.external (traceWith e sig b n).cpu.external :=
  Span.fold h (fun _ c => Frame (Fixed w) b.cpu.external c.cpu.external)
    (Frame.refl _) (fun _ _ _ _ old _ p => old.trans p.frame)

theorem ColdPath.intact (h : ColdPath w e sig b n) (hb : Booted pin w e b)
    (text : inText (traceWith e sig b n).cpu.RIP) :
    Intact w b (traceWith e sig b n) ∧ restricted w (traceWith e sig b n).cpu.external := by
  have masked : interruptFlag (traceWith e sig b n).cpu = 0 := by
    cases n with
    | zero => exact (Boundary.boot hb).masked
    | succ k => exact (h.atStep (Nat.lt_succ_self k)).masked
  exact ⟨⟨h.frame,fun _ => text,masked⟩,
    (boot_restricted hb).frame (h.frame.mono fun _ hp => .inr (.inr hp))⟩

theorem ColdPath.egress (h : ColdPath w e sig b n) (hk : k < n) :
    EmittedFramesAllowed (effectiveCfg pin w.deviceMac) (obsWith e sig b k) ∧
      NoPortIo (obsWith e sig b k) ∧ CpuNicQuiet (obsWith e sig b k) ∧
      OutputsEmpty (obsWith e sig b k) := by
  rw [(h.atStep hk).quiet]
  exact ⟨(fun _ h => nomatch h),⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

end Kernel.Proofs.Direct
