import Kernel.Proofs.RamfsAssembleRun
import Kernel.Proofs.RamfsThroughNic
import Kernel.Proofs.RunGuardJoin
import Kernel.Proofs.FsRunWorkDir
import Kernel.Proofs.ColdGuardPaging
import Kernel.Proofs.RunCold

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
open Kernel.Spec.Guarantees.Definitions

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i k : Nat} {m : Ram}

theorem Ready.workDirectory (h : Ready w m) : FsRun.WorkDir m :=
  ⟨h.works.1,h.works.2.1,h.works.2.2.1,h.works.2.2.2.1,h.works.2.2.2.2⟩

theorem Actual.rows {len x} (h : Actual len x a) :
    Frame (fun p => Registry.freeBytes p ∨ Registry.fileBytes p) x.ram a.cpu.external := by
  apply h.frame.mono
  intro p hp
  have r : 0x20d210 ≤ p.toNat ∧ p.toNat < 0x222ae0 := by
    rcases hp with free | files
    · have := Registry.free_bounds free
      omega
    exact Registry.file_bounds files
  exact ⟨.inl (.inl (by omega)),by unfold intact Allocation.Region Window; omega⟩

theorem Actual.clock {len x} (h : Actual len x a) :
    Frame (Window 0x629940 56) x.ram a.cpu.external := by
  apply h.frame.mono
  intro p hp
  unfold Window at hp
  exact ⟨.inl (.inl (by omega)),by unfold intact Allocation.Region Window; omega⟩

variable [Kernel.Proofs.NetworkConfig]

structure Returned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k i : Nat) (a : PlatformState) : Prop where
  before : RunGuardCold.At w e sig b k (traceWith e sig b k)
  paging : RunCold.Exit w e sig b k
  lower : k + cost (bootSecretKeyLen w) ≤ i
  afterAt : RunGuardCold.At w e sig b i a
  out : Actual (bootSecretKeyLen w) (view (traceWith e sig b k)) a
  ready : Ready w a.cpu.external

theorem Returned.ret (h : Returned w e sig b k i a) :
    RunIngress.RamfsReturn e sig b a k :=
  h.out.returned h.paging.1.2.2.2

theorem Returned.start (h : Returned w e sig b k i a) (hb : Booted pin w e b) :
    NicExec.Start w e a := h.ret.start hb h.afterAt.base

def total (w : InitialWorld) : Nat := 2223037 + cost (bootSecretKeyLen w)

end Kernel.Proofs.Direct.Ramfs
