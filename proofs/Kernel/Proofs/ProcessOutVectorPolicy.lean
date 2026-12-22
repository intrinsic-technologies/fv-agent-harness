import Kernel.Proofs.ProcessOutVectorInvariant
import Kernel.Proofs.PlanHistory
import Kernel.Proofs.RunGuardCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel
open SlotModel.VectorIO.Writev (Caller WritevDone)
set_option autoImplicit false

structure VectorPolicy where
  eligible : Ram → Fin 16 → Addr → Prop
  channels : ∀ {m n i fd}, eligible m i fd → Direct.FsRun.SameChannels m n → eligible n i fd
  check : InitialWorld → PlatformEnv → SignalSchedule → Prop → Check
  step : ∀ {w e sig C j a c o},
    OutSeg w e sig C (HighCopy.PoolLog w) j a c o →
    Frame Direct.FsRun.TableBytes a.cpu.external c.cpu.external →
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external → check w e sig C j a c o
  keep : Ram → Prop
  frame : ∀ {m n}, Frame Direct.FsRun.Records m n → keep m → keep n

namespace VectorPolicy

structure Plan (p : VectorPolicy) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (C : Prop) (n j : Nat) (a : PlatformState) (R : Resume.Post) : Prop where
  path : Resume.PlanCost e sig (p.check w e sig C) n j a
    (fun l c => R l c ∧ (p.keep a.cpu.external → p.keep c.cpu.external))

variable {p : VectorPolicy} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {n j : Nat} {a : PlatformState} {R S : Resume.Post}

theorem Plan.here (r : R j a) : p.Plan w e sig C 0 j a R :=
  ⟨.here ⟨r,id⟩⟩

theorem Plan.weaken (h : p.Plan w e sig C n j a R) (f : ∀ {l c}, R l c → S l c) :
    p.Plan w e sig C n j a S :=
  ⟨h.path.weaken fun r => ⟨f r.1,r.2⟩⟩

theorem Plan.bindVariable (h : p.Plan w e sig C n j a R)
    (next : ∀ {l c}, R l c → ∃ m, p.Plan w e sig C m l c S) :
    ∃ m, p.Plan w e sig C (n+m) j a S := by
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable
    (S := fun l c => S l c ∧ (p.keep a.cpu.external → p.keep c.cpu.external))
    h.path fun r => by
      obtain ⟨m,tail⟩ := next r.1
      exact ⟨m,tail.path.weaken fun s => ⟨s.1,fun init => s.2 (r.2 init)⟩⟩
  exact ⟨m,⟨path⟩⟩

def Scalar (p : VectorPolicy) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {i : Fin 16} {s ret : Addr} {k : Nat} {C : Prop},
    EnvValid c6iMetalLayout e → valid w → (C → i ≠ 0) →
    DwordCompare.Write.Source w i s ret (view a) → p.eligible a.cpu.external i (view a).regs[6] →
    SlotModel.HighCert.Ready w e a → Trap.Segments a → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ p.Plan w e sig C n k a (fun _ c =>
      SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (DwordCompare.Write.RawPost w (view a) i s ret) c ∧ Direct.SysTransition.kernelCode c.cpu.CS)

def Vector (p : VectorPolicy) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {i : Fin 16} {t ret : Addr} {j : Nat} {C : Prop},
    EnvValid c6iMetalLayout e → Caller t ret (view a) → VectorIO.Env i t (view a) →
    0x1220070 ≤ t.toNat → (C → i ≠ 0) → p.eligible a.cpu.external i (view a).regs[6] →
    SlotModel.HighCert.Ready w e a → Trap.Segments a → Direct.FsRun.RuntimeTables w a.cpu.external →
    DwordCompare.Write.Resources a.cpu.external → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ p.Plan w e sig C n j a (fun _ c =>
      SlotModel.HighCert.TrapResult (fun _ => False) w e a (WritevDone w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

end VectorPolicy
end Kernel.Proofs.Direct.ProcessOutside
