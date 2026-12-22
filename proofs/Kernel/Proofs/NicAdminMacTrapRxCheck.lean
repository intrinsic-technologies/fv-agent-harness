import Kernel.Proofs.NicAdminMacTrackRxSource
import Kernel.Proofs.SysTransitionReadTrapPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def RxEdge : Check := fun _ a _ _ =>
  a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∨ StackCopy.RxOutAt (regRdx a.cpu)

def WithRx (Kc : Check) : Check := fun k a c o => Kc k a c o ∧ RxEdge k a c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n i k : Nat} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop}
  {x : View} {a b c : PlatformState} {o : StepObs} {Kc : Check} {I : Resume.Post}

inductive TrapCodeX (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (Kc : Check) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → TrapCodeX D J w e sig Kc 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      HighCert.Origin D J x pc op → HighCert.PublicAt w D x op →
      pc ≠ KernelLinkMap.pinned.execCloexecPc → StackCopy.RxSiteAt pc x →
      (∀ {k a c o}, HighCert.TrapWitness D J w e sig k a c o x pc op → Kc k a c o) →
      x.pc = pc → op.guard x →
      (∀ sample, HighCert.Journal J (op.eval x sample).write →
        TrapCodeX D J w e sig Kc n ((op.eval x sample).apply x) Q) →
      TrapCodeX D J w e sig Kc (n+1) x Q

def CodeCursorX (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (Kc : Check) (start : PlatformState)
    (I : Resume.Post) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => HighCert.Ready w e b ∧ Trap.Segments b ∧ Kept start b ∧ DataKept start b ∧
    Trap.Caches start b ∧ Direct.HighCert.Backing start.cpu.external b.cpu.external ∧ I i b ∧
    ∃ x, TrapCodeX D J w e sig Kc n x Q ∧ HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem ATrackC.trapCodeX (h : HighCert.ATrackC w C K D J n x Q) :
    TrapCodeX D J w e sig (TameKcR C K e sig) n x Q := by
  induction h with
  | done p => exact .done p
  | @issue n z _ pc op site ip g st t _ ih =>
    have o : HighCert.Origin D J z pc op := .direct site
    refine .step o ((Direct.HighCert.Public.direct site.stable).atView o.stable) t.1.1 t.2
      (fun step => ⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.1.2⟩,fun _ => trap_readsDirect step site⟩)
      ip g fun sample _ => ih sample
  | @memory n z _ pc op site pub priv ip g logz st t _ ih =>
    have o : HighCert.Origin D J z pc op := .memory site logz
    refine .step o (pub.atView site.stable) t.1.1 t.2
      (fun step => ⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.1.2⟩,
        fun c => trap_readsMemory step site fun _ _ _ => priv c _⟩)
      ip g fun sample _ => ih sample

theorem ATrackX.trapCodeX (h : HighCert.ATrackX w C K D J n x Q) :
    TrapCodeX D J w e sig (TameKcR C K e sig) n x Q :=
  ATrackC.trapCodeX h.toC

theorem CodeCheck.dropRx (h : CodeCheck D J w e sig (WithRx Kc) k a c o) :
    CodeCheck D J w e sig Kc k a c o :=
  ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
