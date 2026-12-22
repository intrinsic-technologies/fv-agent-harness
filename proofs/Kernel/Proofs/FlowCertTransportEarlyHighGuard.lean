import Kernel.Proofs.HighCertBootGuard
import Kernel.Proofs.NicBarEarlyRule
import Kernel.Proofs.SysTransitionCopyOutEntry

namespace Kernel.Proofs.Direct.NetRun.Early.High
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Registry
open Kernel.Proofs.Registry.PC.High (Origin Controlled PublicTrack)
open Kernel.Proofs.Registry.PC.High.Guard (RecordedStep)
open LoaderBoundary (KeepsDirection)
open SlotModel.SysTransition (RxOut)
open LoaderBoundary.Direction (Marked Preserves)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

inductive Guard (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Guard w D J 0 x Q
  | step {n x Q pc op} : Origin D J x pc op →
      (pc ≠ FsRun.lm.rxCopyEntryPc ∨ RxOut x.regs[2]) →
      HighCert.PublicAt w D x op →
      Preserves op → x.pc = pc → op.guard x →
      (∀ sample, Early.Journal (op.eval x sample).write.journal) →
      (∀ sample, Guard w D J n ((op.eval x sample).apply x) Q) → Guard w D J (n+1) x Q

variable {w : InitialWorld} {D : Addr → Prop} {J L : Addr → UInt8 → Prop}
  {op : Form} {pc : Addr} {x : View} {Q R : View → Prop} {n k : Nat}
  {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {a b c : PlatformState}
  {o : StepObs}

theorem Guard.issueSafe (site : PC.Site (Marked Direct.Site) pc op)
    (ok : pc ≠ FsRun.lm.rxCopyEntryPc ∨ RxOut x.regs[2]) (ip : x.pc = pc) (g : op.guard x)
    (safe : ∀ sample, Early.Journal (op.eval x sample).write.journal)
    (next : ∀ sample, Guard w D J n ((op.eval x sample).apply x) Q) :
    Guard w D J (n+1) x Q :=
  let origin : Origin D J x pc op := .direct ⟨site.original.1,site.skip⟩
  .step origin ok ((HighCert.Public.direct site.original.1.stable).atView origin.original.stable)
    site.original.2 ip g safe next

theorem Guard.issue (site : Early.Site (Marked Direct.Site) pc op) (ip : x.pc = pc) (g : op.guard x)
    (safe : ∀ sample, Early.Journal (op.eval x sample).write.journal)
    (next : ∀ sample, Guard w D J n ((op.eval x sample).apply x) Q) :
    Guard w D J (n+1) x Q :=
  Guard.issueSafe ⟨site.original,site.skip⟩ (.inl site.rx) ip g safe next

theorem Guard.memory (site : Early.Site (Marked (HighCert.Site D)) pc op) (pub : HighCert.Public w op)
    (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (safe : ∀ sample, Early.Journal (op.eval x sample).write.journal)
    (next : ∀ sample, Guard w D J n ((op.eval x sample).apply x) Q) :
    Guard w D J (n+1) x Q :=
  .step (.memory ⟨site.original.1,site.skip⟩ log) (.inl site.rx) (pub.atView site.original.1.stable)
    site.original.2 ip g safe next

theorem Guard.ofGuard (proof : DirGuard n x Q) : Guard w D J n x Q := by
  induction proof with
  | done p => exact .done p
  | issue site ip g safe _ ih => exact .issue site ip g safe ih

theorem Guard.original (proof : Guard w D J n x Q) : PublicTrack w D J n x Q := by
  induction proof with
  | done p => exact .done p
  | step site _ pub _ ip g _ _ ih => exact .step site pub ip g ih

theorem Guard.logMono (proof : Guard w D J n x Q) (f : ∀ p v, J p v → L p v) :
    Guard w D L n x Q := by
  induction proof with
  | done p => exact .done p
  | step site rx pub df ip g safe _ ih => exact .step (site.logMono f) rx pub df ip g safe ih

theorem Guard.bind (h : Guard w D J n x Q) (next : ∀ y, Q y → Guard w D J k y R) :
    Guard w D J (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | step site rx pub df ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .step site rx pub df ip g safe fun sample => ih sample next

theorem Guard.weaken (h : Guard w D J n x Q) (f : ∀ y, Q y → R y) : Guard w D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem Guard.present (run : Guard w D J n x Q) (p : Present x.ram) :
    Guard w D J n x (fun y => Q y ∧ Present y.ram) := by
  induction run with
  | done q => exact .done ⟨q,p⟩
  | @step _ u _ _ op site rx pub df ip g safe _ ih =>
    exact .step site rx pub df ip g safe fun sample => ih sample fun a ha =>
      ProcRecovery.effectBacked u (op.eval u sample) a (p a ha)

theorem Guard.direction (h : Guard w D J n x Q) : Guard w D J n x (KeepsDirection x Q) := by
  induction h with
  | done p => exact .done ⟨p,rfl⟩
  | step site rx pub df ip g safe _ ih =>
    refine .step site rx pub df ip g safe fun sample => ?_
    exact (ih sample).weaken fun _ post => ⟨post.1,post.2.trans (df _ sample)⟩

theorem Guard.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → Guard w D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    Guard w D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem Guard.atPc (eq : x.pc = pc) (p : Guard w D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    Guard w D J n x Q := by
  rw [← eq] at p
  exact p

end Kernel.Proofs.Direct.NetRun.Early.High
