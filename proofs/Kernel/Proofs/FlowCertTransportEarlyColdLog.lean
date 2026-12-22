import Kernel.Proofs.EntryRestoreHandoffRoles
import Kernel.Proofs.NicBarEarlyRule
import Kernel.Proofs.ProcRecoveryPresent

namespace Kernel.Proofs.Direct.NetRun.Early.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open LoaderBoundary
open LoaderBoundary.Direction (Marked)
open EntryRestore.Handoff (StringReady)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c model : PlatformState} {x : View} {i j k n m : Nat}
  {Q R : View → Prop} {S : Resume.Post}

inductive Log (S₀ : Addr → Form → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Log S₀ 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      S₀ pc op → x.pc = pc → op.guard x →
      (∀ q, Early.Journal (op.eval x q).write.journal) →
      (∀ q, Log S₀ n ((op.eval x q).apply x) Q) → Log S₀ (n+1) x Q

variable {pc : Addr} {S₀ : Addr → Form → Prop}

theorem Log.atPc (ip : x.pc = pc) (h : Log S₀ n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    Log S₀ n x Q := by
  rw [← ip] at h
  exact h

theorem Log.bind (h : Log S₀ n x Q) (next : ∀ y, Q y → Log S₀ k y R) :
    Log S₀ (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | issue site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g safe fun q => ih q next

theorem Log.weaken {F : Addr → Form → Prop} (h : Log F n x Q)
    (f : ∀ y, Q y → R y) : Log F n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

abbrev LowGuard := Log (Early.Site (Marked LoaderBoundary.Site))

theorem LowGuard.ofDirect (h : DirGuard n x Q) : LowGuard n x Q := by
  induction h with
  | done result => exact .done result
  | issue site ip g safe _ ih => exact .issue (dirOfDirect site) ip g safe ih

theorem LowGuard.keep (h : LowGuard n x Q) :
    Log (Early.Site LoaderBoundary.Site) n x (KeepsDirection x Q) := by
  induction h with
  | done result => exact .done ⟨result,rfl⟩
  | issue site ip g safe _ ih =>
    refine .issue ⟨site.original.1,site.skip,site.rx⟩ ip g safe ?_
    intro sample
    exact (ih sample).weaken fun _ out => ⟨out.1,out.2.trans (site.original.2 _ sample)⟩

theorem LowGuard.present {n : Nat} {Q : View → Prop} (h : LowGuard n x Q)
    (pres : Direct.Present x.ram) : LowGuard n x (fun y => Q y ∧ Direct.Present y.ram) := by
  induction h with
  | done p => exact .done ⟨p,pres⟩
  | @issue _ u _ _ op site ip g safe _ ih =>
    exact .issue site ip g safe fun s => ih s fun a ha =>
      ProcRecovery.effectBacked u (op.eval u s) a (pres a ha)

end Kernel.Proofs.Direct.NetRun.Early.Cold
