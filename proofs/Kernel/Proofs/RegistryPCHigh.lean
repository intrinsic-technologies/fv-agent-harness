import Kernel.Proofs.RegistryPC
import Kernel.Proofs.HighCertPublic

namespace Kernel.Proofs.Registry.PC.High
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct
open Direct.HighCert (Public PublicAt Recorded)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

abbrev Site (D : Addr → Prop) := PC.Site (HighCert.Site D)

inductive Origin (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (x : View) (pc : Addr) (op : Form) : Prop
  | direct : PC.Site Direct.Site pc op → Origin D J x pc op
  | memory : Site D pc op → Recorded J x op → Origin D J x pc op
  | dma : PC.Site FlowCert.DmaSite pc op → Recorded J x op → Origin D J x pc op

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {op : Form} {pc : Addr} {x : View} {Q R : View → Prop} {n k : Nat}

theorem Origin.original (h : Origin D J x pc op) : HighCert.Origin D J x pc op := by
  cases h with
  | direct s => exact .direct s.original
  | memory s log => exact .memory s.original log
  | dma s log => exact .dma s.original log

theorem Origin.skip (h : Origin D J x pc op) : pc ≠ KernelLinkMap.pinned.execCloexecPc := by
  cases h with
  | direct s => exact s.skip
  | memory s _ => exact s.skip
  | dma s _ => exact s.skip

inductive PublicTrack (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → PublicTrack w D J 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} : Origin D J x pc op → PublicAt w D x op → x.pc = pc → op.guard x →
      (∀ sample, PublicTrack w D J n ((op.eval x sample).apply x) Q) → PublicTrack w D J (n+1) x Q

namespace PublicTrack

theorem memory (site : Site D pc op) (pub : Public w op) (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (next : ∀ sample, PublicTrack w D J n ((op.eval x sample).apply x) Q) :
    PublicTrack w D J (n+1) x Q := .step (.memory site log) (pub.atView site.original.stable) ip g next

theorem original (h : PublicTrack w D J n x Q) : HighCert.PublicTrack w D J n x Q := by
  induction h with
  | done p => exact .done p
  | step s pub eq g _ ih => exact .step s.original pub eq g ih

theorem next (h : PublicTrack w D J n x Q) (more : n ≠ 0) :
    x.pc ≠ KernelLinkMap.pinned.execCloexecPc := by
  cases h with
  | done => exact (more rfl).elim
  | step site _ ip _ _ => exact ip.symm ▸ site.skip

theorem bind (h : PublicTrack w D J n x Q) (next : ∀ y, Q y → PublicTrack w D J k y R) :
    PublicTrack w D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step s pub eq g _ ih =>
    rw [Nat.succ_add]
    exact .step s pub eq g fun sample => ih sample next

theorem weaken (h : PublicTrack w D J n x Q) (f : ∀ y, Q y → R y) : PublicTrack w D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

end PublicTrack

end Kernel.Proofs.Registry.PC.High
