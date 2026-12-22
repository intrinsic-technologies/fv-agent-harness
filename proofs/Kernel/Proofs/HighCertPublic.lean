import Kernel.Proofs.HighCertSlotDma
import Kernel.Proofs.Replay

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def Public (w : InitialWorld) (op : Form) : Prop :=
  valid w → ∀ (x : View) (m : Ram), Frame (fun p => ¬ w.inPayload 3 p) x.ram m →
    op.guard x → op.guard {x with ram := m} ∧
      ∀ sample, op.eval {x with ram := m} sample = op.eval x sample

def PublicAt (w : InitialWorld) (D : Addr → Prop) (x : View) (op : Form) : Prop :=
  valid w → ∀ {y : View}, Matches D x y → op.guard x → ∀ (m : Ram),
    Frame (fun p => ¬ w.inPayload 3 p) y.ram m →
      op.guard {y with ram := m} ∧ ∀ sample, op.eval {y with ram := m} sample = op.eval x sample

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {op : Form} {pc : Addr} {x : View} {Q R : View → Prop} {n k : Nat}

theorem Public.atView (h : Public w op) (loc : Local D op) : PublicAt w D x op := by
  intro hw y hy g m frame
  obtain ⟨gy,same⟩ := loc hy g
  obtain ⟨gm,eq⟩ := h hw y m frame gy
  exact ⟨gm,fun sample => (eq sample).trans (same sample)⟩

theorem Public.direct (loc : Direct.Local op) : Public w op := by
  intro hw x m frame g
  exact loc (x := x) (y := {x with ram := m})
    ⟨rfl,rfl,rfl,frame.mono fun p hp => outside_payload hw 3 p (.inr (.inr hp))⟩ g

def Protects (w : InitialWorld) (J : Addr → UInt8 → Prop) : Prop :=
  ∀ p v, J p v → ¬ Fixed w p

theorem Journal.frame {d : Write} (log : Journal J d) (hw : valid w)
    (safe : Protects w J) (m : Ram) : Frame (Fixed w) m (d.ram m) := by
  cases d with
  | none => exact .refl _
  | @store n a v =>
    intro p hp
    apply memStore_getElem?_of_ne
    intro i hi eq
    exact safe p _ (log p (storedByte v i)
      ((BusMemory.entry_iff a p v _).mpr ⟨i,hi,eq,rfl⟩) (Workspace.fixed hw hp)) hp

theorem Origin.change {y : View} (site : Origin D J x pc op)
    (eq : ∀ sample, op.eval y sample = op.eval x sample) : Origin D J y pc op := by
  have move : Recorded J x op → Recorded J y op := by
    intro log sample
    rw [eq]
    exact log sample
  cases site with
  | direct s => exact .direct s
  | memory s log => exact .memory s (move log)
  | dma s log => exact .dma s (move log)

inductive PublicTrack (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → PublicTrack w D J 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} : Origin D J x pc op → PublicAt w D x op → x.pc = pc → op.guard x →
      (∀ sample, PublicTrack w D J n ((op.eval x sample).apply x) Q) → PublicTrack w D J (n+1) x Q

namespace PublicTrack

theorem issue (site : Direct.Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (next : ∀ sample, PublicTrack w D J n ((op.eval x sample).apply x) Q) :
    PublicTrack w D J (n+1) x Q :=
  let origin : Origin D J x pc op := .direct site
  .step origin ((Public.direct site.stable).atView origin.stable) ip g next

theorem memory (site : Site D pc op) (pub : Public w op) (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (next : ∀ sample, PublicTrack w D J n ((op.eval x sample).apply x) Q) :
    PublicTrack w D J (n+1) x Q := .step (.memory site log) (pub.atView site.stable) ip g next

theorem dma (site : FlowCert.DmaSite pc op) (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (next : ∀ sample, PublicTrack w D J n ((op.eval x sample).apply x) Q) :
    PublicTrack w D J (n+1) x Q :=
  let origin : Origin D J x pc op := .dma site log
  .step origin ((Public.direct site.stable).atView origin.stable) ip g next

theorem forget (h : PublicTrack w D J n x Q) : DmaTrack D J n x Q := by
  induction h with
  | done p => exact .done p
  | step s _ eq g _ ih => exact .step s eq g ih

theorem ofDirect (h : Direct.Cert n x Q) : PublicTrack w D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g _ ih => exact .issue s eq g ih

theorem bind (h : PublicTrack w D J n x Q) (next : ∀ y, Q y → PublicTrack w D J k y R) :
    PublicTrack w D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step s pub eq g _ ih =>
    rw [Nat.succ_add]
    exact .step s pub eq g fun sample => ih sample next

theorem weaken (h : PublicTrack w D J n x Q) (f : ∀ y, Q y → R y) : PublicTrack w D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → PublicTrack w D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    PublicTrack w D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem atPc (eq : x.pc = pc) (p : PublicTrack w D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    PublicTrack w D J n x Q := by
  rw [← eq] at p
  exact p

end PublicTrack

end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

export Kernel.Proofs.Direct.HighCert (Public PublicAt Protects)

slot_rule HighCert.Journal.frame
slot_rule HighCert.Origin.change

inductive PublicTrack (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → PublicTrack w D J 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} : Origin D J x pc op → PublicAt w D x op → x.pc = pc → op.guard x →
      (∀ sample, PublicTrack w D J n ((op.eval x sample).apply x) Q) → PublicTrack w D J (n+1) x Q

slot_rule HighCert.PublicTrack.issue
slot_rule HighCert.PublicTrack.memory
slot_rule HighCert.PublicTrack.dma
slot_rule HighCert.PublicTrack.forget
slot_rule HighCert.PublicTrack.ofDirect
slot_rule HighCert.PublicTrack.bind
slot_rule HighCert.PublicTrack.weaken
slot_rule HighCert.PublicTrack.iterate
slot_rule HighCert.PublicTrack.atPc
end Kernel.Proofs.Direct.SlotModel.HighCert
