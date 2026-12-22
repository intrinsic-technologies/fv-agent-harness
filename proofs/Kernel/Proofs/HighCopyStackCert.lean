import Kernel.Proofs.HighCopySlot
import Kernel.Proofs.HighCopyReceive

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def Workspace (p : Addr) : Prop := 0x1220000 ≤ p.toNat ∧ p.toNat < 0x1240000

theorem Workspace.slot {p : Addr} (h : Workspace p) : SlotModel.Workspace p :=
  .inr (.inl h)

theorem Workspace.input {p : Addr} (h : Workspace p) : Inputs p := h.slot.input

theorem Workspace.service {p : Addr} (h : Workspace p) : ¬ Direct.HighCopy.serviceBytes p := by
  unfold Workspace at h
  unfold Direct.HighCopy.serviceBytes Window
  omega

def Allowed : Write → Prop
  | .none => True
  | .store (n := n) p _ => Inside Workspace p (n/8)

theorem Allowed.dest {d : Write} {p : Addr} {b : UInt8} (h : Allowed d)
    (hit : (p,b) ∈ d.journal) : Workspace p := by
  cases d with
  | none => cases hit
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp hit
    exact h.byte i hi

inductive Cert : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Cert 0 x Q
  | step {n x Q pc op} : Site pc op → x.pc = pc → op.guard x →
      (∀ sample, Allowed (op.eval x sample).write) →
      (∀ sample, Cert n ((op.eval x sample).apply x) Q) → Cert (n+1) x Q

section
variable {x : View} {Q R : View → Prop} {n k : Nat}

theorem Cert.bind (h : Cert n x Q)
    (next : ∀ y, Q y → Cert k y R) : Cert (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step site ip g allowed _ ih =>
    rw [Nat.succ_add]
    exact .step site ip g allowed fun sample => ih sample next

theorem Cert.weaken (h : Cert n x Q) (f : ∀ y, Q y → R y) :
    Cert n x R := h.bind (k := 0) fun y hy => .done (f y hy)

end

variable {n : Nat} {x : View} {Q : View → Prop} {pc : Addr}

theorem Cert.silent {op : Form} (only : ∀ sample, Allowed (op.eval x sample).write)
    (site : Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (tail : ∀ sample, Cert n ((op.eval x sample).apply x) Q) : Cert (n+1) x Q :=
  .step site ip g only tail

theorem Cert.push {r : UInt8} (site : Site pc (Form.push r))
    (ip : x.pc = pc) (g : Inside Workspace (x.sp-8) 8)
    (tail : ∀ sample, Cert n (((Form.push r).eval x sample).apply x) Q) : Cert (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

theorem Cert.pushX {rex r : UInt8} (site : Site pc (Form.pushX rex r))
    (ip : x.pc = pc) (g : Inside Workspace (x.sp-8) 8)
    (tail : ∀ sample, Cert n (((Form.pushX rex r).eval x sample).apply x) Q) : Cert (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

theorem Cert.callStep {d : BitVec 32} (site : Site pc (Form.call d)) (ip : x.pc = pc)
    (g : Inside Workspace (x.sp-8) 8 ∧ (x.pc+5+d.signExtend 64).toNat < 2^30)
    (tail : ∀ sample, Cert n (((Form.call d).eval x sample).apply x) Q) : Cert (n+1) x Q :=
  .step site ip ⟨g.1.mono fun _ => Workspace.slot,g.2⟩ (fun _ => g.1) tail

theorem Cert.storeImm {rex : UInt8} {am : AddrMode} {v : BitVec 32}
    (site : Site pc (Form.storeImm rex am v)) (ip : x.pc = pc)
    (g : Inside Workspace (x.ea am (7+am.tail.length)) 8)
    (tail : ∀ sample, Cert n (((Form.storeImm rex am v).eval x sample).apply x) Q) :
    Cert (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

theorem Cert.store32 {r : BitVec 3} {am : AddrMode} (site : Site pc (Form.store32 r am))
    (ip : x.pc = pc) (g : Inside Workspace (x.ea am (2+am.tail.length)) 4)
    (tail : ∀ sample, Cert n (((Form.store32 r am).eval x sample).apply x) Q) : Cert (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

theorem Cert.store64 {rex : UInt8} {r : BitVec 3} {am : AddrMode}
    (site : Site pc (Form.store64 rex r am)) (ip : x.pc = pc)
    (g : Inside Workspace (x.ea am (3+am.tail.length)) 8)
    (tail : ∀ sample, Cert n (((Form.store64 rex r am).eval x sample).apply x) Q) :
    Cert (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

namespace Form
def push (op : UInt8) : Form :=
  { SlotModel.Form.push op with guard := fun x => Inside Workspace (x.sp-8) 8 }

def pushX (rex op : UInt8) : Form :=
  { SlotModel.Form.pushX rex op with guard := fun x => Inside Workspace (x.sp-8) 8 }

def call (d : BitVec 32) : Form :=
  { SlotModel.Form.call d with
    guard := fun x =>
      Inside Workspace (x.sp-8) 8 ∧ (x.pc+5+d.signExtend 64).toNat < 2^30 }

def storeImm (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form :=
  { SlotModel.Form.storeImm rex am v with
    guard := fun x =>
      Inside Workspace (x.ea am (7+am.tail.length)) 8 }

def store32 (r : BitVec 3) (am : AddrMode) : Form :=
  { SlotModel.Form.store32 r am with
    guard := fun x =>
      Inside Workspace (x.ea am (2+am.tail.length)) 4 }

def store64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  { SlotModel.Form.store64 rex r am with
    guard := fun x =>
      Inside Workspace (x.ea am (3+am.tail.length)) 8 }
end Form
end Kernel.Proofs.Direct.SlotModel.StackOnly
