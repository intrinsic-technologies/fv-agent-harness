import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.Bounded
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def Workspace (W : Addr → Prop) (p : Addr) : Prop := SlotModel.Workspace p ∧ W p

variable {W : Addr → Prop}

theorem Workspace.slot {p : Addr} (h : Workspace W p) : SlotModel.Workspace p := h.1

theorem Workspace.input {p : Addr} (h : Workspace W p) : Inputs p := h.1.input

def Wide (W : Addr → Prop) (p : Addr) : Prop :=
  SlotModel.Workspace p ∧ ∀ q : Addr, q.toNat + 8 = p.toNat → W q

theorem Wide.input {p : Addr} (h : Wide W p) : Inputs p := h.1.input

theorem Wide.sub {a : Addr} {len : Nat} (h : Inside (Wide W) a len) (off n : Nat)
    (fit : off+n ≤ len) (below : decide (off+n+8 ≤ len) = true) :
    Inside (Workspace W) (a + BitVec.ofNat 64 off) n := by
  have bound := h.1
  have stop := of_decide_eq_true below
  have sub := h.sub off n fit
  refine ⟨sub.1, sub.2.1, fun p lo hi => ⟨(sub.2.2 p lo hi).1, ?_⟩⟩
  rw [addr_sum a off (by omega)] at lo hi
  have next := addr_sum p 8 (by omega)
  exact (h.2.2 (p + BitVec.ofNat 64 8) (by rw [next]; omega) (by rw [next]; omega)).2 p next.symm

theorem belowWord : true = true := rfl

def Allowed (W : Addr → Prop) : Write → Prop
  | .none => True
  | .store (n := n) p _ => Inside (Workspace W) p (n/8)

theorem Allowed.dest {d : Write} {p : Addr} {b : UInt8} (h : Allowed W d)
    (hit : (p,b) ∈ d.journal) : Workspace W p := by
  cases d with
  | none => cases hit
  | @store n a v =>
    change Inside (Workspace W) a (n/8) at h
    obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp hit
    exact h.byte i hi

inductive Cert (W : Addr → Prop) : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Cert W 0 x Q
  | step {n x Q pc op} : Site pc op → x.pc = pc → op.guard x →
      (∀ sample, Allowed W (op.eval x sample).write) →
      (∀ sample, Cert W n ((op.eval x sample).apply x) Q) → Cert W (n+1) x Q

section
variable {x : View} {Q R : View → Prop} {n k : Nat}

theorem Cert.bind (h : Cert W n x Q)
    (next : ∀ y, Q y → Cert W k y R) : Cert W (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step site ip g allowed _ ih =>
    rw [Nat.succ_add]
    exact .step site ip g allowed fun sample => ih sample next

theorem Cert.weaken (h : Cert W n x Q) (f : ∀ y, Q y → R y) :
    Cert W n x R := h.bind (k := 0) fun y hy => .done (f y hy)

end

variable {n : Nat} {x : View} {Q : View → Prop} {pc : Addr}

theorem Cert.silent {op : Form} (only : ∀ sample, Allowed W (op.eval x sample).write)
    (site : Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (tail : ∀ sample, Cert W n ((op.eval x sample).apply x) Q) : Cert W (n+1) x Q :=
  .step site ip g only tail

theorem Cert.push {r : UInt8} (site : Site pc (Form.push r))
    (ip : x.pc = pc) (g : Inside (Workspace W) (x.sp-8) 8)
    (tail : ∀ sample, Cert W n (((Form.push r).eval x sample).apply x) Q) : Cert W (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

theorem Cert.pushX {rex r : UInt8} (site : Site pc (Form.pushX rex r))
    (ip : x.pc = pc) (g : Inside (Workspace W) (x.sp-8) 8)
    (tail : ∀ sample, Cert W n (((Form.pushX rex r).eval x sample).apply x) Q) : Cert W (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

theorem Cert.callStep {d : BitVec 32} (site : Site pc (Form.call d)) (ip : x.pc = pc)
    (g : Inside (Workspace W) (x.sp-8) 8 ∧ (x.pc+5+d.signExtend 64).toNat < 2^30)
    (tail : ∀ sample, Cert W n (((Form.call d).eval x sample).apply x) Q) : Cert W (n+1) x Q :=
  .step site ip ⟨g.1.mono fun _ => Workspace.slot,g.2⟩ (fun _ => g.1) tail

theorem Cert.storeImm {rex : UInt8} {am : AddrMode} {v : BitVec 32}
    (site : Site pc (Form.storeImm rex am v)) (ip : x.pc = pc)
    (g : Inside (Workspace W) (x.ea am (7+am.tail.length)) 8)
    (tail : ∀ sample, Cert W n (((Form.storeImm rex am v).eval x sample).apply x) Q) :
    Cert W (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

theorem Cert.store32 {r : BitVec 3} {am : AddrMode} (site : Site pc (Form.store32 r am))
    (ip : x.pc = pc) (g : Inside (Workspace W) (x.ea am (2+am.tail.length)) 4)
    (tail : ∀ sample, Cert W n (((Form.store32 r am).eval x sample).apply x) Q) : Cert W (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

theorem Cert.store64 {rex : UInt8} {r : BitVec 3} {am : AddrMode}
    (site : Site pc (Form.store64 rex r am)) (ip : x.pc = pc)
    (g : Inside (Workspace W) (x.ea am (3+am.tail.length)) 8)
    (tail : ∀ sample, Cert W n (((Form.store64 rex r am).eval x sample).apply x) Q) :
    Cert W (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

theorem Cert.store8 {r : BitVec 3} {am : AddrMode} (site : Site pc (Form.store8 r am))
    (ip : x.pc = pc) (g : Inside (Workspace W) (x.ea am (2+am.tail.length)) 1)
    (tail : ∀ sample, Cert W n (((Form.store8 r am).eval x sample).apply x) Q) : Cert W (n+1) x Q :=
  .step site ip (g.mono fun _ => Workspace.slot) (fun _ => g) tail

namespace Form

def store8 (W : Addr → Prop) (r : BitVec 3) (am : AddrMode) : Form :=
  { SlotModel.Form.store8 r am with
    guard := fun x => Inside (Workspace W) (x.ea am (2+am.tail.length)) 1 }

def push (W : Addr → Prop) (op : UInt8) : Form :=
  { SlotModel.Form.push op with guard := fun x => Inside (Workspace W) (x.sp-8) 8 }

def pushX (W : Addr → Prop) (rex op : UInt8) : Form :=
  { SlotModel.Form.pushX rex op with guard := fun x => Inside (Workspace W) (x.sp-8) 8 }

def call (W : Addr → Prop) (d : BitVec 32) : Form :=
  { SlotModel.Form.call d with
    guard := fun x =>
      Inside (Workspace W) (x.sp-8) 8 ∧ (x.pc+5+d.signExtend 64).toNat < 2^30 }

def storeImm (W : Addr → Prop) (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form :=
  { SlotModel.Form.storeImm rex am v with
    guard := fun x =>
      Inside (Workspace W) (x.ea am (7+am.tail.length)) 8 }

def store32 (W : Addr → Prop) (r : BitVec 3) (am : AddrMode) : Form :=
  { SlotModel.Form.store32 r am with
    guard := fun x =>
      Inside (Workspace W) (x.ea am (2+am.tail.length)) 4 }

def store64 (W : Addr → Prop) (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  { SlotModel.Form.store64 rex r am with
    guard := fun x =>
      Inside (Workspace W) (x.ea am (3+am.tail.length)) 8 }
end Form
end Kernel.Proofs.Direct.SlotModel.Bounded
