import Kernel.Proofs.HighCertSlot
import Kernel.Proofs.HighCertDma
import Kernel.Proofs.SlotModelDma

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def Journal (J : Addr → UInt8 → Prop) (d : Write) : Prop :=
  ∀ p v, (p,v) ∈ d.journal → ¬ Workspace p → J p v

def Recorded (J : Addr → UInt8 → Prop) (x : View) (op : Form) : Prop :=
  ∀ sample, Journal J (op.eval x sample).write

inductive Origin (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (x : View) (pc : Addr) (op : Form) : Prop
  | direct : SlotModel.Site pc op → Origin D J x pc op
  | memory : Site D pc op → Recorded J x op → Origin D J x pc op
  | dma : FlowCert.DmaSite pc op → Recorded J x op → Origin D J x pc op

inductive DmaTrack (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → DmaTrack D J 0 x Q
  | step {n x Q pc op} : Origin D J x pc op → x.pc = pc → op.guard x →
      (∀ sample, DmaTrack D J n ((op.eval x sample).apply x) Q) → DmaTrack D J (n+1) x Q

variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {n k : Nat} {x y : View}
variable {Q R : View → Prop} {pc : Addr} {op : Form} {m : Ram} {d : Write}

theorem Allowed.direct (h : SlotModel.Allowed d) (back : Present m) : Allowed m d := by
  cases d with
  | none => trivial
  | @store n a v =>
    change Inside Workspace a (n/8) at h
    exact ⟨a,.inr ⟨rfl,h.mono (fun _ hp => .inl hp)⟩,
      fun i hi => back _ (Workspace.input (h.byte i hi))⟩

slot_rule HighCert.Allowed.dma
slot_rule HighCert.Origin.bytes
slot_rule HighCert.Origin.trace
slot_rule HighCert.Origin.stable
slot_rule HighCert.Origin.checked
slot_rule HighCert.DmaTrack.issue
slot_rule HighCert.DmaTrack.memory
slot_rule HighCert.DmaTrack.dma
slot_rule HighCert.DmaTrack.ofTrack
slot_rule HighCert.DmaTrack.ofDirect
slot_rule HighCert.DmaTrack.bind
slot_rule HighCert.DmaTrack.weaken
slot_rule HighCert.DmaTrack.iterate
slot_rule HighCert.DmaTrack.atPc

end Kernel.Proofs.Direct.SlotModel.HighCert
