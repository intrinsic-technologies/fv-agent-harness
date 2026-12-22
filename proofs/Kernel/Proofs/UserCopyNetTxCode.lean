import Kernel.Proofs.UserCopyNetTxTail
import Kernel.Proofs.VisitTxSendDescriptor

namespace Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Layout
open _root_.Kernel.Proofs.Direct _root_.Kernel.Proofs.Direct.SlotModel
open _root_.Kernel.Proofs.Direct.SlotModel.NetRun.Send
open _root_.Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute (Stamp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

inductive Program (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Program w D J 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} : _root_.Kernel.Proofs.Direct.SlotModel.HighCert.Origin D J x pc op →
      _root_.Kernel.Proofs.Direct.HighCert.PublicAt w D x op → x.pc = pc → op.guard x → Stamp False pc op →
      (∀ s q v, (q,v) ∈ (op.eval x s).write.journal → ¬ Untouched q) →
      (∀ s, Program w D J n ((op.eval x s).apply x) Q) → Program w D J (n+1) x Q

end Kernel.Proofs.CopyNetTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor

copy_tx_cert
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.prepare
