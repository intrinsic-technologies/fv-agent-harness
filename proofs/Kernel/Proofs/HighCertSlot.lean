import Kernel.Proofs.HighCertSlotForms

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 7500000

export Kernel.Proofs.Direct.HighCert (Dma Readable Region Modules Support Matches Local stableByte LocalPresent Available)

namespace Form
export Kernel.Proofs.Direct.HighCert.Form (read8 load64 read8_local load64_local local_of_mem read8_present load64_present)

def store8X (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  {Direct.HighCert.Form.store8X p rex r am with
    guard := fun x => Store x.ram (x.ea am (3+am.tail.length)) p 1}

def store64 (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  {Direct.HighCert.Form.store64 p rex r am with
    guard := fun x => Store x.ram (x.ea am (3+am.tail.length)) p 8}

def storeImm (p : Addr) (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form :=
  {Direct.HighCert.Form.storeImm p rex am v with
    guard := fun x => Store x.ram (x.ea am (7+am.tail.length)) p 8}

end Form

slot_rule HighCert.Form.read8_ok
slot_rule HighCert.Form.load64_ok
slot_rule HighCert.Form.store8X_ok
slot_rule HighCert.Form.store64_ok
slot_rule HighCert.Form.storeImm_ok
slot_rule HighCert.Form.store8X_local
slot_rule HighCert.Form.store64_local
slot_rule HighCert.Form.storeImm_local
slot_rule HighCert.Form.store8X_present
slot_rule HighCert.Form.storeImm_present
slot_rule HighCert.Form.store64_present
slot_rule HighCert.ip206e70
slot_rule HighCert.ip205e1c
slot_rule HighCert.ip206e74
slot_rule HighCert.ip206f00
slot_rule HighCert.ip206f70
slot_rule HighCert.ip206fd0
slot_rule HighCert.ip206fd4
slot_rule HighCert.Site.mono
slot_rule HighCert.Allowed.log
slot_rule HighCert.Allowed.support

inductive Track (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Track D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, Track D J n ((op.eval x sample).apply x) Q) → Track D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample, Track D J n ((op.eval x sample).apply x) Q) → Track D J (n+1) x Q

abbrev Cert := Track (fun _ => False) (fun _ _ => True)

slot_rule HighCert.Track.ofDirect
slot_rule HighCert.Cert.ofDirect
slot_rule HighCert.Track.bind
slot_rule HighCert.Track.weaken
slot_rule HighCert.Track.mono
slot_rule HighCert.Track.iterate
slot_rule HighCert.Track.atPc

end Kernel.Proofs.Direct.SlotModel.HighCert
