import Kernel.Proofs.HighCertSlotDma

namespace Kernel.Proofs.Direct.SlotModel.Bounded.HighCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192

def Recorded (W : Addr → Prop) (J : Addr → UInt8 → Prop) (x : View) (op : Form) : Prop :=
  ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ W p → J p v

inductive Track (W D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Track W D J 0 x Q
  | step {n x Q pc op} : SlotModel.HighCert.Origin D J x pc op → x.pc = pc → op.guard x →
      Recorded W J x op → (∀ sample, Track W D J n ((op.eval x sample).apply x) Q) →
      Track W D J (n+1) x Q

section
variable {W D : Addr → Prop} {n k : Nat} {x : View}
variable {J : Addr → UInt8 → Prop} {Q R : View → Prop}

theorem Track.bind (h : Track W D J n x Q) (next : ∀ y, Q y → Track W D J k y R) :
    Track W D J (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | step site ip g log _ ih =>
    rw [Nat.succ_add]
    exact .step site ip g log fun sample => ih sample next

end

variable {W D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat}
variable {x : View} {Q : View → Prop}

theorem Track.memory {pc : Addr} {op : Form}
    (site : SlotModel.HighCert.Site D pc op) (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal →
      ¬ (SlotModel.Workspace p ∧ W p) → J p v)
    (cont : ∀ sample, Track W D J n ((op.eval x sample).apply x) Q) :
    Track W D J (n+1) x Q :=
  .step (.memory site (fun sample p v hit off =>
      log sample p v hit fun inBoth => off inBoth.1)) ip g
    (fun sample p v hit off => log sample p v hit fun inBoth => off inBoth.2) cont

theorem Track.extend {W' : Addr → Prop} {J' : Addr → UInt8 → Prop}
    (h : Track W D J n x Q) (low : ∀ p v, W p → W' p ∨ J' p v)
    (high : ∀ p v, J p v → J' p v) : Track W' D J' n x Q := by
  induction h with
  | done p => exact .done p
  | step site ip g log _ ih =>
    refine .step ?_ ip g ?_ ih
    · cases site with
      | direct s => exact .direct s
      | memory s kept => exact .memory s (fun q p v mem off => high p v (kept q p v mem off))
      | dma s kept => exact .dma s (fun q p v mem off => high p v (kept q p v mem off))
    · intro sample p v hit off
      by_cases here : W p
      · exact (low p v here).resolve_left off
      exact high p v (log sample p v hit here)

end Kernel.Proofs.Direct.SlotModel.Bounded.HighCert
