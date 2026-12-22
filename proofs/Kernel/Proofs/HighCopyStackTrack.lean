import Kernel.Proofs.HighCopyStackLoop
import Kernel.Proofs.HighCertSlotDma

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace HighCert
def Recorded (J : Addr → UInt8 → Prop) (x : View) (op : Form) : Prop :=
  ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v

inductive Track (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Track D J 0 x Q
  | step {n x Q pc op} : SlotModel.HighCert.Origin D J x pc op → x.pc = pc → op.guard x →
      Recorded J x op → (∀ sample, Track D J n ((op.eval x sample).apply x) Q) →
      Track D J (n+1) x Q

theorem Track.memory {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : SlotModel.HighCert.Site D pc op) (ip : x.pc = pc) (g : op.guard x)
    (log : Recorded J x op) (cont : ∀ sample, Track D J n ((op.eval x sample).apply x) Q) :
    Track D J (n+1) x Q :=
  .step (.memory site (fun sample p v hit low =>
    log sample p v hit fun stk => low stk.slot)) ip g log cont

variable {D : Addr → Prop} {n k : Nat} {x : View} {J : Addr → UInt8 → Prop} {Q R : View → Prop}

theorem Track.ofDirect (h : Cert n x Q) : Track D J n x Q := by
  induction h with
  | done p => exact .done p
  | step site ip g ok _ ih =>
    exact .step (.direct site) ip g (fun sample _ _ hit low => (low ((ok sample).dest hit)).elim) ih

theorem Track.bind (h : Track D J n x Q) (next : ∀ y, Q y → Track D J k y R) :
    Track D J (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | step site ip g log _ ih =>
    rw [Nat.succ_add]
    exact .step site ip g log fun sample => ih sample next

end HighCert

highcopy_stack_rule HighCert.Track.weaken
highcopy_stack_rule HighCert.Track.iterate
highcopy_stack_rule HighCert.Track.atPc
highcopy_stack_rule HighCopy.copy_cycle

namespace HighCopy
open Direct.HighCopy (Loop Post cost Stable Log)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert (Track)
variable {s ret dst d src a : Addr} {x : View} {n : Nat}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem memcpy_track (h : SlotModel.HighCopy.Caller s ret dst d src a n x)
    (stk : Inside Workspace s 16) (rd : Stable D a n) (wr : Stable D d n)
    (log : Log J x.ram d a n) : Track D J (cost n) x (Post s ret dst d a n x) := by
  have low : Inside Workspace s 8 :=
    ⟨by have := stk.1; omega,stk.2.1,fun p lo hi => stk.2.2 p lo (by omega)⟩
  have start := PrepCopy.Bus.entry (d := d) h.pc h.sp h.arg h.len low h.spill h.bound
  exact (Track.ofDirect start).bind fun _ init =>
    (Track.iterate (Loop x s dst d a n) (fun hi => copy_cycle h rd wr log hi)
      n (Nat.zero_add n) init).bind fun _ done =>
        Track.ofDirect (copy_restore stk h.target h.disjoint h.fetch h.len done)

end HighCopy
end Kernel.Proofs.Direct.SlotModel.StackOnly
