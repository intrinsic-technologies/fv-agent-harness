import Kernel.Proofs.LoaderBoundarySlotJournal
import Kernel.Proofs.SysTransitionForms

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

namespace LogCert
variable {S : Addr → Form → Prop} {n : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem weaken (h : LogCert S n x Q) (f : ∀ y, Q y → R y) : LogCert S n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i y}, i < limit → I i y → LogCert S cost y (I (i+1)))
    {i : Nat} (left : Nat) (count : i + left = limit) (h : I i x) :
    LogCert S (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem jcc {c : BitVec 4} {d : BitVec 8}
    (site : S pc (Direct.Form.jcc c d)) (dest fall : Addr)
    (hd : pc+2+d.signExtend 64 = dest) (hf : pc+2 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : LogCert S n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then dest else fall} Q) : LogCert S (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change _ → (x.pc+2+d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => low
  · change LogCert S n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then (x.pc + 2 + d.signExtend 64) else (x.pc + 2)} Q
    rw [ip,hd,hf]
    exact cont

theorem jump {len : Nat} {bs : List UInt8} {delta : Addr}
    (site : S pc (Direct.Form.jump len bs delta)) (dest : Addr)
    (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : LogCert S n {x with pc := dest} Q) :
    LogCert S (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]
    exact low
  · change LogCert S n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]
    exact cont

theorem call {d : BitVec 32} (site : S pc (SlotModel.Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (safe : Inside SlotModel.Workspace (x.sp-8) 8)
    (log : NicExec.SafeJournal (Write.store (x.sp-8) ret).journal)
    (cont : LogCert S n ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    LogCert S (n+1) x Q := by
  refine .issue site ip ⟨safe,?_⟩ ?_ fun _ => ?_
  · rw [ip,hd]
    exact low
  · intro _
    change NicExec.SafeJournal (Write.store (x.sp-8) (x.pc+5)).journal
    rw [ip,hf]
    exact log
  · change LogCert S n ⟨x.pc+5+d.signExtend 64,x.put 4 (x.sp-8),x.flags,
      memStore x.ram (x.sp-8) (x.pc+5)⟩ Q
    rw [ip,hd,hf]
    exact cont

theorem retTo (site : S pc Direct.Form.ret) (dest : Addr) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (g : Inside Direct.Inputs x.sp 8) (rd : memLoad x.ram x.sp 64 = dest)
    (cont : LogCert S n ⟨dest,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q) :
    LogCert S (n+1) x Q := by
  refine .issue site ip ⟨g,rd.symm ▸ low⟩ (fun _ => .nil) fun _ => ?_
  change LogCert S n ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q
  rw [rd]
  exact cont

theorem beforeMac {a : Addr} {width : Nat} {v : BitVec width}
    (bound : a.toNat + width/8 ≤ 0x62a9c6) :
    NicExec.SafeJournal (Write.store a v).journal := by
  apply NicExec.SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega

theorem afterFlag {a : Addr} {width : Nat} {v : BitVec width}
    (lo : 0x62a9dc ≤ a.toNat) (hi : a.toNat + width/8 ≤ 2^64) :
    NicExec.SafeJournal (Write.store a v).journal := by
  apply NicExec.SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega

end LogCert

macro "slot_log_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine LogCert.issue $site ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [noGuard,$facts,*]; done)
   all_goals try direct_regs [SlotModel.Form.push,SlotModel.Form.pushX,SlotModel.Form.store64,
     SlotModel.Form.pushImm8,SlotModel.Form.pushImm32,SlotModel.Form.pushRip,
     SlotModel.Form.store32,SlotModel.Form.storeImm,SlotModel.Form.cld,
     Direct.Form.move,Direct.Form.imm32,Direct.Form.xor32,Direct.Form.load32,
     Direct.Form.add8,Direct.Form.compare8,Direct.Form.jcc,Direct.Form.pop,
     Direct.Form.ret,Direct.Form.load64,Direct.Form.cmp64,shortReg,nopMemLen,$facts,*]
   all_goals try exact NicExec.SafeJournal.nil
   all_goals try exact NicExec.SafeJournal.store (by decide +kernel) (by decide +kernel)))
end Kernel.Proofs.Direct.LoaderBoundary
