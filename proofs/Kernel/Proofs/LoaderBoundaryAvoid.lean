import Kernel.Proofs.LoaderBoundaryLogRules
import Kernel.Proofs.SysTransitionRequest

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def Avoids (P : Addr → Prop) (xs : List (Addr × UInt8)) : Prop :=
  NicExec.SafeJournal xs ∧ ∀ p v, (p,v) ∈ xs → ¬ P p

section
variable {P T : Addr → Prop} {xs : List (Addr × UInt8)}

theorem Avoids.nil : Avoids P [] :=
  ⟨.nil,fun _ _ h => by cases h⟩

theorem Avoids.mono (h : Avoids P xs) (sub : ∀ p, T p → P p) : Avoids T xs :=
  ⟨h.1,fun p v m t => h.2 p v m (sub p t)⟩

theorem Avoids.store {a : Addr} {n : Nat} {v : BitVec n}
    (safe : NicExec.SafeJournal (Write.store a v).journal)
    (away : ∀ p, Window a.toNat (n/8) p → ¬ P p) (hi : a.toNat + n/8 ≤ 2^64) :
    Avoids P (Write.store a v).journal := by
  refine ⟨safe,?_⟩
  intro p b mem
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  apply away
  unfold Window
  rw [addr_sum _ _ (by omega)]
  omega

theorem Avoids.aboveRoles {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (lo : 0x222ae0 ≤ a.toNat) :
    Avoids SlotModel.SysTransition.GuardBytes (Write.store a v).journal := by
  refine .store (.store mac flag) ?_ mac.1
  rintro p hp (cur|⟨i,role⟩)
  all_goals unfold Window at *; omega
end

inductive AvoidCert (P : Addr → Prop) (S : Addr → Form → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → AvoidCert P S 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      S pc op → x.pc = pc → op.guard x →
      (∀ q, Avoids P (op.eval x q).write.journal) →
      (∀ q, AvoidCert P S n ((op.eval x q).apply x) Q) → AvoidCert P S (n+1) x Q

section
variable {P T : Addr → Prop} {n k : Nat} {x : View} {Q R : View → Prop} {pc : Addr}
  {S : Addr → Form → Prop}

theorem AvoidCert.atPc (ip : x.pc = pc) (h : AvoidCert P S n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    AvoidCert P S n x Q := by
  rw [← ip] at h
  exact h

theorem AvoidCert.bind (h : AvoidCert P S n x Q) (next : ∀ y, Q y → AvoidCert P S k y R) :
    AvoidCert P S (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | issue site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g safe fun q => ih q next

theorem AvoidCert.mono (h : AvoidCert P S n x Q) (sub : ∀ p, T p → P p) :
    AvoidCert T S n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih => exact .issue site ip g (fun q => (safe q).mono sub) ih
end

namespace AvoidCert
variable {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem weaken (h : AvoidCert P S n x Q) (f : ∀ y, Q y → R y) : AvoidCert P S n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i y}, i < limit → I i y → AvoidCert P S cost y (I (i+1)))
    {i : Nat} (left : Nat) (count : i + left = limit) (h : I i x) :
    AvoidCert P S (cost * left) x (I limit) := by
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
    (cont : AvoidCert P S n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then dest else fall} Q) : AvoidCert P S (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change _ → (x.pc+2+d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => low
  · change AvoidCert P S n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then (x.pc + 2 + d.signExtend 64) else (x.pc + 2)} Q
    rw [ip,hd,hf]
    exact cont

theorem jcc32 {c : BitVec 4} {d : BitVec 32}
    (site : S pc (Direct.Form.jcc32 c d)) (dest fall : Addr)
    (hd : pc+6+d.signExtend 64 = dest) (hf : pc+6 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : AvoidCert P S n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then dest else fall} Q) : AvoidCert P S (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change _ → (x.pc+6+d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => low
  · change AvoidCert P S n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then (x.pc + 6 + d.signExtend 64) else (x.pc + 6)} Q
    rw [ip,hd,hf]
    exact cont

theorem jump {len : Nat} {bs : List UInt8} {delta : Addr}
    (site : S pc (Direct.Form.jump len bs delta)) (dest : Addr)
    (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : AvoidCert P S n {x with pc := dest} Q) :
    AvoidCert P S (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]
    exact low
  · change AvoidCert P S n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]
    exact cont

theorem call {d : BitVec 32} (site : S pc (SlotModel.Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (safe : Inside SlotModel.Workspace (x.sp-8) 8)
    (log : Avoids P (Write.store (x.sp-8) ret).journal)
    (cont : AvoidCert P S n ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    AvoidCert P S (n+1) x Q := by
  refine .issue site ip ⟨safe,?_⟩ ?_ fun _ => ?_
  · rw [ip,hd]
    exact low
  · intro _
    change Avoids P (Write.store (x.sp-8) (x.pc+5)).journal
    rw [ip,hf]
    exact log
  · change AvoidCert P S n ⟨x.pc+5+d.signExtend 64,x.put 4 (x.sp-8),x.flags,
      memStore x.ram (x.sp-8) (x.pc+5)⟩ Q
    rw [ip,hd,hf]
    exact cont

theorem retTo (site : S pc Direct.Form.ret) (dest : Addr) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (g : Inside Direct.Inputs x.sp 8) (rd : memLoad x.ram x.sp 64 = dest)
    (cont : AvoidCert P S n ⟨dest,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q) :
    AvoidCert P S (n+1) x Q := by
  refine .issue site ip ⟨g,rd.symm ▸ low⟩ (fun _ => .nil) fun _ => ?_
  change AvoidCert P S n ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q
  rw [rd]
  exact cont

end AvoidCert

macro "slot_avoid_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine AvoidCert.issue $site ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [noGuard,$facts,*]; done)
   all_goals try direct_regs [SlotModel.Form.push,SlotModel.Form.pushX,SlotModel.Form.store64,
     SlotModel.Form.pushImm8,SlotModel.Form.pushImm32,SlotModel.Form.pushRip,
     SlotModel.Form.store32,SlotModel.Form.storeImm,SlotModel.Form.cld,
     Direct.Form.move,Direct.Form.imm32,Direct.Form.xor32,Direct.Form.load32,
     Direct.Form.add8,Direct.Form.compare8,Direct.Form.jcc,Direct.Form.pop,
     Direct.Form.ret,Direct.Form.load64,Direct.Form.cmp64,shortReg,nopMemLen,$facts,*]
   all_goals try exact Avoids.nil
   all_goals try exact Avoids.aboveRoles (by decide +kernel) (by decide +kernel) (by decide +kernel)))
end Kernel.Proofs.Direct.LoaderBoundary
