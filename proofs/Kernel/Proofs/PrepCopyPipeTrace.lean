import Kernel.Proofs.PrepCopyPipeMemory

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def tableByte (q : Addr) : Prop := 0x20d210 ≤ q.toNat ∧ q.toNat < 0x222ae0

def fixedByte (p : Fin 16) (q : Addr) : Prop :=
  tableByte q ∧ ¬ Window (headAddr p).toNat (0x1018-12) q

def FixedRows (p : Fin 16) (m r : Ram) := Frame (fixedByte p) m r

variable {p : Fin 16} {m : Ram}

theorem FixedRows.headStore (v : BitVec 32) :
    FixedRows p m (memStore m (headAddr p) v) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
  · rw [head_nat]; omega
  · rintro q ⟨_,outside⟩ lo hi
    exact outside ⟨lo,by omega⟩

theorem FixedRows.countStore (v : BitVec 32) :
    FixedRows p m (memStore m (countAddr p) v) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
  · rw [count_nat]; omega
  · rintro q ⟨_,outside⟩ lo hi
    rw [count_nat] at lo hi
    apply outside
    unfold Window
    rw [head_nat]
    omega

theorem FixedRows.ringStore (start : BitVec 32) (i : Nat) (v : BitVec 8) :
    FixedRows p m (memStore m (ring p start i) v) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
  · rw [ring_nat,data_nat]; omega
  · rintro q ⟨_,outside⟩ lo hi
    rw [ring_nat,data_nat] at lo hi
    apply outside
    unfold Window
    rw [head_nat]
    omega

theorem FixedRows.scratchStore {i : Nat} (hi : i < 4096) (v : BitVec 8) :
    FixedRows p m (memStore m (scratch i) v) := by
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_
  · rw [scratch,buf_nat hi]; omega
  · rintro q ⟨⟨_,upper⟩,_⟩ lo _
    rw [scratch,buf_nat hi] at lo
    omega

inductive Trace (p : Fin 16) : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Trace p 0 x Q
  | issue {n x Q pc op} : SlotModel.Site pc op → pc ≠ FsRun.lm.execCloexecPc →
      x.pc = pc → op.guard x →
      (∀ sample, FixedRows p x.ram ((op.eval x sample).apply x).ram) →
      (∀ sample, Trace p n ((op.eval x sample).apply x) Q) → Trace p (n+1) x Q

variable {n l : Nat} {x : View} {Q R : View → Prop}

theorem Trace.cert (h : Trace p n x Q) : SlotModel.Cert n x Q := by
  induction h with
  | done h => exact .done h
  | issue site _ ip g _ _ ih => exact .issue site ip g ih

theorem Trace.bind (h : Trace p n x Q) (next : ∀ y, Q y → Trace p l y R) :
    Trace p (n+l) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue site skip ip g frame _ ih =>
    rw [Nat.succ_add]
    exact .issue site skip ip g frame fun sample => ih sample next

theorem Trace.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → Trace p cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    Trace p (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem Trace.atPc {pc : Addr} (eq : x.pc = pc)
    (h : Trace p n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : Trace p n x Q := by
  rw [← eq] at h
  exact h

theorem Trace.jcc {pc : Addr} {c : BitVec 4} {d : BitVec 8}
    (site : SlotModel.Site pc (Form.jcc c d)) (skip : pc ≠ FsRun.lm.execCloexecPc)
    (target fall : Addr) (hd : pc+2+d.signExtend 64 = target) (hf : pc+2 = fall)
    (low : target.toNat < 2^30) (ip : x.pc = pc)
    (cont : Trace p n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then target else fall} Q) :
    Trace p (n+1) x Q := by
  refine .issue site skip ip ?_ (fun _ => Frame.refl _) fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change Trace p n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]; exact cont

theorem Trace.jump {pc : Addr} {len : Nat} {bs : List UInt8} {delta : Addr}
    (site : SlotModel.Site pc (Form.jump len bs delta)) (skip : pc ≠ FsRun.lm.execCloexecPc)
    (dest : Addr) (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : Trace p n {x with pc := dest} Q) : Trace p (n+1) x Q := by
  refine .issue site skip ip ?_ (fun _ => Frame.refl _) fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]; exact low
  · change Trace p n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]; exact cont

macro "pipe_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Trace.issue $site (by decide +kernel) ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try exact Frame.refl _
   all_goals try direct_regs [SlotModel.Form.store8X,SlotModel.Form.store8,
     SlotModel.Form.store32,SlotModel.Form.store32X,Form.move,Form.imm32,Form.xor32,
     Form.nop,Form.load32,Form.read8,Form.nop2,Form.cmp64,shortReg,nopMemLen,$facts,*]))

end Kernel.Proofs.Direct.PrepCopy.Pipe
