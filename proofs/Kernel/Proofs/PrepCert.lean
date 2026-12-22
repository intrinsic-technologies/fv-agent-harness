import Kernel.Proofs.PrepCertMemory
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.Loop
import Kernel.Proofs.NicExecForms

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {w : InitialWorld} {l : Loader} {n : Nat} {x : View} {pc : Addr} {Q : View → Prop}

theorem Form.subImm32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 5) : Verified (Direct.Form.subImm32 rex m v) := by
  apply Form.alu_ok (.inl rfl)
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.sub_r64_imm32_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem write_present (wr : Write) (m : Ram) (p : Addr) (hp : (peek m p).isSome) :
    (peek (wr.ram m) p).isSome := by
  cases wr with
  | none => exact hp
  | store a v => exact memStore_isSome m a v p hp

theorem Cert.present (h : Cert w l n x Q) :
    Cert w l n x (fun y => Q y ∧ ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome) := by
  induction h with
  | done h => exact .done ⟨h,fun _ hp => hp⟩
  | @step n x Q pc op site ip g ok _ ih =>
    exact .step site ip g ok fun sample =>
      (ih sample).weaken fun _ post =>
        ⟨post.1,fun p hp => post.2 p (write_present (op.eval x sample).write x.ram p hp)⟩

theorem Cert.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → Cert w l cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    Cert w l (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem Cert.atPc (eq : x.pc = pc) (p : Cert w l n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    Cert w l n x Q := by
  rw [← eq] at p
  exact p

theorem text_low {p : Addr} (h : inText p) : p.toNat < 2^30 :=
  Nat.lt_trans h.2 (by decide)

theorem Cert.retTo (site : Site pc Form.ret) (dest : Addr) (inside : inText dest)
    (ip : x.pc = pc) (g : Read x.ram x.sp 8) (rd : memLoad x.ram x.sp 64 = dest)
    (cont : Cert w l n ⟨dest,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q) : Cert w l (n+1) x Q := by
  refine .issue site ip ⟨g,rd.symm ▸ text_low inside⟩ fun _ => ⟨?_,trivial,?_⟩
  · change inText (memLoad x.ram x.sp 64)
    rw [rd]
    exact inside
  change Cert w l n ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q
  rw [rd]
  exact cont

theorem Cert.jcc {c : BitVec 4} {d : BitVec 8}
    (site : Site pc (Direct.Form.jcc c d)) (dest fall : Addr)
    (hd : pc+2+d.signExtend 64 = dest) (hf : pc+2 = fall)
    (ht : inText dest) (he : inText fall) (ip : x.pc = pc)
    (cont : Cert w l n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then dest else fall} Q) :
    Cert w l (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ⟨?_,trivial,?_⟩
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => text_low ht
  · change inText (if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2)
    rw [ip,hd,hf]
    split <;> assumption
  · change Cert w l n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]
    exact cont

theorem Cert.call {d : BitVec 32} (site : Site pc (Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (ht : inText dest)
    (ip : x.pc = pc) (safe : Store x.ram (x.sp-8) 8)
    (ok : Permit w l (.store (x.sp-8) ret))
    (cont : Cert w l n ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    Cert w l (n+1) x Q := by
  refine .issue site ip ⟨safe,?_⟩ fun _ => ⟨?_,?_,?_⟩
  · rw [ip,hd]
    exact text_low ht
  · change inText (x.pc+5+d.signExtend 64)
    rw [ip,hd]
    exact ht
  · change Permit w l (.store (x.sp-8) (x.pc+5))
    rw [ip,hf]
    exact ok
  · change Cert w l n ⟨x.pc+5+d.signExtend 64,x.put 4 (x.sp-8),x.flags,
      memStore x.ram (x.sp-8) (x.pc+5)⟩ Q
    rw [ip,hd,hf]
    exact cont

macro "prep_regs " "[" facts:term,* "]" : tactic => `(tactic|
  direct_regs [Direct.Form.move,Direct.Form.add8,Direct.Form.compare8,Direct.Form.imm32,
    Direct.Form.imm32X,Direct.Form.xor32,Direct.Form.cmp64,Direct.Form.nop,Direct.Form.nop2,
    Direct.Form.shl64,Direct.Form.or64,Direct.Form.subImm8,Direct.Form.subImm32,
    Direct.Form.sub_value,Direct.Form.mulImm32,Direct.Form.mul_value,Direct.Form.shiftCL,
    Form.add32Imm8X,Form.xor32X,Form.move32X,Form.cmp32X,Form.push,Form.pop,Form.pushX,
    Form.popX,Form.store8X,Form.store8,Form.read8,Form.load64,Form.load32,Form.load32X,
    Form.store32,Form.store32X,Form.store64,Form.storeImm,Form.storeImm8,Form.storeImm32,
    Form.ret,shortReg,nopMemLen,$facts,*])

macro "prep_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Cert.issue $site ?_ ?_ (fun _ => ⟨?_,?_,?_⟩)
   case refine_1 => first | rfl | (prep_regs [$facts,*]; done)
   all_goals try prep_regs [$facts,*]
   all_goals try exact True.intro
   all_goals try (unfold inText; decide +kernel)))

macro "prep_step " site:term:max : tactic => `(tactic| prep_step $site with [])

macro "prep_call " site:term:max " to " target:term:max " return " ret:term:max : tactic =>
  `(tactic|
    (refine Cert.call $site $target $ret (by decide +kernel) (by decide)
       (by unfold inText; decide) rfl ?_ ?_ ?_
     all_goals try prep_regs []))

macro "prep_jcc " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic|
    (refine Cert.jcc $site $target $fall (by decide +kernel) (by decide)
       (by unfold inText; decide) (by unfold inText; decide) rfl ?_
     all_goals try prep_regs []))

theorem Cert.loadHeader (ip : x.pc = 0x20a533) (rd : Read x.ram (x.reg 15) 4) :
    Cert w l 1 x (fun y => y =
      ⟨0x20a536,x.put 1 ((memLoad x.ram (x.reg 15) 32).setWidth 64),x.flags,x.ram⟩) := by
  apply Cert.atPc ip
  prep_step readHeader
  · exact rd
  · exact .done rfl

end Kernel.Proofs.Direct.PrepCert
