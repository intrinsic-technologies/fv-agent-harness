import Kernel.Proofs.UserFaultOrphanScan
import Kernel.Proofs.RegistryPCJournalPlan
import Kernel.Proofs.ProcessRunStores
import Kernel.Proofs.LoaderBoundarySites

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Log
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

inductive Allowed : Write → Prop
  | quiet : Allowed .none
  | detach (t : Fin 16) : Allowed (.store (fieldAddr t 696) 0#32)
  | release (t : Fin 16) : Allowed (.store (fieldAddr t 688) 0#64)
  | status (t : Fin 16) (code : BitVec 32) : Allowed (.store (fieldAddr t 720) code)
  | zombie (t : Fin 16) : Allowed (.store (fieldAddr t 688) 3#32)

theorem away {n off : Nat} (t : Fin 16) (v : BitVec n)
    (low : 688 ≤ off) (high : off + n/8 ≤ 724) :
    Avoids Registry.fileBytes (Write.store (fieldAddr t off) v).journal := by
  have whereAt := field_nat t (by omega : off ≤ 912)
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  rintro p hp (⟨i,h⟩|h)
  · unfold Window at hp h
    by_cases eq : i.val = t.val <;> omega
  · unfold Window at hp
    omega

theorem Allowed.files {d : Write} (h : Allowed d) : Avoids Registry.fileBytes d.journal := by
  cases h with
  | quiet => exact .nil
  | _ => exact away _ _ (by decide) (by decide)

inductive Code : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Code 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Registry.PC.Site Registry.PC.Mx.Fixed pc op → x.pc = pc → op.guard x →
      (∀ q, Allowed (op.eval x q).write) →
      (∀ q, Code n ((op.eval x q).apply x) Q) → Code (n+1) x Q

namespace Code
variable {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem atPc (ip : x.pc = pc) (h : Code n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : Code n x Q := by
  rw [← ip] at h
  exact h

theorem bind (h : Code n x Q) (next : ∀ y, Q y → Code k y R) : Code (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | issue site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g safe fun q => ih q next

theorem weaken (h : Code n x Q) (f : ∀ y, Q y → R y) : Code n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem pcLog (h : Code n x Q) : Registry.PC.Cert Registry.PC.Mx.Fixed n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g _ _ ih => exact .issue site ip g ih

theorem jcc {c : BitVec 4} {d : BitVec 8}
    (site : Registry.PC.Site Registry.PC.Mx.Fixed pc (Direct.Form.jcc c d)) (dest fall : Addr)
    (hd : pc+2+d.signExtend 64 = dest) (hf : pc+2 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : Code n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then dest else fall} Q) : Code (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .quiet) fun _ => ?_
  · change _ → (x.pc+2+d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => low
  · change Code n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then (x.pc + 2 + d.signExtend 64) else (x.pc + 2)} Q
    rw [ip,hd,hf]
    exact cont

theorem jump {len : Nat} {bs : List UInt8} {delta : Addr}
    (site : Registry.PC.Site Registry.PC.Mx.Fixed pc (Direct.Form.jump len bs delta)) (dest : Addr)
    (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : Code n {x with pc := dest} Q) :
    Code (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .quiet) fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]
    exact low
  · change Code n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]
    exact cont

end Code

macro "orphan_log_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Code.issue (Registry.PC.Mx.mark _ _ $site rfl Registry.PC.Mx.unchanged) ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.push,Form.pushX,Form.storeImm,Form.call,
     Form.store8X,Form.store8,Form.store32,Form.store64,Form.storeImm8,Form.storeImm32,
     Form.store32X,Form.orMem64,Direct.Form.cmpMem8,
     Direct.Form.imm32X,Direct.Form.subImm8,Direct.Form.mulImm32,Direct.Form.shiftCL,
     Direct.Form.sub_value,Direct.Form.mul_value,Direct.Form.jcc32,
     Direct.Form.jump,Direct.Form.jmp8,Direct.Form.jmp32,
     Direct.Form.move,Direct.Form.imm32,Direct.Form.xor32,Direct.Form.nop,
     Direct.Form.load32,Direct.Form.add8,Direct.Form.compare8,Direct.Form.jcc,
     Direct.Form.pop,Direct.Form.ret,Direct.Form.load64,Direct.Form.shl64,
     Direct.Form.or64,Direct.Form.read8,Direct.Form.rom8,Direct.Form.nop2,Direct.Form.cmp64,
     shortReg,nopMemLen,$facts,*]
   all_goals try exact Allowed.quiet))

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Log
