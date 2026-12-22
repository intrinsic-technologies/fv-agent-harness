import Lean
import Kernel.Proofs.SlotStackEntry

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private theorem execByte1 {bytes : List UInt8}
    (enc : Encoded KernelLinkMap.pinned.execCloexecPc bytes)
    (h : 1 < bytes.length) : bytes[1]? = some 0x48 := by
  have second := congrArg (fun bs : List UInt8 => bs[1]?) enc.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using h :
    1 < (List.range bytes.length).length),List.getElem_range,Option.map_some] at second
  exact second.symm.trans (by decide +kernel)

theorem tame_second {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (second : (match op.bytes with | _ :: b :: _ => b != 0x48 | _ => false) = true)
    (book : (fun s => mxField (op.book s)) = mxField) : Tame pc op := by
  refine ⟨?_,fun s h => ?_⟩
  · rintro rfl
    have enc := site.bytes
    match hb : op.bytes, second with
    | b0 :: b1 :: rest, second =>
      rw [hb] at enc
      have e := execByte1 enc (by simp)
      simp at e
      subst e
      exact Bool.false_ne_true second
    | [], second => exact Bool.false_ne_true second
    | [_], second => exact Bool.false_ne_true second
  · have eq := congrFun book s
    unfold mxField at eq
    rw [eq]
    exact h

theorem Rules.load64Rip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    {rex : UInt8} {r : BitVec 3}
    (site : SlotModel.Site pc (Kernel.Proofs.Direct.Form.load64 rex r (.rip d))) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Inputs a 8)
    (cont : SCert n ⟨next,x.put (Kernel.Proofs.Direct.Form.operandReg rex r) (memLoad x.ram a 64),
      x.flags,x.ram⟩ Q) :
    SCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => InStack.nil) (tame_second site rfl mxField_rfl) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change SCert n ⟨x.pc+7,x.put (Kernel.Proofs.Direct.Form.operandReg rex r)
        (memLoad x.ram (x.pc+7+d.signExtend 64) 64),x.flags,x.ram⟩ Q
    rw [ip,hd,hf]; exact cont

end Kernel.Proofs.Direct.SlotModel.StackCopy
