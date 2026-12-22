import Kernel.Proofs.SlotModelCertificate
import Kernel.Proofs.FxStateControl

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def mxField (s : X86.State Unit) : BitVec 32 := s.MXCSR

def Tame (pc : Addr) (op : Form) : Prop :=
  pc ≠ KernelLinkMap.pinned.execCloexecPc ∧
    ∀ s, FxState.ValidMXCSR s.MXCSR → FxState.ValidMXCSR (op.book s).MXCSR

theorem mxField_rfl : mxField = mxField := rfl
theorem bool_true_rfl : true = true := rfl

private theorem execByte {bytes : List UInt8}
    (enc : Encoded KernelLinkMap.pinned.execCloexecPc bytes)
    (h : 0 < bytes.length) : bytes[0]? = some 0x55 := by
  have first := congrArg (fun bs : List UInt8 => bs[0]?) enc.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using h :
    0 < (List.range bytes.length).length),List.getElem_range,Option.map_some] at first
  exact first.symm.trans (by decide +kernel)

theorem tame_auto {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (first : (match op.bytes with | b :: _ => b != 0x55 | [] => false) = true)
    (book : (fun s => mxField (op.book s)) = mxField) : Tame pc op := by
  refine ⟨?_,fun s h => ?_⟩
  · rintro rfl
    have enc := site.bytes
    cases hb : op.bytes with
    | nil => rw [hb] at first; exact Bool.false_ne_true first
    | cons b rest =>
      rw [hb] at first enc
      have e := execByte enc (by simp)
      simp at e
      subst e
      exact Bool.false_ne_true first
  · have eq := congrFun book s
    unfold mxField at eq
    rw [eq]
    exact h

end Kernel.Proofs.Direct.SlotModel.StackCopy
