import Kernel.Proofs.UserAllocRunBrkSites
import Kernel.Proofs.UserAllocRunEpilogue
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr field_nat field_workspace)
open Kernel.Proofs.Direct.UserAlloc (brkStart brkCur BrkBounds)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def stack (x : View) :=
  let m := memStore (memStore (memStore x.ram 0x123ff10 x.regs[5]) 0x123ff08 x.regs[15])
    0x123ff00 x.regs[14]
  let m := memStore (memStore m 0x123fef8 x.regs[13]) 0x123fef0 x.regs[12]
  memStore (memStore m 0x123fee8 x.regs[3]) 0x123fee0 x.regs[0]

theorem stack_frame (x : View) : Frame (fun p => ¬ Window 0x123fee0 56 p) x.ram (stack x) := by
  direct_frame [stack]

theorem stack_scratch (x : View) : Frame (fun p => ¬ Window 0x123fe18 256 p) x.ram (stack x) := by
  apply (stack_frame x).mono
  intro p hp
  unfold Window at hp ⊢
  omega

structure Entered (s : Fin 16) (x : View) (pc : Addr) (y : View) : Prop where
  rip : y.pc = pc
  sp : y.regs[4] = 0x123fee0
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[3] = entryAddr s
  arg : y.regs[6] = x.regs[6]
  ram : y.ram = stack x

variable {s : Fin 16} {x y : View} {pc : Addr} {off : Nat}

theorem fieldInput (s : Fin 16) (ho : off + 8 ≤ 912) : Inside Inputs (fieldAddr s off) 8 :=
  (field_workspace s ho).mono fun _ => .inl

theorem Entered.field (h : Entered s x pc y) (ho : off + 8 ≤ 912) :
    memLoad y.ram (fieldAddr s off) 64 = memLoad x.ram (fieldAddr s off) 64 := by
  rw [h.ram]
  apply (stack_frame x).load
  have pos := field_nat s (off := off) (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  unfold Window
  omega

theorem Entered.start (h : Entered s x pc y) :
    memLoad y.ram (entryAddr s + 0x2e8#64) 64 = brkStart x.ram s :=
  h.field (off := 0x2e8) (by decide)

theorem Entered.cur (h : Entered s x pc y) :
    memLoad y.ram (entryAddr s + 0x2f0#64) 64 = brkCur x.ram s :=
  h.field (off := 0x2f0) (by decide)

theorem upper (ip : x.pc = 0x201090) (arg : x.regs[7] = entryAddr s)
    (sp : x.regs[4] = 0x123ff18) :
    Cert 12 x (Entered s x (if x.regs[6].toNat ≤ 0x102000000 then 0x2010b4 else 0x201153)) := by
  apply Cert.atPc ip
  slot_step ip201090 with [sp]
  · exact stack8 (by decide) (by decide)
  slot_step ip201091 with []
  slot_step ip201094 with []
  · exact stack8 (by decide) (by decide)
  slot_step ip201096 with []
  · exact stack8 (by decide) (by decide)
  slot_step ip201098 with []
  · exact stack8 (by decide) (by decide)
  slot_step ip20109a with []
  · exact stack8 (by decide) (by decide)
  slot_step ip20109c with []
  · exact stack8 (by decide) (by decide)
  slot_step ip20109d with []
  · exact stack8 (by decide) (by decide)
  slot_step ip20109e with [arg]
  slot_step ip2010a1 with []
  slot_step ip2010ab with []
  refine Cert.jcc32 ip2010ae 0x201153 0x2010b4 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · have ja : condHolds 7#4 (cmpSpec x.regs[6] 0x102000000#64) =
        decide (0x102000000 < x.regs[6].toNat) := PrepParams.cmp_ja _ _
    simp only [ja,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  · simp
  · simp
  · simp
  · simp

theorem lower (h : Entered s x 0x2010b4 y) :
    Cert 2 y (Entered s x
      (if (brkStart x.ram s).toNat ≤ x.regs[6].toNat then 0x2010c1 else 0x201153)) := by
  apply Cert.atPc h.rip
  slot_step ip2010b4 with [Direct.Form.cmpMem64Reg,Direct.Form.memCmp,
    Direct.PrepMap.Compare.memReg64,h.proc,h.arg,h.start]
  · exact fieldInput s (off := 0x2e8) (by decide)
  refine Cert.jcc32 ip2010bb 0x201153 0x2010c1 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,h.sp,h.bp,h.proc,h.arg,h.ram⟩
  have ja : condHolds 7#4 (cmpSpec (brkStart x.ram s) x.regs[6]) =
      decide (x.regs[6].toNat < (brkStart x.ram s).toNat) := PrepParams.cmp_ja _ _
  simp only [ja,decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

def allowed (s : Fin 16) (x : View) :=
  (brkStart x.ram s).toNat ≤ x.regs[6].toNat ∧ x.regs[6].toNat ≤ 0x102000000

instance (s : Fin 16) (x : View) : Decidable (allowed s x) := by unfold allowed; infer_instance

def guardCost (x : View) := if x.regs[6].toNat ≤ 0x102000000 then 14 else 12

theorem check (ip : x.pc = 0x201090) (arg : x.regs[7] = entryAddr s)
    (sp : x.regs[4] = 0x123ff18) :
    Cert (guardCost x) x (Entered s x (if allowed s x then 0x2010c1 else 0x201153)) := by
  have p := upper ip arg sp
  by_cases bound : x.regs[6].toNat ≤ 0x102000000
  · rw [ite_eq_left bound] at p
    simp only [guardCost,allowed,bound,and_true,ite_true]
    exact p.bind (m := 2) fun _ h => lower h
  · rw [ite_eq_right bound] at p
    simp only [guardCost,allowed,bound,and_false,ite_false]
    exact p

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
