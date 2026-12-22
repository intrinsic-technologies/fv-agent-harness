import Kernel.Proofs.SysTransitionPost
import Kernel.Proofs.SysTransitionFresh

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure AtSchedule (x : View) : Prop where
  pc : x.pc = 0x201f30
  sp : x.regs[4] = 0x123ff48
  tf : x.regs[7] = stackTF
  ret : memLoad x.ram 0x123ff48 64 = 0x2070b2

variable {i : Fin 16} {x y z : View} {m : Ram} {s : TraceStates} {j : Nat} {ip : Addr}

theorem unwind (h : Unwind m x) (ret : memLoad m 0x123ff48 64 = 0x2070b2) :
    Cert 7 x (fun y => AtSchedule y ∧ y.ram = m) := by
  apply Cert.atPc h.pc
  slot_step ip200ce7 with [h.bx]
  slot_step ip200cea with [h.sp]
  slot_step ip200cee with []
  · slot_guard []
  slot_step ip200cef with []
  · slot_guard []
  slot_step ip200cf1 with []
  · slot_guard []
  slot_step ip200cf3 with []
  · slot_guard []
  refine Cert.jump ip200cf4 0x201f30 (by decide +kernel) (by decide) rfl ?_
  refine .done ⟨⟨rfl,?_,?_,h.mem.symm ▸ ret⟩,h.mem⟩
  · simp
  · simp

theorem state_nat (i : Fin 16) : (stateCell i).toNat = 0x20d210 + 912*i.val + 688 := by
  rw [state_field,field_nat i (by decide)]

theorem rax_nat (i : Fin 16) : (raxCell i).toNat = 0x20d410 + 912*i.val + 112 := by
  rw [rax_field,show (procTF i + 112).toNat = (procTF i).toNat + 112 from
    addr_sum (procTF i) 112 (by rw [procTF_nat]; omega),procTF_nat]

theorem Reply.nonblocking (h : Reply i x) (ret : memLoad x.ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad x.ram (stateCell i) 32 = 1)
    (value : x.regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Cert 14 x (fun y => AtSchedule y ∧ y.ram = memStore x.ram (raxCell i) x.regs[0]) := by
  have a := check_runnable h
  rw [ite_eq_left ready] at a
  have b := a.bind (m := 3) fun _ post => check_block post
  rw [ite_eq_right value] at b
  apply Cert.bind (m := 7) (b.bind (m := 2) fun _ post => result_store post)
  intro y post
  apply unwind post
  refine (read_past _ _ _ _ _ ?_).trans ret
  have := rax_nat i
  unfold Separate
  simp only [BitVec.reduceToNat]
  omega

theorem Rejected.reply {r : Addr} (h : Rejected y 0x200cae r z) (f : Fresh i x y) :
    Reply i z :=
  ⟨h.pc,by rw [h.sp,f.spAt]; rfl,(h.keep 3 (by decide) (by decide)).trans f.bx,
    (h.keep 15 (by decide) (by decide)).trans f.stride⟩

theorem Rejected.stack {r : Addr} (h : Rejected y 0x200cae r z) (f : Fresh i x y) :
    memLoad z.ram 0x123ff48 64 = 0x2070b2 := by
  rw [h.mem,pushed,f.spAt]
  exact (read_past _ _ _ _ _ (by decide)).trans f.ret.read

variable [Kernel.Proofs.NetworkConfig]

theorem Rejected.state {r : Addr} (h : Rejected y 0x200cae r z) (f : Fresh i x y)
    (o : Origin s j i ip x) : memLoad z.ram (stateCell i) 32 = 1 := by
  rw [h.mem,pushed,f.spAt]
  refine (read_past _ _ _ _ _ ?_).trans ?_
  · have := state_nat i
    unfold Separate
    simp
    omega
  rw [state_field]
  have fr := (o.guards.trans f.guards).mono (Q := RoleBytes) fun _ h => .inr h
  exact (fr.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).trans
    ((field_load (s j) i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec o.runnable))

structure DeniedAtSchedule (i : Fin 16) (v : View) : Prop extends AtSchedule v where
  value : WordAt v.ram (procTF i + 112) denied

end Kernel.Proofs.Direct.SlotModel.SysTransition
