import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotCore
import Kernel.Proofs.UserAccessStackOp

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Proofs.Direct (BusCpu)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

variable {σ τ : Type} {known : Nat → Bool} {s : X86.State σ} {x : X86.State τ}

theorem RegAgree.stackPtr_eq (h : RegAgree known s x) : stackPtr s = stackPtr x :=
  h.gpr ⟨4,by decide⟩

theorem RegAgree.pushAddr_eq (h : RegAgree known s x) : pushAddr s = pushAddr x := by
  unfold pushAddr
  rw [h.stackPtr_eq]

private theorem writeAgree [PhysicalMemory σ] [PhysicalMemory τ] (h : RegAgree known s x)
    (r : BitVec 5) (v : BitVec 64) :
    RegAgree known ((Operand.reg r : Operand 64).write s v)
      ((Operand.reg r : Operand 64).write x v) := by
  rw [Operand.write_reg64, Operand.write_reg64]
  refine ⟨h.rip, ?_, h.flags, h.xmm, h.mxcsr⟩
  intro g
  simp only [Vector.getElem_set]
  rw [h.gpr g]

section
variable {home : Window.Home} {live : Window.Present} [Bindings]
  {a : Virtual.Cpu home live} {b u : BusCpu}

theorem RegAgree.stackPush (h : RegAgree known a b) (ready : ReadyToStep a)
    (n : Nat) (v : BitVec 64)
    (ip : u.RIP = BitVec.add b.RIP (BitVec.ofNat 64 n))
    (gp : u.GPR = Kernel.Proofs.Direct.UserAccess.pushRegs b 64)
    (fl : u.RFLAGS = b.RFLAGS) (vec : u.ZMM = b.ZMM) (mx : u.MXCSR = b.MXCSR) :
    RegAgree known (afterStep a n fun t =>
      pushState { t with Next_IP := BitVec.add a.RIP (BitVec.ofNat 64 n) } v) u := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [afterStep_push_rip ready, ip, h.rip]
  · intro g
    rw [gp]
    have eq := (writeAgree h 4 (pushAddr a)).gpr g
    rw [show (Operand.reg 4 : Operand 64).write b (pushAddr a) =
      (Operand.reg 4 : Operand 64).write b (pushAddr b) by rw [h.pushAddr_eq]] at eq
    exact eq
  · intro i hi
    rw [fl]
    exact h.flags i hi
  · intro g
    rw [vec]
    exact h.xmm g
  · rw [mx]
    exact h.mxcsr

theorem RegAgree.stackPop (h : RegAgree known a b) (ready : ReadyToStep a)
    (n : Nat) (r : BitVec 5) (v : BitVec 64)
    (word : memLoad a.external (stackPtr a) 64 = v)
    (ip : u.RIP = BitVec.add b.RIP (BitVec.ofNat 64 n))
    (gp : u.GPR = ((Operand.reg r : Operand 64).write
      ((Operand.reg 4 : Operand 64).write b (stackPtr b + BitVec.ofNat 64 8)) v).GPR)
    (fl : u.RFLAGS = b.RFLAGS) (vec : u.ZMM = b.ZMM) (mx : u.MXCSR = b.MXCSR) :
    RegAgree known (afterStep a n fun t =>
      popState { t with Next_IP := BitVec.add a.RIP (BitVec.ofNat 64 n) } r) u := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [afterStep_pop_rip ready, ip, h.rip]
  · intro g
    rw [gp, ← word, ← h.stackPtr_eq]
    exact (writeAgree (writeAgree h 4 (stackPtr a + 8)) r
      (memLoad a.external (stackPtr a) 64)).gpr g
  · intro i hi
    rw [fl]
    exact h.flags i hi
  · intro g
    rw [vec]
    exact h.xmm g
  · rw [mx]
    exact h.mxcsr

end

end Harness.Proofs.ProcessSlotTransport
