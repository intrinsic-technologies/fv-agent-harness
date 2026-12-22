import Kernel.Proofs.PrepMsrUserInstrPermission
import Kernel.Proofs.UserInstrMemory
import Kernel.Proofs.UserInstrImmByte

namespace Kernel.Proofs.Direct.UserInstr.Ports
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure Guarded (inst : Bindings) (i : Fin 16) (s : BusCpu) : Prop where
  io : PortBitmap s.external.ram
  hw : UserState.Hardware inst i s
  iopl : s.RFLAGS.extractLsb' 12 2 = 0

def loaded (s : BusCpu) := dataAccess (dataAccess s "load") "load"

def result (s : BusCpu) (ip : Addr) (c : Instruction_Context) : Result Unit × BusCpu :=
  if c.lock_prefix_present then (.error Prefix.ud,s)
  else (.error UserAccess.gp,loaded {s with Next_IP := ip})

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu}

theorem guarded (d : DecoderState inst i s) (ports : PortBitmap s.external.ram)
    (v : Prefix.Variant i s z) (k : Nat) : Guarded inst i (afterFetches z k) := by
  have hw := UserAccess.variantHardware d.hardware v
  exact ⟨ports.variant (z := z) v,hw.transfer rfl (Frame.refl _),(d.ready.variant v).fields.iopl⟩

theorem Guarded.next (h : Guarded inst i s) (ip : Addr) : Guarded inst i {s with Next_IP := ip} :=
  ⟨h.io,h.hw.transfer rfl (Frame.refl _),h.iopl⟩

theorem Guarded.check (h : Guarded inst i s) (port : BitVec 32)
    (w : Int) (size : w = 8 ∨ w = 16 ∨ w = 32) :
    (Check_Port_Access port w).run s = (.error UserAccess.gp,loaded s) := by
  have bad := h.io.denied h.hw h.iopl port (w / 8) (by rcases size with rfl|rfl|rfl <;> decide)
  have div : (Std.Integer.Positive_Divide w 8 : Walk.Action Int).run s = (.ok (w / 8),s) := by
    rcases size with rfl|rfl|rfl <;> rfl
  unfold Check_Port_Access
  rw [assert_of_true (by rcases size with rfl|rfl|rfl <;> decide),pure_bind]
  spec_bind_with div
  exact specM_bind_run_error _ _ bad

theorem Guarded.input (h : Guarded inst i s) (port : BitVec 32)
    (w : Int) (size : w = 8 ∨ w = 16 ∨ w = 32) :
    (Instructions.Operations.IN port w).run s = (.error UserAccess.gp,loaded s) := by
  unfold Instructions.Operations.IN
  rw [assert_of_true (by rcases size with rfl|rfl|rfl <;> decide),pure_bind]
  exact specM_bind_run_error _ _ (h.check port w size)

theorem Guarded.output (h : Guarded inst i s) (port : BitVec 32)
    (w : Int) (size : w = 8 ∨ w = 16 ∨ w = 32) :
    (Instructions.Operations.OUT port w).run s = (.error UserAccess.gp,loaded s) := by
  unfold Instructions.Operations.OUT
  rw [assert_of_true (by rcases size with rfl|rfl|rfl <;> decide),pure_bind]
  exact specM_bind_run_error _ _ (h.check port w size)

theorem replay {n j : Nat} {ip : Addr} {x : BitVec 8} {keep : Bool} {c : Instruction_Context}
    (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (k : Nat) (a : Addr)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some (result (afterFetches z k) a c)) : PathReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    refine op.locked d k ?_
    intro z v
    rw [run z v,result,lock]
    rfl
  | false =>
    let fx : MemEffect := ⟨(loaded (afterFetches s k)).oracle,["load","load"],[]⟩
    refine (op.memoryFault d (Regs.linear s a s.RFLAGS) (.refl _) fx
      (by intro p hp; cases hp) UserAccess.gpFault ?_).path
    intro z v
    rw [run z v,result,lock]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

end Kernel.Proofs.Direct.UserInstr.Ports
