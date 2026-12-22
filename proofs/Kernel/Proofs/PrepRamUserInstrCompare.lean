import Kernel.Proofs.PrepRamUserInstrIndex

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.maxSteps 450

def SourceFirst (inst : Bindings) : Prop :=
  inst.compareMemory (σ := Uart.Bus) = .fixed false false false

theorem sourceFirst {e : PlatformEnv} (h : EnvValid c6iMetalLayout e) (b : PlatformState) :
    SourceFirst (bindAt e b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,cmp,_⟩ := h.1
  exact cmp (σ := Uart.Bus)

variable {n : Nat} {s t : BusCpu}

theorem onError {α : Type} (a : Walk.Action α) (handler : Runtime.Error X86.Exception → Walk.Action α)
    {err : Runtime.Error X86.Exception} (h : a.run s = (.error err,t)) :
    (tryCatch a handler).run s = (handler err).run t := by
  simp only [tryCatch,tryCatchThe,MonadExceptOf.tryCatch,ExceptT.tryCatch,
    ExceptT.run,ExceptT.mk,Bind.bind,StateT.bind] at *
  rw [h]

variable [inst : Bindings]

theorem SourceFirst.order (hf : SourceFirst inst) (s : BusCpu) (w : Size n)
    (seg : Segment) (src : Addr) (dest : Segment) (dst : Addr) :
    (Select_Compare_Memory_Order n seg src dest dst).run s = (.ok false,s) := by
  unfold Select_Compare_Memory_Order
  rw [assert_of_true w.valid,pure_bind,specM_bind_run _ _ (get_run s)]
  apply specM_liftNoSourceException_run
  have call : (inst.compareMemory (σ := Uart.Bus)).order.call n seg src dest dst s = .ok false := by
    rw [show inst.compareMemory (σ := Uart.Bus) = _ from hf]
    rfl
  erw [call]
  rfl

theorem SourceFirst.noProbe (hf : SourceFirst inst) (s : BusCpu) (w : Size n)
    (info : Exception_Info) (dest : Segment) (dst : Addr)
    (hv : Runtime.inRange info.vector 0 255 = true) :
    (Select_Compare_Memory_Probe n info dest dst).run s = (.ok false,s) := by
  unfold Select_Compare_Memory_Probe
  rw [assert_of_true w.valid,pure_bind,assert_of_true hv,pure_bind,specM_bind_run _ _ (get_run s)]
  apply specM_liftNoSourceException_run
  have call : (inst.compareMemory (σ := Uart.Bus)).probe.call n info dest dst s = .ok false := by
    rw [show inst.compareMemory (σ := Uart.Bus) = _ from hf]
    rfl
  erw [call]
  rfl

theorem SourceFirst.competing (hf : SourceFirst inst) (s : BusCpu) (w : Size n)
    (info : Exception_Info) (dest : Segment) (dst : Addr) :
    (Emulate_Compare_Memory_Competing_Fault n info dest dst).run s =
      (.error (.raised (.Exception_Info info)),s) := by
  unfold Emulate_Compare_Memory_Competing_Fault
  rw [assert_of_true w.valid,pure_bind]
  cases hv : (info.vector == PF_Exception || info.vector == AC_Exception ||
      info.vector == GP_Exception || info.vector == SS_Exception) with
  | false => rfl
  | true =>
    have bound : Runtime.inRange info.vector 0 255 = true := by
      simp only [Bool.or_eq_true,beq_iff_eq] at hv
      rcases hv with ((h|h)|h)|h <;> rw [h] <;> rfl
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind]
    refine (specM_bind_run _ _ (hf.noProbe s w info dest dst bound)).trans ?_
    rfl

theorem SourceFirst.read (hf : SourceFirst inst) (w : Size n)
    (seg : Segment) (src : Addr) (dest : Segment) (dst : Addr) :
    (Emulate_Compare_Memory_Read n seg src dest dst : Walk.Action (BitVec n)) =
      Logical_Mem_Read seg src n .Memory_Read .Normal_Alignment false := by
  funext s
  change (Emulate_Compare_Memory_Read n seg src dest dst).run s =
    (Logical_Mem_Read seg src n .Memory_Read .Normal_Alignment false).run s
  unfold Emulate_Compare_Memory_Read
  rw [assert_of_true w.valid,pure_bind]
  cases h : (Logical_Mem_Read seg src n .Memory_Read .Normal_Alignment false).run s with
  | mk r t =>
    cases r with
    | ok x => exact specM_tryCatch_run _ _ h
    | error e =>
      rw [onError _ _ h]
      cases e with
      | raised e =>
        cases e with
        | Exception_Info info => exact specM_bind_run_error _ _ (hf.competing t w info dest dst)
        | _ => rfl
      | _ => rfl

theorem SourceFirst.pair (hf : SourceFirst inst) (w : Size n)
    (seg : Segment) (src : Addr) (dest : Segment) (dst : Addr) :
    (Emulate_Compare_Memory_Operands n seg src dest dst : Walk.Action (BitVec n × BitVec n)) =
      (do
        let x ← Logical_Mem_Read seg src n .Memory_Read .Normal_Alignment false
        let y ← Logical_Mem_Read dest dst n .Memory_Read .Normal_Alignment false
        pure (x,y)) := by
  funext s
  unfold Emulate_Compare_Memory_Operands
  rw [assert_of_true w.valid,pure_bind]
  refine (specM_bind_run _ _ (hf.order s w seg src dest dst)).trans ?_
  unfold Emulate_Compare_Memory_Transfer
  rw [assert_of_true w.valid,pure_bind]
  simp only [Bool.false_eq_true,↓reduceIte,hf.read w]
  rfl

end Kernel.Proofs.Direct.UserInstr.Strings
