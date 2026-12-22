import Kernel.Proofs.UserInstr
import X86Proofs.Step.Completion
import X86Proofs.Core.Mode

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def swap (s : BusCpu) (status : UInt8) (m : Ram) : BusCpu :=
  { s with external := { s.external with ram := m, status := status } }

def ReadSet (i : Fin 16) (p : Addr) : Prop :=
  (Kernel.Spec.Layout.c6iMetalLayout.slotRange i).contains p ∨
  (Kernel.Spec.Layout.c6iMetalLayout.pageTables.contains p ∧ ¬ OtherSlotsPageTables Kernel.Spec.PinnedKernel.pinnedKernel i p) ∨
  (DescriptorTables Kernel.Spec.Layout.c6iMetalLayout).contains p

def perturb (s : BusCpu) (status : UInt8) (m : Ram) (es : List (String × String)) : BusCpu :=
  { swap s status m with traceEventsRev := s.traceEventsRev ++ es }

theorem perturb_nil (s : BusCpu) (st : UInt8) (m : Ram) :
    perturb s st m [] = swap s st m := by
  unfold perturb
  rw [List.append_nil]
  rfl

def ramCpu (s : BusCpu) : X86.State Ram := { s with external := s.external.ram }

structure Controls (s t : BusCpu) : Prop where
  pat : t.IA32_PAT = s.IA32_PAT
  deft : t.IA32_MTRR_DEF_TYPE = s.IA32_MTRR_DEF_TYPE
  fixed : t.MTRR_Fixed = s.MTRR_Fixed
  base : t.MTRR_Base = s.MTRR_Base
  mask : t.MTRR_Mask = s.MTRR_Mask
  vmx : t.VMX_Operation_Mode = s.VMX_Operation_Mode
  backed : ∀ p, (peek s.external.ram p).isSome → (peek t.external.ram p).isSome
  nmi : s.Event_Blocked.NMI_BLOCKED = false → t.Event_Blocked.NMI_BLOCKED = false

structure CodeOK (s t : BusCpu) : Prop where
  selector : t.CS.selector = s.CS.selector
  flat : FlatCode64 t.CS
  stack : t.CS.is_stack = some false
  code : t.CS.is_code.isSome
  data : t.CS.is_64bit_mode_data_segment.isSome

abbrev Result (α : Type) := Except (Runtime.Error X86.Exception) α

inductive FetchExit (i : Fin 16) (s : BusCpu) : Result Unit → BusCpu → Prop
  | gap {msg : String} {t : BusCpu} (tag : msg.startsWith "unimplemented feature: " = true) :
      FetchExit i s (.error (.externalFailure msg)) t
  | ok {t : BusCpu} (post : Post i (ramCpu s) t) (mode : In64BitMode t)
      (branch : t.CPL = 0 → t.Branch_Taken = true)
      (cs : t.CPL = 3 → CodeOK s t) (controls : Controls s t) :
      FetchExit i s (.ok ()) t
  | fault {t : BusCpu} (info : Exception_Info)
      (vector : info.vector ∈ ([0,1,5,6,7,8,10,11,12,13,14,16,17,18,19,21] : List Int))
      (debug : info.vector = 1 → t.Execution_Debug_Cause ≠ .Debug_No_Exception)
      (active : t.Thread_Status = .THREAD_ACTIVE) (stack : t.SS.is_stack = some true)
      (descriptor : t.SS.descriptor_valid = some true)
      (post : Post i (ramCpu s) t) (user : t.CPL = 3) (cs : CodeOK s t)
      (concurrent : t.Concurrent_Exception.valid = false) (controls : Controls s t) :
      FetchExit i s (.error (.raised (.Exception_Info info))) t

variable [Bindings] {i : Fin 16} {s t : BusCpu}

abbrev Scan := Instruction_Context × Instruction_Map × Addr × BitVec 8

theorem fetch_prefix_error {err : Runtime.Error X86.Exception}
    (scan : (Decode_Prefixes s.RIP).run s = some (.error err,t)) :
    Fetch_And_Execute.run s = some (.error err,t) := by
  unfold Fetch_And_Execute
  rw [accelerated_eq_self]
  unfold Fetch_And_Execute.source
  refine (partialSpecM_get_bind_run _ s).trans ?_
  exact partialSpecM_bind_run_error _ _ scan

variable {ctx : Instruction_Context} {op : BitVec 8} {ip : Addr} {map : Instruction_Map}

theorem fetch_legacy0
    (scan : (Decode_Prefixes s.RIP).run s = some (.ok (ctx,.Map_Legacy_0,ip,op),t)) :
    Fetch_And_Execute.run s =
      (completeDecoded (ctx.rex2_prefix_present || scanPreservesRepeat op ctx)
        (Decode_Legacy_0 ip ctx)).run t := by
  unfold Fetch_And_Execute
  rw [accelerated_eq_self]
  unfold Fetch_And_Execute.source
  refine (partialSpecM_get_bind_run _ s).trans ?_
  refine (partialSpecM_bind_run _ _ scan).trans ?_
  simp only [HAnd.hAnd, AndOp.and, strictAnd, HOr.hOr, OrOp.or, strictOr,
    beq_self_eq_true, Bool.and_true]
  unfold completeDecoded scanPreservesRepeat
  cases hr : ctx.rex2_prefix_present <;> cases hp : (ctx.rep_prefix != 0) <;> rfl

theorem fetch_legacy1
    (scan : (Decode_Prefixes s.RIP).run s = some (.ok (ctx,.Map_Legacy_1,ip,op),t)) :
    Fetch_And_Execute.run s =
      (completeDecoded ctx.rex2_prefix_present (Decode_Legacy_1 ip ctx)).run t := by
  unfold Fetch_And_Execute
  rw [accelerated_eq_self]
  unfold Fetch_And_Execute.source
  refine (partialSpecM_get_bind_run _ s).trans ?_
  refine (partialSpecM_bind_run _ _ scan).trans ?_
  simp only [HAnd.hAnd, AndOp.and, strictAnd, HOr.hOr, OrOp.or, strictOr,
    show (Instruction_Map.Map_Legacy_1 == Instruction_Map.Map_Legacy_0) = false from rfl,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  rfl

theorem fetch_invalid
    (scan : (Decode_Prefixes s.RIP).run s = some (.ok (ctx,.Map_Invalid,ip,op),t)) :
    Fetch_And_Execute.run s =
      some (.error (.raised (.Exception_Info ⟨UD_Exception, 0, 0⟩)),t) := by
  unfold Fetch_And_Execute
  rw [accelerated_eq_self]
  unfold Fetch_And_Execute.source
  refine (partialSpecM_get_bind_run _ s).trans ?_
  refine (partialSpecM_bind_run _ _ scan).trans ?_
  dsimp only
  cases hp : (ctx.rep_prefix != 0) <;> rfl

def gapMessage : Instruction_Map → Option String
  | .Map_Legacy_2 => some "unimplemented feature: unselected Decode_Legacy_2 instruction"
  | .Map_Legacy_3 => some "unimplemented feature: unselected Decode_Legacy_3 instruction"
  | .Map_VEX_1 => some "unimplemented feature: unselected Decode_VEX_1 instruction"
  | .Map_VEX_2 => some "unimplemented feature: unselected Decode_VEX_2 instruction"
  | .Map_VEX_3 => some "unimplemented feature: unselected Decode_VEX_3 instruction"
  | .Map_VEX_4 => some "unimplemented feature: unselected Decode_VEX_4 instruction"
  | .Map_VEX_5 => some "unimplemented feature: unselected Decode_VEX_5 instruction"
  | .Map_VEX_6 => some "unimplemented feature: unselected Decode_VEX_6 instruction"
  | .Map_VEX_7 => some "unimplemented feature: unselected Decode_VEX_7 instruction"
  | .Map_EVEX_1 => some "unimplemented feature: unselected Decode_EVEX_1 instruction"
  | .Map_EVEX_2 => some "unimplemented feature: unselected Decode_EVEX_2 instruction"
  | .Map_EVEX_3 => some "unimplemented feature: unselected Decode_EVEX_3 instruction"
  | .Map_EVEX_4 => some "unimplemented feature: unselected Decode_EVEX_4 instruction"
  | .Map_EVEX_5 => some "unimplemented feature: unselected Decode_EVEX_5 instruction"
  | .Map_EVEX_6 => some "unimplemented feature: unselected Decode_EVEX_6 instruction"
  | .Map_EVEX_7 => some "unimplemented feature: unselected Decode_EVEX_7 instruction"
  | _ => none

omit [Bindings] in
theorem gapMessage.tag {msg : String} (h : gapMessage map = some msg) :
    msg.startsWith "unimplemented feature: " = true := by
  cases map <;> simp only [gapMessage, reduceCtorEq, Option.some.injEq] at h <;>
    first | contradiction | (subst msg; decide +kernel)

def gapDecoder : Instruction_Map → Addr → Instruction_Context →
    Runtime.SpecM X86.Exception BusCpu Unit
  | .Map_Legacy_2 => Decode_Legacy_2
  | .Map_Legacy_3 => Decode_Legacy_3
  | .Map_VEX_1 => Decode_VEX_1
  | .Map_VEX_2 => Decode_VEX_2
  | .Map_VEX_3 => Decode_VEX_3
  | .Map_VEX_4 => Decode_VEX_4
  | .Map_VEX_5 => Decode_VEX_5
  | .Map_VEX_6 => Decode_VEX_6
  | .Map_VEX_7 => Decode_VEX_7
  | .Map_EVEX_1 => Decode_EVEX_1
  | .Map_EVEX_2 => Decode_EVEX_2
  | .Map_EVEX_3 => Decode_EVEX_3
  | .Map_EVEX_4 => Decode_EVEX_4
  | .Map_EVEX_5 => Decode_EVEX_5
  | .Map_EVEX_6 => Decode_EVEX_6
  | .Map_EVEX_7 => Decode_EVEX_7
  | _ => fun _ _ => pure ()

theorem fetch_unselected {msg : String} {err : Runtime.Error X86.Exception} {u : BusCpu}
    (h : gapMessage map = some msg)
    (scan : (Decode_Prefixes s.RIP).run s = some (.ok (ctx,map,ip,op),t))
    (run : (gapDecoder map ip ctx).run t = (.error err,u)) :
    Fetch_And_Execute.run s = some (.error err,u) := by
  unfold Fetch_And_Execute
  rw [accelerated_eq_self]
  unfold Fetch_And_Execute.source
  refine (partialSpecM_get_bind_run _ s).trans ?_
  refine (partialSpecM_bind_run _ _ scan).trans ?_
  cases map <;> simp only [gapMessage, reduceCtorEq, Option.some.injEq] at h <;>
    first | contradiction | (dsimp only; cases hp : (ctx.rep_prefix != 0) <;>
      exact partialSpecM_bind_run_error _ _ (congrArg some run))

end Kernel.Proofs.Direct.UserInstr
