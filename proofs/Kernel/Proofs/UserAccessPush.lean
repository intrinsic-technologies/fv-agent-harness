import Kernel.Proofs.UserAccessChain
import X86Proofs.Program.ReadWrite.Stack

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false

def skipBits (s : BusCpu) (bits : Nat) := {s with oracle := oracleSkip s.oracle bits}

def afterPush (s : BusCpu) (ops : Stores) :=
  {stackAccess s with external := storeBytes ops s.external}

noncomputable def pushAddress (s : BusCpu) (old : Addr) : Address_Translation :=
  { (linearAddressFromOracle s.oracle s.DS s.CPL (old - 8#64)).1 with
    translation_cpl := Runtime.Unsigned (Segment_Selector.RPL s.CS.selector) }

def stackFault (s : BusCpu) : Fault :=
  .raised (.Exception_Info ⟨SS_Exception,0,s.Default_Error_Code⟩)

theorem stackFault_data (s : BusCpu) : DataFault (stackFault s) :=
  ⟨⟨SS_Exception,0,s.Default_Error_Code⟩,rfl,.inr (.inl rfl)⟩

variable {i : Fin 16} {s z : BusCpu} {ops : Stores}

theorem variantPush (v : UserInstr.Prefix.Variant i s z) (hc : Confined i ops) :
    UserInstr.Prefix.Variant i (afterPush s ops) (afterPush z ops) := by
  obtain ⟨st,m,ev,ha,rfl⟩ := v
  have r := hc.replay s st m ev
  apply variantReplay (es := ev) _ ha
  exact ⟨rfl,rfl,r.uart,r.stores,r.bytes⟩

variable [inst : Bindings]

theorem AccessState.push (a : AccessState inst i s) (hc : Confined i ops) :
    AccessState inst i (afterPush s ops) :=
  a.update rfl (hc.protectedFrame s.external) (hc.backed s.external a.backed)

private theorem stackDenied (h : UserState.Hardware inst i s) (stack : s.SS.is_stack = some true)
    (old v : Addr) (noncanonical : endpoints (old - 8#64) 8 = false) :
    (Push_Stack s.SS old s.CS 64 64 v false).run s = (.error (stackFault s),s) := by
  have can : (Is_Canonical_Wrt_Paging_Mode (old - 8#64) 64 false).run s = (.ok false,s) := by
    have hc := canonical h.machine (old - 8#64) 8 (by decide) false
    rw [noncanonical] at hc
    exact hc
  unfold Push_Stack
  simp only [stack]
  spec_run_until [MonadState.get => get_run _, Is_64Bit_Code_Segment => h.flat.is64Bit _ h.machine.lma,
    Is_Canonical_Wrt_Paging_Mode => can]

noncomputable def pushTail (l : Address_Translation) (old v : Addr) : Walk.Action Addr := do
  let p ← Translate_Linear_To_Physical.interpreted l .Memory_Write
  Physical_Mem_Write p 64 v
  return old - 8#64

private theorem stackStart (h : UserState.Hardware inst i s) (stack : s.SS.is_stack = some true)
    (old v : Addr) (ok : endpoints (old - 8#64) 8 = true) :
    (Push_Stack s.SS old s.CS 64 64 v false).run s =
      (pushTail (pushAddress s old) old v).run (skipBits s 336) := by
  have can : (Is_Canonical_Wrt_Paging_Mode (old - 8#64) 64 false).run s = (.ok true,s) := by
    have hc := canonical h.machine (old - 8#64) 8 (by decide) false
    rw [ok] at hc
    exact hc
  have ht : Walk.Machine inst (skipBits s 336) := h.machine.transfer rfl
  have mode : In64BitMode (skipBits s 336) := in64BitMode_of_flatCode64 h.flat ht.lma
  unfold Push_Stack
  simp only [stack]
  spec_run_until [MonadState.get => get_run _, Is_64Bit_Code_Segment => h.flat.is64Bit _ h.machine.lma,
    Is_Canonical_Wrt_Paging_Mode => can,
    Create_Linear_Address => createLinearAddress64_run _ _ h.machine.lma,
    Is_Alignment_Checking_Enabled => ht.align,
    Check_Write_Permission => checkWritePermission_run_of_mode _ _ mode,
    Check_Data_Write_Breakpoint => checkDataWriteBreakpoint_run _ _ _ ⟨h.debug⟩]
  rfl

private theorem pushAttempt (h : UserState.Hardware inst i s) (v : UserInstr.Prefix.Variant i s z) :
    Attempt inst s.external.ram i (skipBits z 336) := by
  obtain ⟨_,_,_,ha,rfl⟩ := v
  exact ⟨h.machine.transfer rfl,h.root,readFrame (s := s) ha⟩

theorem push64 (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (stack : s.SS.is_stack = some true)
    (cs : s.CS.selector = 0x2b) (old v : Addr) :
    (∃ e bits, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Push_Stack s.SS old s.CS 64 64 v false).run z = (.error e,skipBits z bits)) ∨
    (∃ ops, Confined i ops ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Push_Stack s.SS old s.CS 64 64 v false).run z = (.ok (old-8#64),afterPush z ops)) := by
  cases can : endpoints (old - 8#64) 8
  · refine .inl ⟨stackFault s,0,stackFault_data s,?_⟩
    intro z hz
    have hw := variantHardware h hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rw [skipBits,oracleSkip_zero]
    exact stackDenied hw stack old v can
  let l := pushAddress s old
  have cpl : l.translation_cpl = 3 := by
    change Runtime.Unsigned (Segment_Selector.RPL s.CS.selector) = 3
    rw [cs]; rfl
  have user : User l := by
    refine ⟨?_,rfl⟩
    unfold Is_User_Mode_Access
    rw [cpl]
    rfl
  have init (z : BusCpu) (hz : UserInstr.Prefix.Variant i s z) :
      (Push_Stack s.SS old s.CS 64 64 v false).run z = (pushTail l old v).run (skipBits z 336) := by
    have hw := variantHardware h hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact stackStart hw stack old v can
  have tabs : Tables s.external.ram i := ⟨h.focus.tree,h.focus.boot,h.focus.devices,holes,backed⟩
  rcases tabs.access (n := 8) user .Memory_Write rfl (by decide) (by decide) cpl with
      ⟨addr,reason,fail⟩ | ⟨p,span,_,run⟩
  · refine .inl ⟨_,336,pfFault addr .Memory_Write reason,?_⟩
    intro z hz
    rw [init z hz]
    exact specM_bind_run_error _ _ (fail _ (pushAttempt h hz))
  · refine .inr ⟨_,span.confined (n := 64) v,?_⟩
    intro z hz
    have hw := pushAttempt h hz
    rw [init z hz]
    unfold pushTail
    spec_bind_with (run _ hw)
    spec_bind_with (span.write (n := 64) (by decide) backed hw v)
    rfl

end Kernel.Proofs.Direct.UserAccess
