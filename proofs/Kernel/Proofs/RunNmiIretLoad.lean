import Kernel.Proofs.RunNmiControl
import Kernel.Proofs.RunNmiGate
import Kernel.Proofs.NmiReturnTail
import Kernel.Proofs.RunNmiFlags
import Kernel.Proofs.RunNmiCanonical

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees DescriptorRead
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

def ucs := mkBootSeg 0x2b 0x00affb000000ffff 0 true false true false
def uss := mkBootSeg 0x23 0x00cff3000000ffff 0 true true false false

theorem ucs_mode {σ : Type} (s : X86.State σ) (hl : s.IA32_EFER.LMA = 1) :
    (Is_64Bit_Code_Segment ucs).run s = (.ok true,s) := by
  unfold Is_64Bit_Code_Segment
  change (Except.ok (s.IA32_EFER.LMA == (1 : BitVec 1) && true && true && true),s) = _
  rw [hl]
  rfl

theorem ucs_flat : FlatCode64 ucs := by
  refine ⟨fun _ hl => ucs_mode _ hl,fun s off hl => ?_⟩
  unfold Compute_Linear_Address
  rw [specM_bind_run _ _ (ucs_mode s hl)]
  rfl

variable {s : BusCpu} [inst : Bindings]

omit inst in
theorem checkCS (priv : s.CPL = 0) (sel : Segment_Selector)
    (nn : Is_Null_Segment_Selector sel = .ok false) :
    (Emulate_Stack_Return_CS_Check .IRET_Header sel).run s = (.ok (),s) := by
  unfold Emulate_Stack_Return_CS_Check
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok nn s)
  spec_bind_with (Nmi.readPriv priv)
  apply skipGuard
  · exact decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
  rfl

theorem iretStack {sel : Segment_Selector} {cpl : Int} {flags : Addr} {ss : Segment} {t : BusCpu}
    (ok : (Load_Stack_Segment sel s.SS cpl flags true).run s = (.ok ss,t)) :
    (Iret_Load_Stack_Segment sel cpl flags).run s = (.ok ss,t) := by
  unfold Iret_Load_Stack_Segment
  spec_bind_with (get_run s)
  refine Eq.trans (specM_bind_run _ _
    (specM_tryCatch_run _ _ (value := ⟨(),ss⟩) (t := t) ?_)) ?_
  · spec_bind_with (get_run s)
    spec_bind_with ok
    rfl
  · rfl

theorem nullSS (hc : Access inst s) (stack : s.SS.is_stack = some true) (flags : Addr) :
    (Iret_Load_Stack_Segment 0 0 flags).run s = (.ok (nullStack s.SS),s) := by
  apply iretStack
  have init : (Runtime.readInitialized s.SS.is_stack : Walk.Action Bool).run s =
      (.ok true,s) := by rw [stack]; rfl
  unfold Load_Stack_Segment
  spec_bind_rfl
  spec_bind_with init
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 0 = .ok true from rfl) s)
  spec_bind_with (in64BitMode_of_flatCode64 hc.flat hc.machine.lma)
  spec_bind_with (liftM_run_of_ok (null_stack s.SS) s)
  rfl

theorem kernelCS (hc : Access inst s) (tab : Tables s)
    (role : DescriptorRead.loaded s.CS 8 0x00af9b000000ffff = kcs) :
    (Load_Segment_Descriptor 8 s.CS false).run s = (.ok kcs,afterLinear s) := by
  rw [← role]
  exact load tab hc 8 _ rfl rfl (by decide) tab.installed.cs

theorem kernelSS (hc : Access inst s) (tab : Tables s)
    (stack : s.SS.is_stack = some true)
    (role : DescriptorRead.loaded s.SS 0x10 0x00cf93000000ffff = kss) (flags : Addr) :
    (Iret_Load_Stack_Segment 0x10 0 flags).run s = (.ok kss,afterLinear s) := by
  have init : (Runtime.readInitialized s.SS.is_stack : Walk.Action Bool).run s =
      (.ok true,s) := by rw [stack]; rfl
  have desc := load tab hc 0x10 s.SS rfl rfl (by decide) tab.installed.ss
  rw [role] at desc
  apply iretStack
  unfold Load_Stack_Segment
  spec_bind_rfl
  spec_bind_with init
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 0x10 = .ok false from rfl) s)
  spec_bind_with desc
  rfl

theorem userCS (hc : Access inst s) (tab : Tables s)
    (role : DescriptorRead.loaded s.CS 0x2b 0x00affb000000ffff = ucs) :
    (Load_Segment_Descriptor 0x2b s.CS false).run s = (.ok ucs,afterLinear s) := by
  rw [← role]
  exact load tab hc 0x2b _ rfl rfl (by decide) tab.installed.userCode

theorem userSS (hc : Access inst s) (tab : Tables s)
    (stack : s.SS.is_stack = some true)
    (role : DescriptorRead.loaded s.SS 0x23 0x00cff3000000ffff = uss) (flags : Addr) :
    (Iret_Load_Stack_Segment 0x23 3 flags).run s = (.ok uss,afterLinear s) := by
  have init : (Runtime.readInitialized s.SS.is_stack : Walk.Action Bool).run s =
      (.ok true,s) := by rw [stack]; rfl
  have desc := load tab hc 0x23 s.SS rfl rfl (by decide) tab.installed.userData
  rw [role] at desc
  apply iretStack
  unfold Load_Stack_Segment
  spec_bind_rfl
  spec_bind_with init
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 0x23 = .ok false from rfl) s)
  spec_bind_with desc
  rfl

end Kernel.Proofs.Direct.RunNmi
