import Kernel.Proofs.RunNmiAccess
import Kernel.Proofs.InterruptPush

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees InterruptPush
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable [inst : Bindings] {s : BusCpu} {ss : Segment}

theorem pushAt (hc : Access inst s) (hss : ss.is_stack = some true) (a v : Addr)
    (dest : 0x100000 ≤ (a-8).toNat ∧ (a-8).toNat + 8 ≤ 2^30)
    (back : ∀ j, j < 8 → (peek s.external.ram ((a-8) + BitVec.ofNat 64 j)).isSome) :
    (Push_Stack ss a kcs 64 64 v false).run s =
      (.ok (a - 8 : Addr),write s (a-8) v) := by
  let t : BusCpu := {s with oracle := oracleSkip s.oracle 336}
  have ht : Access inst t := hc.same rfl rfl
  have can := hc.machine.canonical_low (a-8) 8 (by decide) (by omega) false
  have mode : In64BitMode t := in64BitMode_of_flatCode64 ht.flat ht.machine.lma
  let l : Address_Translation :=
    { (linearAddressFromOracle s.oracle s.DS s.CPL (a - 8)).1 with translation_cpl := 0 }
  have hs : Walk.Supervisor l := Walk.Supervisor.of_cpl rfl rfl
  obtain ⟨p,htr,hid⟩ := ht.physical l .Memory_Write 8 rfl (by decide)
    (show 0 ≤ (0:Int) ∧ (0:Int) ≤ 3 by decide) hs
    (show 0x100000 ≤ (a-8).toNat by omega) (show (a-8).toNat + 8 ≤ 2^30 by omega)
  have phys := physicalMemWrite_run 64 (by decide) hid v t (ht.machine.env.smrr t)
    (by intro j hj; rw [bus_present]; exact back j hj)
  unfold Push_Stack
  simp only [hss]
  spec_run [MonadState.get => get_run _,
    Is_64Bit_Code_Segment => kcs_mode s hc.machine.lma,
    Is_Canonical_Wrt_Paging_Mode => can,
    Create_Linear_Address => createLinearAddress64_run _ _ hc.machine.lma,
    Is_Alignment_Checking_Enabled => ht.machine.align,
    Check_Write_Permission => checkWritePermission_run_of_mode _ _ mode,
    Check_Data_Write_Breakpoint => checkDataWriteBreakpoint_run _ _ _ ⟨ht.debug⟩,
    Translate_Linear_To_Physical.interpreted => htr,
    Physical_Mem_Write => phys]

theorem push (hc : Access inst s) (back : InterruptFrame.Backed s.external.ram)
    (hss : ss.is_stack = some true) (a v : Addr)
    (bounds : 0x1208fe0 ≤ a.toNat ∧ a.toNat ≤ 0x1209000) :
    (Push_Stack ss a kcs 64 64 v false).run s =
      (.ok (a - 8 : Addr),write s (a-8) v) := by
  have dest := destination a bounds
  unfold InFrame at dest
  refine pushAt hc hss a v ⟨by omega,by omega⟩ ?_
  intro j hj
  apply back
  rw [InterruptFrame.inside, addr_sum _ _ (by omega)]
  omega

structure Pushes (ss : Segment) (b : X86.State Ram) (s : BusCpu) : Prop where
  savedSS : (Push_Stack ss 0x1209000 kcs 64 64 (BitVec.zeroExtend 64 b.SS.selector) false).run s =
    (.ok (0x1208ff8 : Addr),afterSS b s)
  rsp : (Push_Stack ss 0x1208ff8 kcs 64 64 (regRsp b) false).run (afterSS b s) =
    (.ok (0x1208ff0 : Addr),afterRsp b s)
  flags : (Push_Stack ss 0x1208ff0 kcs 64 64 (expectedNmiSavedRflags b) false).run
    (afterRsp b s) = (.ok (0x1208fe8 : Addr),afterFlags b s)
  cs : (Push_Stack ss 0x1208fe8 kcs 64 64 (BitVec.zeroExtend 64 b.CS.selector) false).run
    (afterFlags b s) = (.ok (0x1208fe0 : Addr),afterCS b s)
  rip : (Push_Stack ss 0x1208fe0 kcs 64 64 b.RIP false).run (afterCS b s) =
    (.ok (0x1208fd8 : Addr),five b s)

theorem pushes (hc : Access inst s) (back : InterruptFrame.Backed s.external.ram)
    (hss : ss.is_stack = some true) (b : X86.State Ram) : Pushes ss b s := by
  have h₁ : Access inst (afterSS b s) :=
    hc.transfer (write_fixed _ _ _) (write_pages _ _ _ (by decide))
  have h₂ : Access inst (afterRsp b s) :=
    h₁.transfer (write_fixed _ _ _) (write_pages _ _ _ (by decide))
  have h₃ : Access inst (afterFlags b s) :=
    h₂.transfer (write_fixed _ _ _) (write_pages _ _ _ (by decide))
  have h₄ : Access inst (afterCS b s) :=
    h₃.transfer (write_fixed _ _ _) (write_pages _ _ _ (by decide))
  have b₁ : InterruptFrame.Backed (afterSS b s).external.ram :=
    write_backed (s := s) back _ _
  have b₂ : InterruptFrame.Backed (afterRsp b s).external.ram :=
    write_backed (s := afterSS b s) b₁ _ _
  have b₃ : InterruptFrame.Backed (afterFlags b s).external.ram :=
    write_backed (s := afterRsp b s) b₂ _ _
  have b₄ : InterruptFrame.Backed (afterCS b s).external.ram :=
    write_backed (s := afterFlags b s) b₃ _ _
  exact ⟨push hc back hss 0x1209000 _ (by decide),push h₁ b₁ hss 0x1208ff8 _ (by decide),
    push h₂ b₂ hss 0x1208ff0 _ (by decide),push h₃ b₃ hss 0x1208fe8 _ (by decide),
    push h₄ b₄ hss 0x1208fe0 _ (by decide)⟩

end Kernel.Proofs.Direct.RunNmi
