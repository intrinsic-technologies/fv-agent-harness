import Kernel.Proofs.UserStepBusLoad

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86.Machine.Bindings.PhysicalAccess
open Kernel.Spec.PageTable
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped startVA)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option pp.maxSteps 440

variable {i : Fin 16}

theorem second_toNat (l : Address_Translation) (h : l.linear_address.toNat + 4096 < 2^64) :
    (secondPageAccess l).linear_address.toNat =
      l.linear_address.toNat + (4096 - l.linear_address.toNat % 4096) := by
  change (BitVec.add l.linear_address (BitVec.ofInt 64 (pageHeadBytes l.linear_address))).toNat = _
  rw [pageHeadBytes_eq, BitVec.ofInt_natCast]
  exact addr_sum l.linear_address (4096 - l.linear_address.toNat % 4096) (by omega)

theorem cross_byte {l : Address_Translation} (lo : startVA ≤ l.linear_address.toNat)
    (hb : (secondPageAccess l).linear_address.toNat =
      l.linear_address.toNat + (4096 - l.linear_address.toNat % 4096)) (j : Nat) :
    physicalByteAddress (splitTranslation l
        (UserAccess.userWB (firstPageAccess l) (slotByte i l.linear_address.toNat))
        (UserAccess.userWB (secondPageAccess l)
          (slotByte i (secondPageAccess l).linear_address.toNat))) j =
      slotByte i (l.linear_address.toNat + j) := by
  rw [hb]
  simp only [physicalByteAddress,splitTranslation,UserAccess.userWB,UserAccess.userTranslation,
    Walk.translated,firstPageAccess,Bool.true_and,pageHeadBytes_eq,Int.toNat_natCast,
    decide_eq_true_eq]
  split
  · rename_i ge
    exact (slotByte_add i (by omega) _).trans (congrArg (slotByte i) (by omega))
  · exact slotByte_add i lo j

variable [inst : Bindings] {live : JobChannel.Startup.Window.Present}
  {s : BusCpu} {seg : Segment} {off a : Addr} {n : Nat}

theorem logicalReadAny (h : UserState.Hardware inst i s) (win : Window live i s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i)
    (hs : UserAccess.SegmentOK seg off a) (w : UserAccess.Width n)
    (align : Memory_Alignment_Type)
    (lin : UserAccess.linearResult (UserAccess.logical s seg off n) a align =
      .ok (UserAccess.linearize (UserAccess.logical s seg off n) a))
    {A : AddressSpace}
    (mapped : ∀ j < n/8, IsMapped live (a.toNat + j))
    (cov : ∀ j < n/8, A.vaToPa (a + BitVec.ofNat 64 j) = some (slotByte i (a.toNat + j))) :
    (Logical_Mem_Read seg off n .Memory_Read align false).run s =
      (.ok (memLoad (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) a n),
        dataAccess s "load") := by
  have m0 := mapped 0 w.bounds.1
  have lo : startVA ≤ a.toNat := m0.1
  by_cases over : 4096 < (a.toNat : Int) % 4096 + (↑(n/8 : Nat) : Int)
  · rw [UserAccess.readStart (kind := .Memory_Read) (lock := false) h w seg off align (.inl rfl)
      (fun e => absurd e (by decide))]
    let l := UserAccess.linearize (UserAccess.logical s seg off n) a
    have h1 : UserState.Hardware inst i (afterFetches s 1) := h.transfer rfl (Frame.refl _)
    have hu : UserAccess.User l := by
      refine ⟨?_,rfl⟩
      unfold Is_User_Mode_Access
      rw [show l.translation_cpl = 3 from h.cpl]
      rfl
    have wb := w.bounds
    have pos : 0 < l.num_bytes := by
      change (0 : Int) < (↑(n/8 : Nat) : Int)
      omega
    have lo' : startVA ≤ l.linear_address.toNat := lo
    have top : a.toNat + 4096 < 2^64 := by
      have : a.toNat < 2^32 + 2^26 := by
        have := m0.2.1
        change a.toNat + 0 < 2^32 + 2^26 at this
        omega
      omega
    have hb := second_toNat l top
    have sec : IsMapped live (secondPageAccess l).linear_address.toNat := by
      rw [hb]
      exact mapped (4096 - a.toNat % 4096) (by omega)
    have tr := cross h1 win hu .Memory_Read pos over m0 sec
    rw [request_run h hs w align .Memory_Read false (UserAccess.readTail n false) lin tr]
    have span : UserAccess.Span i (splitTranslation l
        (UserAccess.userWB (firstPageAccess l) (slotByte i l.linear_address.toNat))
        (UserAccess.userWB (secondPageAccess l)
          (slotByte i (secondPageAccess l).linear_address.toNat))) (n/8) := by
      refine ⟨h.cpl,fun _ => ?_,fun j hj => ?_⟩
      · change 0 < pageHeadBytes a ∧ pageHeadBytes a < ((n/8 : Nat) : Int)
        rw [pageHeadBytes_eq]
        omega
      · rw [cross_byte lo' hb j]
        obtain ⟨_,hit⟩ := win _ (mapped j hj)
        exact userByteAddress_in_slot hit
    have cov' : Covers A (splitTranslation l
        (UserAccess.userWB (firstPageAccess l) (slotByte i l.linear_address.toNat))
        (UserAccess.userWB (secondPageAccess l)
          (slotByte i (secondPageAccess l).linear_address.toNat))) a (n/8) := by
      intro j hj
      rw [cross_byte lo' hb j]
      exact cov j hj
    exact UserStepBus.read h1 span cov' wb.2.2 backed
  · exact logicalRead h win backed hs w align lin lo (Int.not_lt.mp over) mapped cov

end Kernel.Proofs.Direct.UserStepBus
