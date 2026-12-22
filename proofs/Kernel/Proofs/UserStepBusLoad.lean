import Kernel.Proofs.UserStepBusAccess
import Kernel.Proofs.UserAccessRead

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped startVA)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option pp.maxSteps 440

variable [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16}
  {s : BusCpu} {seg : Segment} {off a : Addr} {n : Nat}

theorem request_run {α : Type} (h : UserState.Hardware inst i s)
    (hs : UserAccess.SegmentOK seg off a) (w : UserAccess.Width n)
    (align : Memory_Alignment_Type) (kind : Memory_Access_Type) (wr : Bool)
    (next : Address_Translation → Walk.Action α)
    (lin : UserAccess.linearResult (UserAccess.logical s seg off n) a align =
      .ok (UserAccess.linearize (UserAccess.logical s seg off n) a))
    {ph : Address_Translation}
    (tr : (Translate_Linear_To_Physical.interpreted
        (UserAccess.linearize (UserAccess.logical s seg off n) a) kind).run (afterFetches s 1) =
      (.ok ph,afterFetches s 1)) :
    (UserAccess.request seg off n align kind wr next).run s = (next ph).run (afterFetches s 1) := by
  have ht : Walk.Machine inst (afterFetches s 1) := h.machine.transfer rfl
  have pos : 0 < (UserAccess.logical s seg off n).num_bytes := by
    change (0 : Int) < (↑(n/8 : Nat) : Int)
    have := w.bounds
    omega
  have hl := UserAccess.linear ht h.flat (UserAccess.logical s seg off n) a hs pos align false
  rw [lin] at hl
  unfold UserAccess.request
  rw [specM_bind_run _ _ (UserAccess.create s seg off w),
    specM_bind_run _ _ (show (get : Walk.Action BusCpu).run (afterFetches s 1) =
      (.ok (afterFetches s 1),afterFetches s 1) from rfl)]
  spec_bind_with hl
  spec_bind_with (UserAccess.divide n (afterFetches s 1))
  spec_bind_with (UserAccess.debugCheck_run wr a _ (afterFetches s 1) h.debug)
  exact specM_bind_run _ _ tr

theorem logicalRead (h : UserState.Hardware inst i s) (win : Window live i s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i)
    (hs : UserAccess.SegmentOK seg off a) (w : UserAccess.Width n)
    (align : Memory_Alignment_Type)
    (lin : UserAccess.linearResult (UserAccess.logical s seg off n) a align =
      .ok (UserAccess.linearize (UserAccess.logical s seg off n) a))
    {A : AddressSpace} (lo : startVA ≤ a.toNat)
    (fit : (a.toNat : Int) % 4096 + (↑(n/8 : Nat) : Int) ≤ 4096)
    (mapped : ∀ j < n/8, IsMapped live (a.toNat + j))
    (cov : ∀ j < n/8, A.vaToPa (a + BitVec.ofNat 64 j) = some (slotByte i (a.toNat + j))) :
    (Logical_Mem_Read seg off n .Memory_Read align false).run s =
      (.ok (memLoad (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) a n),
        dataAccess s "load") := by
  rw [UserAccess.readStart (kind := .Memory_Read) (lock := false) h w seg off align (.inl rfl)
    (fun e => absurd e (by decide))]
  let l := UserAccess.linearize (UserAccess.logical s seg off n) a
  have h1 : UserState.Hardware inst i (afterFetches s 1) := h.transfer rfl (Frame.refl _)
  have hu : UserAccess.User l := by
    refine ⟨?_,rfl⟩
    unfold Is_User_Mode_Access
    rw [show l.translation_cpl = 3 from h.cpl]
    rfl
  have pos : 0 < l.num_bytes := by
    change (0 : Int) < (↑(n/8 : Nat) : Int)
    have := w.bounds
    omega
  have lo' : startVA ≤ l.linear_address.toNat := lo
  have tr := single h1 win hu .Memory_Read pos fit (mapped 0 w.bounds.1)
  rw [request_run h hs w align .Memory_Read false (UserAccess.readTail n false) lin tr]
  have span : UserAccess.Span i
      (singleTranslation l (UserAccess.userWB l (slotByte i l.linear_address.toNat))) (n/8) := by
    refine ⟨h.cpl,fun hs => absurd (show false = true from hs) (by decide),fun j hj => ?_⟩
    rw [single_byte lo' j]
    obtain ⟨_,hit⟩ := win _ (mapped j hj)
    exact userByteAddress_in_slot hit
  have cov' : Covers A
      (singleTranslation l (UserAccess.userWB l (slotByte i l.linear_address.toNat))) a (n/8) := by
    intro j hj
    rw [single_byte lo' j]
    exact cov j hj
  exact UserStepBus.read h1 span cov' w.bounds.2.2 backed

end Kernel.Proofs.Direct.UserStepBus
