import Kernel.Proofs.UserStepBusLoadCross
import Kernel.Proofs.UserAccessWrite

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

variable [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16}
  {t : BusCpu} {n : Nat}

theorem translated (h : UserState.Hardware inst i t) (win : Window live i t.external.ram)
    (l : Address_Translation) (hu : UserAccess.User l) (kind : Memory_Access_Type)
    (w : UserAccess.Width n) (hn : l.num_bytes = (↑(n/8 : Nat) : Int))
    (cpl : l.translation_cpl = 3)
    (mapped : ∀ j < n/8, IsMapped live (l.linear_address.toNat + j))
    {A : AddressSpace}
    (cov : ∀ j < n/8, A.vaToPa (BitVec.add l.linear_address (BitVec.ofNat 64 j)) =
      some (slotByte i (l.linear_address.toNat + j))) :
    ∃ ph, (Translate_Linear_To_Physical.interpreted l kind).run t = (.ok ph,t) ∧
      UserAccess.Span i ph (n/8) ∧ ph.translation1.memory_type = .Memory_Type_Write_Back ∧
      Covers A ph l.linear_address (n/8) := by
  have wb := w.bounds
  have m0 := mapped 0 wb.1
  have lo : startVA ≤ l.linear_address.toNat := m0.1
  have pos : 0 < l.num_bytes := by rw [hn]; omega
  have inSlot : ∀ j < n/8, (c6iMetalLayout.slotRange i).contains
      (slotByte i (l.linear_address.toNat + j)) := fun j hj => by
    obtain ⟨_,hit⟩ := win _ (mapped j hj)
    exact userByteAddress_in_slot hit
  by_cases over : 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes
  · have top : l.linear_address.toNat + 4096 < 2^64 := by
      have : l.linear_address.toNat < 2^32 + 2^26 := by
        have := m0.2.1
        change l.linear_address.toNat + 0 < 2^32 + 2^26 at this
        omega
      omega
    have hb := second_toNat l top
    have sec : IsMapped live (secondPageAccess l).linear_address.toNat := by
      rw [hb]
      exact mapped (4096 - l.linear_address.toNat % 4096) (by rw [hn] at over; omega)
    refine ⟨_,cross h win hu kind pos over m0 sec,⟨cpl,fun _ => ?_,fun j hj => ?_⟩,rfl,
      fun j hj => ?_⟩
    · change 0 < pageHeadBytes l.linear_address ∧
        pageHeadBytes l.linear_address < ((n/8 : Nat) : Int)
      rw [pageHeadBytes_eq]
      rw [hn] at over
      omega
    · rw [cross_byte lo hb j]
      exact inSlot j hj
    · rw [cross_byte lo hb j]
      exact cov j hj
  · have fit := Int.not_lt.mp over
    refine ⟨_,single h win hu kind pos fit m0,
      ⟨cpl,fun hs => absurd (show false = true from hs) (by decide),fun j hj => ?_⟩,rfl,
      fun j hj => ?_⟩
    · rw [single_byte lo j]
      exact inSlot j hj
    · rw [single_byte lo j]
      exact cov j hj

variable {s : BusCpu} {seg : Segment} {off a : Addr}

theorem logicalWrite (h : UserState.Hardware inst i s) (win : Window live i s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i)
    (hs : UserAccess.SegmentOK seg off a) (w : UserAccess.Width n)
    (lin : UserAccess.linearResult (UserAccess.logical s seg off n) a .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical s seg off n) a))
    {A : AddressSpace}
    (mapped : ∀ j < n/8, IsMapped live (a.toNat + j))
    (cov : ∀ j < n/8, A.vaToPa (a + BitVec.ofNat 64 j) = some (slotByte i (a.toNat + j)))
    (v : BitVec n) (ty : Memory_Type) (nt : Bool) :
    ∃ b : Uart.Bus,
      (Logical_Mem_Write (size := n) seg off v .Normal_Alignment false false ty nt).run s =
        (.ok (),{afterFetches s 1 with
          external := b
          traceEventsRev := ("isa.memory","store") :: (afterFetches s 1).traceEventsRev}) ∧
      b.ram = (memStore (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) a v).ram ∧
      b.writesRev = s.external.writesRev ∧ b.status = s.external.status ∧
      ∃ ops : List (Addr × UInt8), b.storesRev = ops ++ s.external.storesRev ∧
        ∀ x ∈ ops, (c6iMetalLayout.slotRange i).contains x.1 := by
  rw [UserAccess.writeStart h w seg off v .Normal_Alignment false false ty nt]
  let l := UserAccess.linearize (UserAccess.logical s seg off n) a
  have h1 : UserState.Hardware inst i (afterFetches s 1) := h.transfer rfl (Frame.refl _)
  have hu : UserAccess.User l := by
    refine ⟨?_,rfl⟩
    unfold Is_User_Mode_Access
    rw [show l.translation_cpl = 3 from h.cpl]
    rfl
  obtain ⟨ph,tr,span,wb,cov'⟩ := translated h1 win l hu .Memory_Write w rfl h.cpl mapped cov
  rw [request_run h hs w .Normal_Alignment .Memory_Write true
    (UserAccess.writeTail v false false ty nt) lin tr]
  have hw : UserAccess.Attempt inst (afterFetches s 1).external.ram i (afterFetches s 1) :=
    ⟨h1.machine,h1.root,Frame.refl _⟩
  have e := UserAccess.writeEnd hw backed span wb w v false false ty nt
  obtain ⟨uart,status,stores⟩ := (span.confined v).logs s.external
  refine ⟨_,e,store_ram cov' v s.external,uart,status,_,stores,fun x hx => ?_⟩
  exact span.confined v x (List.mem_reverse.mp hx)

end Kernel.Proofs.Direct.UserStepBus
