import Kernel.Proofs.WriteAluAccessSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open scoped X86.Machine.Hardware

theorem logicalReadModify [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16}
    {s : BusCpu} {seg : Segment} {a : Addr} {n : Nat}
    (h : UserState.Hardware inst i s) (win : Window live i s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i)
    (hs : UserAccess.SegmentOK seg a a) (w : UserAccess.Width n)
    (lin : UserAccess.linearResult (UserAccess.logical s seg a n) a .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical s seg a n) a))
    {A : AddressSpace}
    (mapped : ∀ j < n/8, IsMapped live (a.toNat + j))
    (cov : ∀ j < n/8, A.vaToPa (a + BitVec.ofNat 64 j) = some (slotByte i (a.toNat + j))) :
    (Logical_Mem_Read seg a n .Memory_Read_Modify_Write .Normal_Alignment false).run s =
      (.ok (memLoad (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) a n),
        dataAccess s "load") := by
  rw [UserAccess.readStart (kind := .Memory_Read_Modify_Write) (lock := false)
    h w seg a .Normal_Alignment (.inr rfl) (fun _ => rfl)]
  let l := UserAccess.linearize (UserAccess.logical s seg a n) a
  have h1 : UserState.Hardware inst i (afterFetches s 1) := h.transfer rfl (Frame.refl _)
  have hu : UserAccess.User l := by
    refine ⟨?_,rfl⟩
    unfold Is_User_Mode_Access
    rw [show l.translation_cpl = 3 from h.cpl]
    rfl
  obtain ⟨ph,tr,span,_,cov'⟩ :=
    translated h1 win l hu .Memory_Read_Modify_Write w rfl h.cpl mapped cov
  rw [request_run h hs w .Normal_Alignment .Memory_Read_Modify_Write false
    (UserAccess.readTail n false) lin tr]
  exact UserStepBus.read h1 span cov' w.bounds.2.2 backed

theorem writeAluAccess : WriteAluAccess := by
  intro inst live i s A base len lin n op oracleUsed
  letI := userFetchModel live i
  intro w ready backed sc sm ss mapped cov next t run mem out
  have fixed : fixedPart t = fixedPart s := by
    simp only [t,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t := model.hw.transfer fixed (Frame.refl _)
  have hi : lin.toNat + n/8 ≤ 2^47 := by
    have h0 : lin.toNat + 0 < 2^32 + 2^26 := (mapped 0 w.bounds.1).2.1
    have := w.bounds.2.1
    omega
  let seg := nullDataSegment base
  have hs : UserAccess.SegmentOK seg lin lin := UserAccess.nullSegment base sc sm ss lin
  have lr (v : BusCpu) : UserAccess.linearResult (UserAccess.logical v seg lin n) lin
      .Normal_Alignment = .ok (UserAccess.linearize (UserAccess.logical v seg lin n) lin) :=
    linear_normal _ _ (k := n/8) rfl (endpoints_low hi w.bounds.1)
  have rd := logicalReadModify (A := A) ht model.window backed hs w (lr t) mapped cov
  let z := writeFlagsOutputs (dataAccess t "load") out.2 oracleUsed next
  have hz : UserState.Hardware inst i z :=
    ht.transfer (fixedPart_writeFlagsOutputs_load t out.2 oracleUsed next) (Frame.refl _)
  obtain ⟨bus,wr,ram,uart,status,ops,stores,inSlot⟩ := logicalWrite (A := A) hz model.window
    backed hs w (lr z) mapped cov out.1 .Memory_Type_Unknown false
  have step := run (memLoad mem lin n) _ rd wr ready.ready.repeatClear rfl rfl
  refine ⟨_,step,?_,quiet_of_fixedPart ready.ready ?_,?_,rfl,rfl,rfl,rfl,
    ram,uart,status,ops,stores,inSlot⟩
  · simp only [finishStep,z,writeFlagsOutputs,dataAccess,setFlags,fixedPart,afterFetches,
      clearStatusFlags_store,t,beforeFetch,resetStepFields]
  · simp only [finishStep,z,writeFlagsOutputs,dataAccess,setFlags,fixedPart,afterFetches,
      clearStatusFlags_store,t,beforeFetch,resetStepFields]
  · simp [finishStep,z,writeFlagsOutputs,dataAccess,setFlags,next,t,afterFetches,beforeFetch,
      resetStepFields,ready.ready.repeatClear,ready.ready.msr]

end Kernel.Proofs.Direct.UserStepBus
