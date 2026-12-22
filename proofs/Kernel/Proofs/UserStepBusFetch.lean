import Kernel.Proofs.UserStepBusTranslate
import Kernel.Proofs.UserAccessMappedByte

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Elf
open JobChannel.Startup.Window (IsMapped startVA)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

@[instance_reducible] def userLayout (live : JobChannel.Startup.Window.Present) (i : Fin 16) : MemoryLayout Uart.Bus where
  limit := 2^64 - 2^32
  limit_le := by decide
  limit_room := by decide
  CodeByte m va b := IsMapped live va.toNat ∧ peek m.ram (slotByte i va.toNat) = some b
  write_present m a p b h := by
    rw [bus_present] at h ⊢
    exact bus_grows m a b p h
  Cell := Addr
  cellByte m c := peek m.ram c
  Touches _ P c := P c ∨ ∃ va, P va ∧ IsMapped live va.toNat ∧ slotByte i va.toNat = c
  Grows m n := ∀ p, (peek m.ram p).isSome → (peek n.ram p).isSome
  grows_refl _ _ h := h
  grows_trans h g p x := g p (h p x)
  touches_of_grows _ _ _ h := h
  touches_mono h := Or.imp (fun hp => h _ hp) (fun ⟨va,hv,hm⟩ => ⟨va,h _ hv,hm⟩)
  grows_write := bus_grows
  cellByte_write m a b p h := by
    rw [(bus_put m a b).1,peek_write,ite_eq_right (Ne.symm fun e => h (.inl e))]
  touches_empty h := h.elim id fun ⟨_,f,_⟩ => f
  codeByte_of_cells _ h hb := ⟨hb.1,(h _ (.inr ⟨_,rfl,hb.1,rfl⟩)).trans hb.2⟩

structure Ready (inst : Bindings) (live : JobChannel.Startup.Window.Present) (i : Fin 16) (s : BusCpu) : Prop where
  hw : UserState.Hardware inst i s
  code : UserInstr.CodeOK s s
  window : Window live i s.external.ram

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16} {s t : BusCpu}

theorem Ready.transfer_eq {inst : Bindings} (h : Ready inst live i s) (f : fixedPart t = fixedPart s)
    (e : t.external = s.external) : Ready inst live i t := by
  have cs : t.CS = s.CS := congrArg (·.CS) f
  have frame : Frame (UserState.Reads i) s.external.ram t.external.ram := by
    rw [e]
    exact Frame.refl _
  refine ⟨h.hw.transfer f frame,⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · rw [cs]; exact h.code.flat
  · rw [cs]; exact h.code.stack
  · rw [cs]; exact h.code.code
  · rw [cs]; exact h.code.data
  · rw [e]; exact h.window

private theorem byteEndpoints {m : Ram} {ip p : Addr} {w : Bool}
    (hit : userByteAddress m i ip.toNat w p) : UserAccess.endpoints ip 1 = true := by
  have low : ip.toNat < 2^47 := by
    unfold userByteAddress at hit
    split at hit
    · have hi := hit.2.2.1
      unfold USER_VA_BASE userWindowSize at hi
      omega
    · have hi := hit.2.1.2
      have cap : hugeBytes i ≤ 32 * 2^30 := Nat.min_le_left _ _
      unfold hugeVaBase at hi
      omega
    · contradiction
  have c : UserAccess.canonical48 ip = true := Except.ok.inj
    ((UserAccess.position ip).symm.trans ((RunNmi.canonical48 _).mpr (.inl low)))
  unfold UserAccess.endpoints
  rw [BitVec.add_sub_cancel,c]
  rfl

private theorem fetchLinear [inst : Bindings] {u : BusCpu} {ip : Addr} (hw : Walk.Machine inst u)
    (flat : FlatCode64 u.CS) (l : Address_Translation)
    (seg : UserAccess.SegmentOK l.segment l.offset ip) (one : l.num_bytes = 1)
    (ep : UserAccess.endpoints ip 1 = true) :
    (Translate_Logical_To_Linear l .Normal_Alignment u.CS true).run u =
      (.ok (UserAccess.linearize l ip),u) := by
  rw [UserAccess.linear hw flat l ip seg (by omega)]
  unfold UserAccess.linearResult
  rw [one,show (1 : Int).toNat = 1 from rfl,ep]
  rfl

@[instance_reducible] def userFetchModel [inst : Bindings] (live : JobChannel.Startup.Window.Present) (i : Fin 16) :
    MemoryModel Uart.Bus where
  toMemoryLayout := userLayout live i
  ModelReady := Ready inst live i
  FetchReady := Ready inst live i
  modelReady_of_fixedPart h f e := h.transfer_eq f e
  modelReady_fetchReady h := h.transfer_eq rfl rfl
  fetchReady_afterFetches h _ := h.transfer_eq rfl rfl
  fetchReady_cs h := h.hw.flat
  fetchReady_lma h := h.hw.machine.lma
  fetchReady_cr0 h := (Walk.supported h.hw.machine.cr0).toProtectedModePaging
  fetchSegment _ := ⟨_,rfl⟩
  fetchByte s k ip byte h _ hm seg hs := by
    have he : seg = nullDataSegment s.CS := (Except.ok.inj hs).symm
    subst seg
    obtain ⟨_,hit⟩ := h.window _ hm.1
    let l := (logicalAddressFromOracle (afterFetches s k).oracle (nullDataSegment s.CS) s.CPL ip).1
    let a := UserAccess.linearize l ip
    have h' : UserState.Hardware inst i (afterFetches s (k+1)) :=
      h.hw.transfer rfl (Frame.refl _)
    have pos : 0 < a.num_bytes := by change (0 : Int) < 1; decide
    have hu : UserAccess.User a := by
      refine ⟨?_,rfl⟩
      unfold Is_User_Mode_Access
      rw [show a.translation_cpl = 3 from h.hw.cpl]
      rfl
    have fits : (a.linear_address.toNat : Int) % 4096 + a.num_bytes ≤ 4096 := by
      change (ip.toNat : Int) % 4096 + 1 ≤ 4096
      omega
    have run := single h' h.window hu .Memory_Execute pos fits hm.1
    have rp : UserState.Reads i (slotByte i ip.toNat) := .inl (userByteAddress_in_slot hit)
    have read : PhysicalMemory.read (afterFetches s (k+1)).external (slotByte i ip.toNat) =
        some byte :=
      (bus_byte _ _ rp.off_uart).trans hm.2
    refine ⟨l,a,_,?_,?_,run,
      Walk.fetch _ (h'.machine.env.smrr _) (singleTranslation a
        (UserAccess.userWB a (slotByte i ip.toNat))) read⟩
    · have next : {afterFetches s k with oracle := oracleSkip (afterFetches s k).oracle 464} =
          afterFetches s (k+1) := by
        simp only [afterFetches,oracleSkip_oracleSkip,Nat.mul_succ]
      rw [← next]
      exact createLogicalAddress_run _ _ _ 8 (by decide)
    · have seg : UserAccess.SegmentOK l.segment l.offset ip :=
        UserAccess.nullSegment s.CS h.code.code h.code.data (by rw [h.code.stack]; rfl) ip
      exact fetchLinear h'.machine h.hw.flat l seg rfl (byteEndpoints hit)

end Kernel.Proofs.Direct.UserStepBus
