import Kernel.Proofs.BusCallStore

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

section Decode
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
theorem call_m_form_of_call [Bindings] {asz : Int}
    (s t u : X86.State σ) (ip : Addr)
    (ctx : Instruction_Context) (mod : BitVec 2) (rm : BitVec 3)
    (hmode64 : ctx.is_mode64 = true) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : Addr) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s =
      (.ok (off,seg,next,isRip,baseUsesRsp),t))
    (hrip : Handle_RIP_Relative_Address asz isRip off next = .ok addr)
    (v : Addr)
    (hread : (Logical_Mem_Read seg addr 64 .Memory_Read .Normal_Alignment false).run t =
      (.ok v,dataAccess t "load"))
    (run : ∀ c : Instruction_Context, (X86.Instructions.Operations.CALL_NEAR 64 c v
      false true c.no_track_prefix).run (withNextIP (dataAccess t "load") next) = (.ok (),u)) :
    (X86.Instructions.CALL_NEAR_MEMv ip ctx mod rm).run s = (.ok (),u) := by
  have hcontext :
      ({ ctx with is_mode64 := true, address_size := asz, lock_prefix_present := false } :
        Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext] at hea
  rw [← hcontext]
  unfold X86.Instructions.CALL_NEAR_MEMv
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [Logical_Mem_Read => hread, X86.Instructions.Operations.CALL_NEAR => run _]

theorem call_m64_step_of_call [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid)
    (hctx : AddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hcode : BytesAt s s.RIP (pre ++ 0xFF :: am.modrm 2 :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ memoryLimit σ)
    (v : Addr) (u : X86.State σ)
    (hread : (Logical_Mem_Read (nullDataSegment (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (pre.length + 2 + am.tail.length)) 64 .Memory_Read .Normal_Alignment
        false).run (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1)) =
      (.ok v,dataAccess (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1))
        "load"))
    (run : ∀ c : Instruction_Context, (X86.Instructions.Operations.CALL_NEAR 64 c v
      false true c.no_track_prefix).run
        (callFrom true (afterFetches (beforeFetch s) (pre.length + 2 + am.tail.length + 1))
          (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))) = (.ok (),u))
    (hrep : u.Repeat_String_Operation = false) (hcs : u.CS = s.CS)
    (hlma : u.IA32_EFER.LMA = s.IA32_EFER.LMA) :
    X86.Machine.step s translation events = some (.next (finishStep u)) := by
  let L := pre.length + 2 + am.tail.length
  have hlen' : (pre ++ 0xFF :: am.modrm 2 :: am.tail).length = L := by simp [L]; omega
  have hlow' : s.RIP.toNat + (pre ++ 0xFF :: am.modrm 2 :: am.tail).length ≤ memoryLimit σ := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hdecode := decodeLegacy0_run_of_FF_call_memory s h _ pre.length (am.modrm 2)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (AddrMode.modrmReg_modrm _ _) hcode hlow'
    (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) (by omega) _ hrex2
  simp only [AddrMode.modrmMod_modrm,AddrMode.modrmRm_modrm] at hdecode
  have hea := stackMem_ea s h pre 0xFF 2 am hv _ hctx.toSeg hcode hlow' (by omega)
  rw [show pre.length + 3 + am.tail.length = L + 1 by omega,effSegment_of_not hctx.seg] at hea
  let t := afterFetches (beforeFetch s) (L + 1)
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 L))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  rw [call_m_form_of_call _ t u _ _ _ _ hctx.mode64 haddr hlock _ _ _ _ _ hea hrip v hread run]
    at hdecode
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact hrep
  exact step_scan_legacy0 s _ h pre 0xFF _ hpre (legacyOpcode_of_check _ ⟨by decide,by decide⟩)
    (by omega) hcode hlow' hdecode (hmode.of_cs_lma_eq hcs hlma)

end Decode

irq_rule Kernel.Proofs.Direct.UserStepBus.call_m64_step_of_call

variable [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem call_m64_prefix (s : BusCpu) (A : AddressSpace) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (am : AddrMode) (hv : am.Valid)
    (hctx : AddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am) :
    CallM64 live i s A pre am := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro sc sm ss ptr pcov ready backed stack cs hc low mapped cov
  let len := pre.length + 2 + am.tail.length
  let lin := am.addrAt s len
  let seg := if am.isStack = true then s.SS else s.DS
  have hlow : s.RIP.toNat + len ≤ memoryLimit Uart.Bus := by
    have h5 := am.tail_length_le
    have bound := hc.below
      (by simp only [encodeCallM64,List.length_append,List.length_cons]; omega)
      (by simp only [encodeCallM64,List.length_append,List.length_cons]; omega)
    simp only [encodeCallM64,List.length_append,List.length_cons] at bound
    unfold len
    omega
  let t := afterFetches (beforeFetch s) (len + 1)
  have fixed : fixedPart t = fixedPart s := by
    simp only [t,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t := model.hw.transfer fixed (Frame.refl _)
  have hi : lin.toNat + 8 ≤ 2^47 := by
    have h7 : lin.toNat + 7 < 2^32 + 2^26 := (ptr 7 (by decide)).2.1
    omega
  have hs : UserAccess.SegmentOK (nullDataSegment seg) lin lin :=
    UserAccess.nullSegment _ sc sm ss lin
  have w : UserAccess.Width 64 := .inr (.inr (.inr (.inl rfl)))
  have lr : UserAccess.linearResult (UserAccess.logical t (nullDataSegment seg) lin 64)
      lin .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical t (nullDataSegment seg) lin 64) lin) :=
    linear_normal _ _ (k := 8) rfl (endpoints_low hi (by decide))
  have read := logicalReadAny (A := A) ht model.window backed hs w .Normal_Alignment lr ptr pcov
  refine callStore (live := live) (i := i) s A true len _ ready backed stack cs low mapped cov ?_
  intro u hw called hrep hcs hlma
  exact IRQ.Library.Kernel.Proofs.Direct.UserStepBus.call_m64_step_of_call s ready
    pre hpre hlen haddr hrex2 hlock am hv hctx hc.bytesAt hlow _ u read
    (fun c => called.indirect hw.machine hw.cpl c c.no_track_prefix) hrep hcs hlma

theorem call_m64 (s : BusCpu) (A : AddressSpace) (am : AddrMode)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    CallM64 live i s A [] am :=
  call_m64_prefix s A [] (by simp) (by simp) rfl rfl rfl am hv (AddrContext.legacy _ am hx hb)

theorem call_m64_rex (s : BusCpu) (A : AddressSpace) (rex : UInt8)
    (hr : RexPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    CallM64 live i s A [rex] am :=
  call_m64_prefix s A [rex] (by simpa using hr.scanPrefix) (by simp)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) am hv
    (by rw [scanContext_rex _ _ hr]; exact AddrContext.rex _ _ am hx hb)

end Kernel.Proofs.Direct.UserStepBus
