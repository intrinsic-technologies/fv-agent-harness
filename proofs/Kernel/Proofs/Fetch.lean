import Kernel.Proofs.BusLayout
import Kernel.Proofs.Canonical
import Kernel.Proofs.TableFrame
import X86Proofs.Step.DataAccess

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def kcs := mkBootSeg 8 0x00af9b000000ffff 0 true false true false

theorem kcs_mode {σ : Type} (s : X86.State σ) (hl : s.IA32_EFER.LMA = 1) :
    (Is_64Bit_Code_Segment kcs).run s = (.ok true,s) := by
  unfold Is_64Bit_Code_Segment
  change (Except.ok (s.IA32_EFER.LMA == (1 : BitVec 1) && true && true && true),s) = _
  rw [hl]; rfl

theorem kcs_flat : FlatCode64 kcs := by
  refine ⟨fun _ hl => kcs_mode _ hl,fun s off hl => ?_⟩
  unfold Compute_Linear_Address
  rw [specM_bind_run _ _ (kcs_mode s hl)]
  rfl

def LowMap (inst : Bindings) (m : Ram) (root : Addr) : Prop :=
  letI : Bindings := inst
  ∀ {t : BusCpu}, Walk.Machine inst t → t.CR3 = root → Frame BootPT.used m t.external.ram →
  ∀ {l : Address_Translation}, Walk.Supervisor l → ∀ access : Memory_Access_Type,
  0x100000 ≤ l.linear_address.toNat → l.linear_address.toNat < 2^30 →
  (Translate l access).run t = (.ok (Walk.wb l l.linear_address),t)

structure Core (inst : Bindings) (s : BusCpu) : Prop where
  machine : Walk.Machine inst s
  cs : FlatCode64 s.CS
  code : s.CS.is_code.isSome
  mode : s.CS.is_64bit_mode_data_segment.isSome
  rpl : Segment_Selector.RPL s.CS.selector = 0
  priv : s.CPL = 0
  debug : s.DR7 = 0x400
  seg : ∀ b : Bool, (if b = true then s.SS else s.DS).is_code.isSome ∧
    (if b = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome
  mapping : LowMap inst s.external.ram s.CR3
  stack : s.SS.is_stack = some true

structure EntryCore (inst : Bindings) (s : BusCpu) : Prop where
  machine : Walk.Machine inst s
  cs : s.CS = kcs
  priv : s.CPL = 0
  debug : s.DR7 = 0x400
  seg : ∀ b : Bool, (if b = true then s.SS else s.DS).is_code.isSome ∧
    (if b = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome
  mapping : LowMap inst s.external.ram s.CR3
  stack : s.SS.is_stack = some true

theorem EntryCore.flat {inst : Bindings} {s : BusCpu} (h : EntryCore inst s) : Core inst s :=
  ⟨h.machine,h.cs ▸ kcs_flat,by rw [h.cs]; rfl,by rw [h.cs]; rfl,
    by rw [h.cs]; rfl,h.priv,h.debug,h.seg,h.mapping,h.stack⟩

theorem Core.entry {inst : Bindings} {s : BusCpu} (h : Core inst s) (cs : s.CS = kcs) :
    EntryCore inst s :=
  ⟨h.machine,cs,h.priv,h.debug,h.seg,h.mapping,h.stack⟩

instance {inst : Bindings} {s : BusCpu} : Coe (EntryCore inst s) (Core inst s) where
  coe h := h.flat

variable [inst : Bindings] {s t : BusCpu}

theorem LowMap.boot {m : Ram} (h : BootPT.Ready m) : LowMap inst m 0x1a00000 :=
  fun ht hr hf => Walk.identity ht hr (h.keep hf)

theorem Core.transferUsed (h : Core inst s) (eq : fixedPart t = fixedPart s)
    (hf : Frame BootPT.used s.external.ram t.external.ram) : Core inst t := by
  have ss : t.SS = s.SS := congrArg (·.SS) eq
  have ds : t.DS = s.DS := congrArg (·.DS) eq
  have cr : t.CR3 = s.CR3 := congrArg (·.CR3) eq
  have cs : t.CS = s.CS := congrArg (·.CS) eq
  refine ⟨h.machine.transfer eq,cs ▸ h.cs,cs ▸ h.code,cs ▸ h.mode,cs ▸ h.rpl,
    Eq.trans (congrArg (·.CPL) eq) h.priv, Eq.trans (congrArg (·.DR7) eq) h.debug,?_,?_,
    ss ▸ h.stack⟩
  · rw [ss,ds]
    exact h.seg
  · exact fun hu hr hg => h.mapping hu (hr.trans cr) (hf.trans hg)

theorem Core.transfer (h : Core inst s) (eq : fixedPart t = fixedPart s)
    (hf : Frame BootPT.area s.external.ram t.external.ram) : Core inst t :=
  h.transferUsed eq (hf.mono fun _ hp => hp.area)

theorem Core.transfer_eq (h : Core inst s) (eq : fixedPart t = fixedPart s)
    (he : t.external = s.external) : Core inst t :=
  h.transfer eq (by rw [he]; exact Frame.refl _)

theorem Core.low (h : Core inst s) {l : Address_Translation} (hl : Walk.Supervisor l)
    (access : Memory_Access_Type) (lo : 0x100000 ≤ l.linear_address.toNat)
    (hi : l.linear_address.toNat < 2^30) :
    (Translate l access).run s = (.ok (Walk.wb l l.linear_address),s) :=
  h.mapping h.machine rfl (Frame.refl _) hl access lo hi

theorem EntryCore.transferUsed (h : EntryCore inst s) (eq : fixedPart t = fixedPart s)
    (hf : Frame BootPT.used s.external.ram t.external.ram) : EntryCore inst t := by
  have ss : t.SS = s.SS := congrArg (·.SS) eq
  have ds : t.DS = s.DS := congrArg (·.DS) eq
  have cr : t.CR3 = s.CR3 := congrArg (·.CR3) eq
  refine ⟨h.machine.transfer eq, Eq.trans (congrArg (·.CS) eq) h.cs,
    Eq.trans (congrArg (·.CPL) eq) h.priv, Eq.trans (congrArg (·.DR7) eq) h.debug,?_,?_,
    ss ▸ h.stack⟩
  · rw [ss,ds]
    exact h.seg
  · exact fun hu hr hg => h.mapping hu (hr.trans cr) (hf.trans hg)

theorem EntryCore.transfer (h : EntryCore inst s) (eq : fixedPart t = fixedPart s)
    (hf : Frame BootPT.area s.external.ram t.external.ram) : EntryCore inst t :=
  h.transferUsed eq (hf.mono fun _ hp => hp.area)

theorem EntryCore.transfer_eq (h : EntryCore inst s) (eq : fixedPart t = fixedPart s)
    (he : t.external = s.external) : EntryCore inst t :=
  h.transfer eq (by rw [he]; exact Frame.refl _)

theorem Core.fetch (s : BusCpu) (k : Nat) (ip : Addr) (byte : UInt8)
    (h : Core inst s) (hi : ip.toNat < 2^30)
    (hm : 0x100000 ≤ ip.toNat ∧ peek s.external.ram ip = some byte) :
    ∃ logical linear physical,
      (Create_Logical_Address (nullDataSegment s.CS) ip 8).run (afterFetches s k) =
        (.ok logical, afterFetches s (k + 1)) ∧
      (Translate_Logical_To_Linear logical .Normal_Alignment s.CS true).run
          (afterFetches s (k + 1)) = (.ok linear, afterFetches s (k + 1)) ∧
      (Translate_Linear_To_Physical linear .Memory_Execute).run (afterFetches s (k + 1)) =
        (.ok physical, afterFetches s (k + 1)) ∧
      (Physical_Mem_Fetch physical).run (afterFetches s (k + 1)) =
        (.ok byte.toBitVec, afterFetches s (k + 1)) := by
  let u := afterFetches s k
  let v : BusCpu := {u with oracle := oracleSkip u.oracle 464}
  have hv : v = afterFetches s (k + 1) := by
    simp only [v,u,afterFetches,oracleSkip_oracleSkip,Nat.mul_succ]
  have hc : Core inst v := h.transfer_eq rfl rfl
  rw [← hv]
  let logical : Address_Translation :=
    { (logicalAddressFromOracle u.oracle (nullDataSegment s.CS) u.CPL ip).1 with
      num_bytes := ((8 / 8 : Nat) : Int) }
  let linear : Address_Translation :=
    {logical with linear_address := ip, is_implicit_supervisor_mode_access := false}
  have ha := createLogicalAddress_run u (nullDataSegment s.CS) ip 8 (by decide)
  have hs := SegAccess.nullData s.CS h.code h.mode ip
  obtain ⟨b,hb⟩ := hs.null
  have hl : (Translate_Logical_To_Linear logical .Normal_Alignment s.CS true).run v =
      (.ok linear,v) :=
    translateLogicalToLinear_run_of_checks v logical ip h.cs hc.machine.lma
      (hs.linear v s.CS h.cs hc.machine.lma) hs.system hs.code b hb
      hc.machine.align hc.machine.lass (hc.machine.canonical_low ip 1 (by decide) (by omega) true)
      .Normal_Alignment (by show (0 : Int) < ((8 / 8 : Nat) : Int); decide)
      (AlignmentOk.normal _ _)
  have hs : Walk.Supervisor linear := Walk.Supervisor.of_cpl h.priv rfl
  have ht := hc.low hs .Memory_Execute hm.1 hi
  have hp := Walk.single hc.machine.cr0
    (show 0 < linear.num_bytes by change (0 : Int) < 1; decide)
    (by
      change (ip.toNat : Int) % 4096 + 1 ≤ 4096
      have := Int.emod_lt (ip.toNat : Int) (by decide : (4096 : Int) ≠ 0)
      omega) ht
  have haddr : ip ≠ statusPort := by
    intro eq; rw [eq] at hi
    exact absurd hi (by decide)
  have hread : PhysicalMemory.read v.external ip = some byte :=
    (bus_byte _ _ haddr).trans hm.2
  exact ⟨logical,linear,_,ha,hl,hp,Walk.fetch v (hc.machine.env.smrr v)
    (singleTranslation linear (Walk.wb linear ip)) hread⟩

instance : MemoryModel Uart.Bus where
  toMemoryLayout := inferInstance
  ModelReady := Core inst
  FetchReady := Core inst
  modelReady_of_fixedPart h eq he := h.transfer_eq eq he
  modelReady_fetchReady h := h.transfer_eq rfl rfl
  fetchReady_afterFetches h _ := h.transfer_eq rfl rfl
  fetchReady_cs h := h.cs
  fetchReady_lma h := h.machine.lma
  fetchReady_cr0 h := (Walk.supported h.machine.cr0).toProtectedModePaging
  fetchSegment _ := ⟨_,rfl⟩
  fetchByte s k ip byte h hi hm seg hs := by
    have he : seg = nullDataSegment s.CS := (Except.ok.inj hs).symm
    subst seg
    exact Core.fetch s k ip byte h hi hm

end Kernel.Proofs.Direct
