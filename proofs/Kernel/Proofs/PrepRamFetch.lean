import Kernel.Proofs.PrepRamTranslate
import Kernel.Proofs.Fetch
import Kernel.Proofs.BootTablesLong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepRam
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

structure Core (inst : Bindings) (s : RamState) : Prop where
  machine : Machine inst s
  cs : s.CS = kcs
  priv : s.CPL = 0
  debug : s.DR7 = 0x400
  seg : ∀ b : Bool, (if b = true then s.SS else s.DS).is_code.isSome ∧
    (if b = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome
  stack : s.SS.is_stack = some true
  root : s.CR3 = 0x1a00000
  tables : BootPT.Ready s.external

variable [inst : Bindings] {s t : RamState}

omit inst in
theorem Core.longEntry {e : PlatformEnv} {l : GrubBoot.Loader}
    (he : EnvValid c6iMetalLayout e) (entry : GrubBoot.LongEntry pin l e s)
    (hw : GrubBoot.Hardware) (p : GrubBoot.Pci) (k : Nat) :
    Core (GrubBoot.bindings e hw p k) s := by
  have ready := BootPT.for_long entry
  obtain ⟨_,_,_,_,_,_,eq⟩ := entry
  rw [eq] at ready ⊢
  refine ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨e,he,rfl,rfl⟩,rfl,rfl,rfl,rfl,?_⟩,
    rfl,rfl,rfl,?_,rfl,rfl,ready⟩
  · change (0x1a00000 : Addr).toNat < 2^38
    decide
  · intro b
    cases b <;> exact ⟨rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Core.flagsRepeat (h : Core inst s) (flags : Addr) (rep : Bool) :
    Core inst {s with RFLAGS := flags, Repeat_String_Operation := rep} :=
  ⟨⟨⟨h.machine.cr0,h.machine.pat,h.machine.deft,h.machine.fixed,h.machine.base,h.machine.mask⟩,
      h.machine.env,h.machine.cr4,h.machine.nxe,h.machine.lme,h.machine.lma,h.machine.cr3⟩,
    h.cs,h.priv,h.debug,h.seg,h.stack,h.root,h.tables⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Core.of_flagsRepeat {flags : Addr} {rep : Bool}
    (h : Core inst {s with RFLAGS := flags, Repeat_String_Operation := rep}) :
    Core inst s :=
  h.flagsRepeat s.RFLAGS s.Repeat_String_Operation

omit [Kernel.Proofs.NetworkConfig] in
theorem Core.transferUsed (h : Core inst s) (eq : fixedPart t = fixedPart s)
    (hf : Frame BootPT.used s.external t.external) : Core inst t := by
  have ss : t.SS = s.SS := congrArg (·.SS) eq
  have ds : t.DS = s.DS := congrArg (·.DS) eq
  have cr : t.CR3 = s.CR3 := congrArg (·.CR3) eq
  refine ⟨h.machine.transfer eq, Eq.trans (congrArg (·.CS) eq) h.cs,
    Eq.trans (congrArg (·.CPL) eq) h.priv, Eq.trans (congrArg (·.DR7) eq) h.debug,?_,
    ss ▸ h.stack,cr.trans h.root,h.tables.keep hf⟩
  · rw [ss,ds]
    exact h.seg

omit [Kernel.Proofs.NetworkConfig] in
theorem Core.transfer (h : Core inst s) (eq : fixedPart t = fixedPart s)
    (hf : Frame BootPT.area s.external t.external) : Core inst t :=
  h.transferUsed eq (hf.mono fun _ hp => hp.area)

omit [Kernel.Proofs.NetworkConfig] in
theorem Core.transfer_eq (h : Core inst s) (eq : fixedPart t = fixedPart s)
    (he : t.external = s.external) : Core inst t :=
  h.transfer eq (by rw [he]; exact Frame.refl _)

omit [Kernel.Proofs.NetworkConfig] in
theorem Core.low (h : Core inst s) {l : Address_Translation} (hl : Walk.Supervisor l)
    (access : Memory_Access_Type) (lo : 0x100000 ≤ l.linear_address.toNat)
    (hi : l.linear_address.toNat < 2^30) :
    (Translate l access).run s = (.ok (Walk.wb l l.linear_address),s) :=
  identity h.machine h.root h.tables hl access (by omega) (.inr lo) hi

omit [Kernel.Proofs.NetworkConfig] in
theorem Core.fetch (s : RamState) (k : Nat) (ip : Addr) (byte : UInt8)
    (h : Core inst s) (hi : ip.toNat < 2^30)
    (hm : 0x100000 ≤ ip.toNat ∧ peek s.external ip = some byte) :
    ∃ logical linear physical,
      (Create_Logical_Address (nullDataSegment kcs) ip 8).run (afterFetches s k) =
        (.ok logical, afterFetches s (k + 1)) ∧
      (Translate_Logical_To_Linear logical .Normal_Alignment kcs true).run
          (afterFetches s (k + 1)) = (.ok linear, afterFetches s (k + 1)) ∧
      (Translate_Linear_To_Physical linear .Memory_Execute).run (afterFetches s (k + 1)) =
        (.ok physical, afterFetches s (k + 1)) ∧
      (Physical_Mem_Fetch physical).run (afterFetches s (k + 1)) =
        (.ok byte.toBitVec, afterFetches s (k + 1)) := by
  let u := afterFetches s k
  let v : RamState := {u with oracle := oracleSkip u.oracle 464}
  have hv : v = afterFetches s (k + 1) := by
    simp only [v,u,afterFetches,oracleSkip_oracleSkip,Nat.mul_succ]
  have hc : Core inst v := h.transfer_eq rfl rfl
  rw [← hv]
  let logical : Address_Translation :=
    { (logicalAddressFromOracle u.oracle (nullDataSegment kcs) u.CPL ip).1 with
      num_bytes := ((8 / 8 : Nat) : Int) }
  let linear : Address_Translation :=
    {logical with linear_address := ip, is_implicit_supervisor_mode_access := false}
  have ha := createLogicalAddress_run u (nullDataSegment kcs) ip 8 (by decide)
  have hs := SegAccess.nullData kcs rfl rfl ip
  obtain ⟨b,hb⟩ := hs.null
  have hl : (Translate_Logical_To_Linear logical .Normal_Alignment kcs true).run v =
      (.ok linear,v) :=
    translateLogicalToLinear_run_of_checks v logical ip kcs_flat hc.machine.lma
      (hs.linear v kcs kcs_flat hc.machine.lma) hs.system hs.code b hb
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
  exact ⟨logical,linear,_,ha,hl,hp,Walk.fetch v (hc.machine.env.smrr v)
    (singleTranslation linear (Walk.wb linear ip)) hm.2⟩

scoped instance (priority := high) ramLayout : MemoryLayout Ram where
  limit := 2^30
  limit_le := by decide
  limit_room := by decide
  CodeByte m a b := 0x100000 ≤ a.toNat ∧ peek m a = some b
  write_present := MemoryLayout.write_present
  Cell := Addr
  cellByte m c := peek m c
  Touches _ addresses c := addresses c
  Grows m n := ∀ p, (peek m p).isSome → (peek n p).isSome
  grows_refl _ _ h := h
  grows_trans h g p x := g p (h p x)
  touches_of_grows _ _ _ h := h
  touches_mono h ht := h _ ht
  grows_write := MemoryLayout.grows_write (σ := Ram)
  cellByte_write m a b p h := by
    rw [peek_write,ite_eq_right (Ne.symm h)]
  touches_empty h := h
  codeByte_of_cells _ h hb := ⟨hb.1,(h _ rfl).trans hb.2⟩

omit [Kernel.Proofs.NetworkConfig] in
omit inst in
@[simp] theorem limit : memoryLimit Ram = 2^30 := rfl

scoped instance (priority := high) ramMemoryModel : MemoryModel Ram where
  toMemoryLayout := inferInstance
  ModelReady := Core inst
  FetchReady := Core inst
  modelReady_of_fixedPart h eq he := h.transfer_eq eq he
  modelReady_fetchReady h := h.transfer_eq rfl rfl
  fetchReady_afterFetches h _ := h.transfer_eq rfl rfl
  fetchReady_cs h := h.cs ▸ kcs_flat
  fetchReady_lma h := h.machine.lma
  fetchReady_cr0 h := (Walk.supported h.machine.cr0).toProtectedModePaging
  fetchSegment h := ⟨nullDataSegment kcs, by rw [h.cs]; rfl⟩
  fetchByte s k ip byte h hi hm seg hs := by
    rw [h.cs] at hs ⊢
    have he : seg = nullDataSegment kcs := (Except.ok.inj hs).symm
    subst seg
    exact Core.fetch s k ip byte h hi hm

end Kernel.Proofs.Direct.PrepRam
