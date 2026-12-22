import Kernel.Proofs.Masked
import Kernel.Proofs.SlotSupervisor

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

structure Rooted (m : Ram) (cr : Addr) : Prop where
  boot : BootPT.Ready m
  path : cr = c6iMetalLayout.kernelPml4 ∨
    ∃ i, cr = c6iMetalLayout.slotPml4 i ∧ SlotSupervisor.Branch m i

theorem Rooted.frame {m n : Ram} {cr : Addr} (r : Rooted m cr) (hf : Frame BootPT.area m n) :
    Rooted n cr := by
  refine ⟨r.boot.frame hf,?_⟩
  rcases r.path with h|⟨i,h,branch⟩
  · exact .inl h
  · exact .inr ⟨i,h,branch.frame hf⟩

structure SlotCore (inst : Bindings) (s : BusCpu) : Prop where
  machine : Walk.Machine inst s
  cs : FlatCode64 s.CS
  code : s.CS.is_code.isSome
  mode : s.CS.is_64bit_mode_data_segment.isSome
  rpl : Segment_Selector.RPL s.CS.selector = 0
  priv : s.CPL = 0
  debug : s.DR7 = 0x400
  seg : ∀ b : Bool, (if b = true then s.SS else s.DS).is_code.isSome ∧
    (if b = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome
  mapping : Rooted s.external.ram s.CR3
  stack : s.SS.is_stack = some true

variable [inst : Bindings] {s t : BusCpu}

theorem SlotCore.transfer (h : SlotCore inst s) (eq : fixedPart t = fixedPart s)
    (hf : Frame BootPT.area s.external.ram t.external.ram) : SlotCore inst t := by
  have ss : t.SS = s.SS := congrArg (·.SS) eq
  have ds : t.DS = s.DS := congrArg (·.DS) eq
  have cs : t.CS = s.CS := congrArg (·.CS) eq
  have cr : t.CR3 = s.CR3 := congrArg (·.CR3) eq
  refine ⟨h.machine.transfer eq,cs ▸ h.cs,cs ▸ h.code,cs ▸ h.mode,cs ▸ h.rpl,
    Eq.trans (congrArg (·.CPL) eq) h.priv, Eq.trans (congrArg (·.DR7) eq) h.debug,?_,
    cr ▸ h.mapping.frame hf,ss ▸ h.stack⟩
  rw [ss,ds]
  exact h.seg

theorem SlotCore.transfer_eq (h : SlotCore inst s) (eq : fixedPart t = fixedPart s)
    (he : t.external = s.external) : SlotCore inst t :=
  h.transfer eq (by rw [he]; exact Frame.refl _)

theorem SlotCore.low (h : SlotCore inst s) {l : Address_Translation} (hl : Walk.Supervisor l)
    (access : Memory_Access_Type) (lo : 0x100000 ≤ l.linear_address.toNat)
    (hi : l.linear_address.toNat < 2^30) :
    (Translate l access).run s = (.ok (Walk.wb l l.linear_address),s) := by
  rcases h.mapping.path with hr|⟨i,hr,branch⟩
  · exact Walk.identity h.machine hr h.mapping.boot hl access lo hi
  · exact SlotSupervisor.identity h.machine hr h.mapping.boot branch hl access lo hi

theorem SlotCore.fetch (s : BusCpu) (k : Nat) (ip : Addr) (byte : UInt8)
    (h : SlotCore inst s) (hi : ip.toNat < 2^30)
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
  have hc : SlotCore inst v := h.transfer_eq rfl rfl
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

theorem SlotCore.low_access (h : SlotCore inst s)
    (l : Address_Translation) (access : Memory_Access_Type) (count : Nat)
    (hn : l.num_bytes = count) (hp : 0 < count)
    (ns : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = s.CPL)
    (lo : 0x100000 ≤ l.linear_address.toNat) (hi : l.linear_address.toNat + count ≤ 2^30) :
    ∃ p, (Translate_Linear_To_Physical.interpreted l access).run s = (.ok p,s) ∧
      IdentityAccess p l.linear_address count := by
  have hc := cpl.trans h.priv
  have hid := identityAccess_dataPhysical l count hn (by rw [hc]; decide)
  have hs : Walk.Supervisor l := Walk.Supervisor.of_cpl hc ns
  have pos : 0 < l.num_bytes := by omega
  unfold dataPhysical at hid
  split at hid
  · rename_i cross
    have hb : (secondPageAccess l).linear_address.toNat =
        l.linear_address.toNat + (4096 - l.linear_address.toNat % 4096) := by
      change (BitVec.add l.linear_address (BitVec.ofInt 64 (pageHeadBytes l.linear_address))).toNat = _
      rw [pageHeadBytes_eq, BitVec.ofInt_natCast]
      exact addr_sum l.linear_address (4096 - l.linear_address.toNat % 4096) (by omega)
    have first : Walk.Supervisor (firstPageAccess l) := Walk.Supervisor.of_cpl hc ns
    have second : Walk.Supervisor (secondPageAccess l) := Walk.Supervisor.of_cpl hc ns
    have ha := h.low first access lo
      (show l.linear_address.toNat < 2^30 by omega)
    have hd := h.low second access (by omega) (by omega)
    refine ⟨_, Walk.cross h.machine.cr0 pos cross ha hd, ?_⟩
    exact ⟨hid.cpl, hid.split, hid.byte, hid.writeBack⟩
  · have ht := h.low hs access lo (by omega)
    refine ⟨_, Walk.single h.machine.cr0 pos (by omega) ht, ?_⟩
    exact ⟨hid.cpl, hid.split, hid.byte, hid.writeBack⟩

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.Schedule.SlotMem
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

scoped instance (priority := high) memory [inst : Bindings] : MemoryModel Uart.Bus where
  toMemoryLayout := inferInstance
  ModelReady := SlotCore inst
  FetchReady := SlotCore inst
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
    exact SlotCore.fetch s k ip byte h hi hm

scoped instance (priority := high) dataModel [inst : Bindings] : DataModel Uart.Bus where
  DataReady := SlotCore inst
  Accessible _ m lin len := 0x100000 ≤ lin.toNat ∧
    ∀ i, i < len → (peek m.ram (lin + BitVec.ofNat 64 i)).isSome
  StoreSafe lin len := Apart BootPT.area lin len
  dataReady_cs h := h.cs
  dataReady_lma h := h.machine.lma
  dataReady_debug h := ⟨h.debug⟩
  dataReady_cpl h := by rw [h.priv]; decide
  dataReady_smrr h := h.machine.env.smrr _
  dataReady_oracle h _ := h.transfer_eq rfl rfl
  modelReady_dataReady h := h
  dataReady_of_fixedPart h eq he := h.transfer_eq eq he
  modelReady_segments h := h.seg
  modelReady_memStore lin _ v h _ safe eq he :=
    SlotCore.transfer h eq (by rw [he]; exact bus_store_frame _ lin v safe)
  alignmentOff h := h.machine.align
  canonical h lin count hp hi ignore := by
    change lin.toNat + count ≤ 2^30 at hi
    exact h.machine.canonical_low lin count hp (by omega) ignore
  lass h := h.machine.lass
  accessible_present h i hi := by rw [bus_present]; exact h.2 i hi
  accessible_write a b h := ⟨h.1, fun i hi => bus_grows _ a b _ (h.2 i hi)⟩
  read_write_self m lin len b _ low i hi := by
    change lin.toNat + len ≤ 2^30 at low
    rw [bus_byte _ _ (BusMemory.off_status low hi), (bus_put _ _ _).1, peek_write,
      ite_eq_left rfl]
  read_write_offset m a p b h :=
    bus_away m a b p (fun he => h (congrArg (fun x : Addr => x.toNat % 4096) he.symm))
  translate h l access count hn hp _ ns _ cpl hi mem :=
    h.low_access l access count hn hp ns cpl mem.1 hi

scoped instance (priority := high) stackModel [inst : Bindings] : StackModel Uart.Bus where
  modelReady_stack h := h.stack
  dataReady_cet h := by
    change SlotCore inst _ at h
    rw [h.machine.cr4]
    exact ⟨rfl⟩
  translateStack h l n count pos le shadow implicitMode cpl low acc := by
    change SlotCore inst _ at h
    apply DataModel.translate h l .Memory_Write n count pos le shadow implicitMode _ low acc
    rw [cpl,h.rpl,h.priv]; rfl

end Kernel.Proofs.Direct.Schedule.SlotMem
