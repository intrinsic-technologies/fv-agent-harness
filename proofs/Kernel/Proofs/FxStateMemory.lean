import Kernel.Proofs.Memory
import X86Proofs.Step.Memory

namespace Kernel.Proofs.Direct.FxState

open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 175000
set_option backward.isDefEq.lazyWhnfCore false

theorem offset64 (base : Addr) (d : Int) :
    Calculate_Offset base d 64 = .ok (base + BitVec.ofInt 64 d) := by
  change Except.ok (BitVec.ofNat 64 ((base + BitVec.ofInt 64 d).extractLsb' 0 64).toNat) = _
  have e (a : BitVec 64) : BitVec.ofNat 64 (a.extractLsb' 0 64).toNat = a := by simp
  exact congrArg Except.ok (e _)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]

abbrev probe (s : X86.State σ) : X86.State σ := {s with oracle := oracleSkip s.oracle 464}

variable {s t : X86.State σ} {seg : Segment} {a base : Addr} {n : Nat}

private theorem linear (h : DataModel.DataReady s) (hs : SegAccess seg a a)
    (hp : 0 < n / 8) (low : a.toNat + n/8 ≤ memoryLimit σ) :
    (Translate_Logical_To_Linear
      { (logicalAddressFromOracle s.oracle seg s.CPL a).1 with num_bytes := (n / 8 : Nat) }
      .Normal_Alignment (probe s).CS false).run (probe s) =
        (.ok (accessLinear s seg a a n),probe s) := by
  have ht : DataModel.DataReady (probe s) := DataModel.dataReady_oracle h _
  have flat := DataModel.dataReady_cs ht
  have lma := DataModel.dataReady_lma ht
  obtain ⟨b,hb⟩ := hs.null
  exact translateLogicalToLinear_run_of_checks (probe s)
    { (logicalAddressFromOracle s.oracle seg s.CPL a).1 with num_bytes := (n / 8 : Nat) }
    a flat lma (hs.linear _ _ flat lma) hs.system hs.code b hb
    (DataModel.alignmentOff ht) (DataModel.lass ht) (DataModel.canonical ht a (n/8) hp low)
    .Normal_Alignment (by change (0 : Int) < ((n/8 : Nat) : Int); omega) (AlignmentOk.normal _ _)

theorem check_byte (h : DataModel.DataReady s) (hs : SegAccess seg a a)
    (hr : DataReadable s a 1) :
    (Check_Logical_Address_Is_Readable seg a 8).run s = (.ok (),probe s) := by
  have ht : DataModel.DataReady (probe s) := DataModel.dataReady_oracle h _
  have hm : In64BitMode s :=
    in64BitMode_of_flatCode64 (DataModel.dataReady_cs h) (DataModel.dataReady_lma h)
  have hl := linear (n := 8) h hs (by decide) hr.low
  obtain ⟨_,htr,_⟩ := DataModel.translate ht (accessLinear s seg a a 8) .Memory_Read 1
    rfl (by decide) (by decide) rfl rfl rfl hr.low hr.mem
  unfold Check_Logical_Address_Is_Readable
  rw [specM_bind_run _ _ (checkReadPermission_run_of_mode _ _ hm)]
  spec_bind_rfl
  spec_bind_rfl!
  spec_bind_rfl
  refine (specM_bind_run _ _ (createLogicalAddress_run s seg a 8 (by decide))).trans ?_
  refine (specM_bind_run _ _ (show (get : Runtime.SpecM X86.Exception (X86.State σ)
      (X86.State σ)).run (probe s) = (.ok (probe s), probe s) from rfl)).trans ?_
  refine (specM_bind_run _ _ hl).trans ?_
  refine (specM_bind_run _ _ htr).trans ?_
  rfl

theorem read80 (h : DataModel.DataReady s) (hs : SegAccess seg a a)
    (hr : DataReadable s a 10) :
    (Logical_Mem_Read seg a 80 .Memory_Read .Normal_Alignment false).run s =
      (.ok (memLoad s.external a 80), dataAccess s "load") := by
  have ht : DataModel.DataReady (probe s) := DataModel.dataReady_oracle h _
  have hm : In64BitMode s :=
    in64BitMode_of_flatCode64 (DataModel.dataReady_cs h) (DataModel.dataReady_lma h)
  have hl := linear (n := 80) h hs (by decide) hr.low
  obtain ⟨p,htr,hid⟩ := DataModel.translate ht (accessLinear s seg a a 80) .Memory_Read 10
    rfl (by decide) (by decide) rfl rfl rfl hr.low hr.mem
  have hp := physicalMemRead_run 80 (by decide) hid (probe s) (DataModel.dataReady_smrr ht)
    (DataModel.accessible_present hr.mem)
  unfold Logical_Mem_Read
  rw [accelerated_eq_self]
  unfold Logical_Mem_Read.source
  simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
  rw [specM_bind_run _ _ (checkReadPermission_run_of_mode _ _ hm)]
  refine (specM_bind_run _ _ (createLogicalAddress_run80 s seg a)).trans ?_
  refine (specM_bind_run _ _ (show (get : Runtime.SpecM X86.Exception (X86.State σ)
      (X86.State σ)).run (probe s) = (.ok (probe s), probe s) from rfl)).trans ?_
  refine (specM_bind_run _ _ hl).trans ?_
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ (checkDataReadBreakpoint_run _ _ _
    (DataModel.dataReady_debug ht))).trans ?_
  refine (specM_bind_run _ _ htr).trans ?_
  exact hp

structure Mapping (s : X86.State σ) (seg : Segment) (base : Addr) : Prop where
  ready : DataModel.DataReady s
  flat : ∀ a, SegAccess seg a a
  readable : ∀ d n : Nat, d+n ≤ 512 → DataReadable s (base + BitVec.ofNat 64 d) n

theorem Mapping.transfer (h : Mapping s seg base) (fixed : fixedPart t = fixedPart s)
    (mem : t.external = s.external) : Mapping t seg base :=
  ⟨DataModel.dataReady_of_fixedPart h.ready fixed mem,h.flat,
   fun i k hi => (h.readable i k hi).of_external_eq mem⟩

theorem Mapping.last (h : Mapping s seg base) :
    (Check_Logical_Address_Is_Readable seg (base + 511#64) 8).run s = (.ok (),probe s) :=
  check_byte h.ready (h.flat _) (h.readable 511 1 (by decide))

theorem Mapping.read (h : Mapping s seg base) (d : Nat) {v : BitVec n}
    (width : n = 32 ∨ n = 64 ∨ n = 80 ∨ n = 128) (fits : d + n/8 ≤ 512)
    (value : memLoad s.external (base + BitVec.ofNat 64 d) n = v) :
    (Logical_Mem_Read seg (base + BitVec.ofNat 64 d) n .Memory_Read .Normal_Alignment false).run s =
      (.ok v, dataAccess s "load") := by
  subst v
  have hr := h.readable d (n/8) fits
  by_cases hn : n = 80
  · subst n
    exact read80 h.ready (h.flat _) hr
  · exact logicalMemRead_run_seg_align _ h.ready _ _ _ (h.flat _) n (by omega)
      .Memory_Read (.inl rfl) .Normal_Alignment (AlignmentOk.normal _ _) hr.low hr.mem

end Kernel.Proofs.Direct.FxState
