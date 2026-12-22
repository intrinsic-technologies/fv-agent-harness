import Kernel.Proofs.FxStateMemory

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 180000
set_option backward.isDefEq.lazyWhnfCore false

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ] {s : X86.State σ} {seg : Segment} {a : Addr}

theorem write80 (h : DataModel.DataReady s) (hs : SegAccess seg a a)
    (hr : DataWritable s a 10) (v : BitVec 80) :
    (Logical_Mem_Write (size := 80) seg a v .Normal_Alignment false false .Memory_Type_Unknown false).run s =
      (.ok (), (Operand.mem a : Operand 80).write (dataAccess s "store") v) := by
  have ht : DataModel.DataReady (probe s) := DataModel.dataReady_oracle h _
  have hm : In64BitMode s :=
    in64BitMode_of_flatCode64 (DataModel.dataReady_cs h) (DataModel.dataReady_lma h)
  have flat := DataModel.dataReady_cs ht
  have lma := DataModel.dataReady_lma ht
  obtain ⟨b,hb⟩ := hs.null
  have hl := translateLogicalToLinear_run_of_checks (probe s)
    { (logicalAddressFromOracle s.oracle seg s.CPL a).1 with num_bytes := 10 }
    a flat lma (hs.linear _ _ flat lma) hs.system hs.code b hb
    (DataModel.alignmentOff ht) (DataModel.lass ht) (DataModel.canonical ht a 10 (by decide) hr.low)
    .Normal_Alignment (by change (0 : Int) < 10; decide) (AlignmentOk.normal _ _)
  obtain ⟨p,htr,hid⟩ := DataModel.translate ht (accessLinear s seg a a 80) .Memory_Write 10
    rfl (by decide) (by decide) rfl rfl rfl hr.low hr.mem
  have hp := physicalMemWrite_run 80 (by decide) hid v (probe s) (DataModel.dataReady_smrr ht)
    (DataModel.accessible_present hr.mem)
  unfold Logical_Mem_Write
  rw [accelerated_eq_self]
  unfold Logical_Mem_Write.source
  simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
  rw [specM_bind_run _ _ (checkWritePermission_run_of_mode _ _ hm)]
  refine (specM_bind_run _ _ (createLogicalAddress_run80 s seg a)).trans ?_
  refine (specM_bind_run _ _ (show (get : Runtime.SpecM X86.Exception (X86.State σ)
      (X86.State σ)).run (probe s) = (.ok (probe s), probe s) from rfl)).trans ?_
  refine (specM_bind_run _ _ hl).trans ?_
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ (checkDataWriteBreakpoint_run _ _ _
    (DataModel.dataReady_debug ht))).trans ?_
  refine (specM_bind_run _ _ htr).trans ?_
  exact hp

end Kernel.Proofs.Direct.FxState
