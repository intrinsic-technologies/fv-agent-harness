import Kernel.Proofs.FxStateMemory

namespace Kernel.Proofs.Direct.FxState.Save
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option backward.isDefEq.lazyWhnfCore false

def reserved : BitVec 48 := 0x800000000000

def order : BitVec 216 := 0x8e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040

theorem source_order : Emulate_FXSAVE_Source_Order = .ok order := by
  have hp : Emulate_FXSAVE_Source_Order.toOption = some order := by decide +kernel
  cases h : Emulate_FXSAVE_Source_Order with
  | error e => rw [h] at hp; contradiction
  | ok v =>
    rw [h] at hp
    exact congrArg Except.ok (Option.some.inj hp)

theorem order_at (i : Fin 36) :
    Runtime.Unsigned (Runtime.BitSlice.get order ((i.val : Int)*6) 6) = (i.val : Int) := by
  revert i
  decide +kernel

variable {σ : Type} [inst : Bindings]

def Canonical (inst : Bindings) (σ : Type) : Prop :=
  inst.fxsave (σ := σ) = canonicalFxsaveBindings

theorem reserve_header (s : X86.State σ) (a : Addr) (env : Canonical inst σ) :
    (Select_FXSAVE_Reserved_Header true a).run s = (.ok reserved,s) := by
  change (@Select_FXSAVE_Reserved_Header σ (inst.fxsave (σ := σ)).reservedHeader true a).run s = _
  unfold Canonical at env
  rw [env]
  rfl

theorem reserve_slot (s : X86.State σ) (a : Addr) (r : BitVec 3) (env : Canonical inst σ) :
    (Select_FXSAVE_Reserved_Slot true a r).run s = (.ok 0#49,s) := by
  change (@Select_FXSAVE_Reserved_Slot σ (inst.fxsave (σ := σ)).reservedSlot true a r).run s = _
  unfold Canonical at env
  rw [env]
  rfl

theorem schedule (s : X86.State σ) (a : Addr) (env : Canonical inst σ) :
    (Select_FXSAVE_Schedule_Domain true a).run s = (.ok false,s) := by
  change (@Select_FXSAVE_Schedule_Domain σ (inst.fxsave (σ := σ)).scheduleDomain true a).run s = _
  unfold Canonical at env
  rw [env]
  rfl

theorem order_run (s : X86.State σ) (a base : Addr) (env : Canonical inst σ) :
    (Emulate_FXSAVE_Write_Order true a base 64 reserved 0).run s = (.ok order,s) := by
  unfold Emulate_FXSAVE_Write_Order
  spec_bind_rfl
  refine (specM_bind_run _ _ (liftM_run_of_ok source_order _)).trans ?_
  refine (specM_bind_run _ _ (schedule s a env)).trans ?_
  rfl

variable [PhysicalMemory σ] [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ] {s : X86.State σ} {seg : Segment} {a : Addr}

theorem linear_run (h : DataModel.DataReady s) (hs : SegAccess seg a a)
    (n : Nat) (hp : 0 < n/8) (low : a.toNat + n/8 ≤ memoryLimit σ) :
    (Emulate_FXSAVE_Linear_Address
      { (logicalAddressFromOracle s.oracle seg s.CPL a).1 with num_bytes := (n / 8 : Nat) }).run
      (probe s) = (.ok (accessLinear s seg a a n,0),probe s) := by
  have ht : DataModel.DataReady (probe s) := DataModel.dataReady_oracle h _
  have lin := hs.linear (probe s) (probe s).CS (DataModel.dataReady_cs ht)
    (DataModel.dataReady_lma ht)
  have can := DataModel.canonical ht a (n/8) hp low
  have lass := DataModel.lass ht (accessLinear s seg a a n)
  unfold Emulate_FXSAVE_Linear_Address
  spec_bind_rfl
  refine (specM_bind_run _ _ lin).trans ?_
  refine (specM_bind_run _ _ (liftM_run_of_ok hs.system _)).trans ?_
  refine (specM_bind_run _ _ can).trans ?_
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  refine (specM_bind_run _ _ (specM_tryCatch_run _ _ (t := probe s)
    (value := ((),(0 : Int))) ?body)).trans ?_
  case body =>
    refine (specM_bind_run _ _ lass).trans ?_
    rfl
  · rfl

theorem initial_run (h : Mapping s seg a) (align : a.toNat % 16 = 0) :
    (Emulate_FXSAVE_Initial_Addresses true seg a 64).run s =
      (.ok (accessLinear s seg a a 128,
        accessLinear (probe s) seg (a+415#64) (a+415#64) 8),probe (probe s)) := by
  have hm : In64BitMode s :=
    in64BitMode_of_flatCode64 (DataModel.dataReady_cs h.ready) (DataModel.dataReady_lma h.ready)
  have ht : DataModel.DataReady (probe s) := DataModel.dataReady_oracle h.ready _
  have h2 : DataModel.DataReady (probe (probe s)) := DataModel.dataReady_oracle ht _
  have lo : a.toNat + 128/8 ≤ memoryLimit σ := by
    simpa using (h.readable 0 16 (by decide)).low
  have ac : Is_Aligned (n := 64) a 16 = .ok true := by
    rw [isAligned_eq a (by decide)]
    have e : (a.toNat : Int) % 16 = 0 := by omega
    simp [e]
  unfold Emulate_FXSAVE_Initial_Addresses
  spec_bind_rfl
  refine (specM_bind_run _ _ (checkWritePermission_run_of_mode s seg hm)).trans ?_
  refine (specM_bind_run _ _ (createLogicalAddress_run s seg a 128 (by decide))).trans ?_
  refine (specM_bind_run _ _ (linear_run h.ready (h.flat a) 128 (by decide) lo)).trans ?_
  refine (specM_bind_run _ _ (checkWritePermission_run_of_mode (probe s) seg
    (hm.of_cs_lma_eq rfl rfl))).trans ?_
  refine (specM_bind_run _ _ (liftM_run_of_ok (offset64 a 415) _)).trans ?_
  refine (specM_bind_run _ _ (createLogicalAddress_run (probe s) seg (a+415#64) 8 (by decide))).trans ?_
  refine (specM_bind_run _ _ (linear_run ht (h.flat (a+415#64)) 8 (by decide)
    (h.readable 415 1 (by decide)).low)).trans ?_
  refine (specM_bind_run _ _ (liftM_run_of_ok ac _)).trans ?_
  refine (specM_bind_run _ _ (DataModel.alignmentOff h2)).trans ?_
  rfl

end Kernel.Proofs.Direct.FxState.Save
