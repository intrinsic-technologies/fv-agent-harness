import Kernel.Proofs.FxStatePlan

namespace Kernel.Proofs.Direct.FxState.Save
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000
set_option backward.isDefEq.lazyWhnfCore false

private theorem padding_zero :
    (Runtime.intRange 0 7).foldl (fun (p : BitVec 392) i =>
      Runtime.assignSlice p (i*49) 49 0) 0 = 0 := by decide +kernel

variable {σ : Type} [PhysicalMemory σ] [inst : Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s : X86.State σ} {seg : Segment} {a : Addr}

noncomputable def probeFirst (s : X86.State σ) (seg : Segment) (a : Addr) :=
  accessLinear s seg a a 128

noncomputable def probeLast (s : X86.State σ) (seg : Segment) (a : Addr) :=
  accessLinear (probe s) seg (a+415#64) (a+415#64) 8

theorem plan_run (h : Mapping s seg a) (align : a.toNat % 16 = 0)
    (env : Canonical inst σ) (osfx : s.CR4.extractLsb' 9 1 = 1) :
    (Emulate_FXSAVE_Write_Plan true seg a 64).run s =
      (.ok (probeFirst s seg a, probeLast s seg a,reserved,0,3,order),probe (probe s)) := by
  have hm : In64BitMode s :=
    in64BitMode_of_flatCode64 (DataModel.dataReady_cs h.ready) (DataModel.dataReady_lma h.ready)
  let u := probe (probe s)
  have enabled : X86.CR4.OSFXSR.run u = (.ok 1#1,u) := by
    change (Except.ok (s.CR4.extractLsb' 9 1),u) = _
    rw [osfx]
    rfl
  unfold Emulate_FXSAVE_Write_Plan
  spec_bind_rfl
  refine (specM_bind_run _ _ hm).trans ?_
  spec_bind_rfl
  refine (specM_bind_run _ _ (initial_run h align)).trans ?_
  refine (specM_bind_run _ _ (reserve_header u a env)).trans ?_
  have z : (X86.Helpers.Std.Bits.Zero 392 : Runtime.SpecM X86.Exception (X86.State σ) _).run u =
      (.ok (0 : BitVec 392),u) := rfl
  refine (specM_bind_run _ _ z).trans ?_
  refine (specM_bind_run _ _ (specM_forIn_run _ _ (fun i (p : BitVec 392) =>
    Runtime.assignSlice p (i*49) 49 0) u _ ?body)).trans ?_
  case body =>
    intro i _ p
    refine (specM_bind_run _ _ (reserve_slot u a _ env)).trans ?_
    rfl
  · rw [padding_zero]
    refine (specM_bind_run _ _ enabled).trans ?_
    simp only [pure_bind]
    refine (specM_bind_run _ _ (order_run u a a env)).trans ?_
    rfl

end Kernel.Proofs.Direct.FxState.Save
