import Kernel.Proofs.PrepRamUserInstrLods

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.maxSteps 450

variable {i : Fin 16} {s : BusCpu} {a : Int} {n : Nat} {c : Instruction_Context}

def advanceBoth (a : Int) (n : Nat) : Walk.Action Unit := do
  let k ← Std.Integer.Positive_Divide n 8
  directed k fun step => do
    addSI a step
    addDI a step

def stepBoth (s : BusCpu) (a : Int) (k : Int) : BusCpu :=
  stepDI (stepSI s a k) a k

theorem advanceBoth_run (s : BusCpu) (ha : AddressSize a) (n : Nat) :
    (advanceBoth a n).run s = (.ok (),stepBoth s a (delta s.RFLAGS n)) := by
  unfold advanceBoth
  rw [specM_bind_run _ _ (divide n s),directed_run s n,
      specM_bind_run _ _ (addSI_run s ha _)]
  exact addDI_run _ ha _

variable [inst : Bindings]

noncomputable def moveTail (seg : Segment) (off : Addr) (a : Int) (n : Nat) (v : BitVec n) :
    Walk.Action Unit := do
  Logical_Mem_Write (size := n) seg off v .Normal_Alignment false false .Memory_Type_Unknown false
  advanceBoth a n

theorem moveTail_run {seg : Segment} {off addr : Addr}
    (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (hs : SegmentOK seg off addr)
    (ha : AddressSize a) (w : Size n) (v : BitVec n) :
    Iteration i s (moveTail seg off a n v) := by
  unfold moveTail
  rcases UserAccess.write h holes backed hs w.width v .Normal_Alignment false false
    .Memory_Type_Unknown false with ⟨e,err,bad⟩ | ⟨ops,conf,good⟩
  · refine ⟨_,_,fault_sound s err i,?_⟩
    intro z vz
    have run := bad z vz
    obtain ⟨_,_,_,_,rfl⟩ := vz
    exact specM_bind_run_error _ _ run
  · refine ⟨.ok (),((stored s ops).index 6 a (delta s.RFLAGS n)).index 7 a (delta s.RFLAGS n),
      ⟨(fun _ he => nomatch he),.refl _,conf⟩,?_⟩
    intro z vz
    refine (specM_bind_run _ _ (good z vz)).trans ?_
    rw [advanceBoth_run _ ha n,← stored_apply vz ops,flags_apply,stepBoth,si_apply,di_apply]
    rfl

theorem moveHead (mode : In64BitMode s) (ctx : c.is_mode64 = true)
    (ha : AddressSize a) (w : Size n) :
    (Instructions.Operations.MOV_STRING a n c).run s =
      (Logical_Mem_Read (effSegment c s.DS) (offset a (rsi.read s)) n .Memory_Read
        .Normal_Alignment false >>=
        moveTail (nullDataSegment s.ES) (offset a (rdi.read s)) a n).run s := by
  unfold Instructions.Operations.MOV_STRING
  simp only [assert_of_true ha.valid,assert_of_true w.valid,pure_bind]
  rw [specM_bind_run _ _ (get_run s),getEffectiveSegment_run_eff c s.DS ctx]
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ mode).trans ?_
  simp only [↓reduceIte]
  rw [specM_bind_run _ _ (get_run s)]
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ (rsi_run s)).trans ?_
  refine (specM_bind_run _ _ (extend_run s ha _)).trans ?_
  refine (specM_bind_run _ _ (rdi_run s)).trans ?_
  refine (specM_bind_run _ _ (extend_run s ha _)).trans ?_
  unfold moveTail advanceBoth directed addSI
  simp only [bind_assoc]
  rfl

theorem movs {addr : Addr} (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (es : Role s.ES false)
    (ctx : c.is_mode64 = true) (hs : SegmentOK (effSegment c s.DS) (offset a (rsi.read s)) addr)
    (ha : AddressSize a) (w : Size n) :
    Iteration i s (Instructions.Operations.MOV_STRING a n c) := by
  refine Iteration.congr ?_ (Iteration.load h holes backed hs w
    (moveTail (nullDataSegment s.ES) (offset a (rdi.read s)) a n) ?_)
  · intro z vz
    have hw := variantHardware h vz
    have mode : In64BitMode z := in64BitMode_of_flatCode64 hw.flat hw.machine.lma
    obtain ⟨_,_,_,_,rfl⟩ := vz
    exact moveHead mode ctx ha w
  intro v
  have hw : UserState.Hardware inst i (dataAccess s "load") := h.transfer rfl (Frame.refl _)
  exact moveTail_run hw holes backed (es_segment s es _) ha w v

end Kernel.Proofs.Direct.UserInstr.Strings
