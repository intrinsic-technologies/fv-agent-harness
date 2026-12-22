import Kernel.Proofs.PrepRamUserInstrCompare
import Kernel.Proofs.PrepRamUserInstrMovs
import X86Proofs.Instructions.Cmp.Operation

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.maxSteps 450

variable {i : Fin 16} {s : BusCpu} {n : Nat} {a : Int} {c : Instruction_Context}

theorem addressSize (c : Instruction_Context) : AddressSize (scanAddressSize c) := by
  unfold scanAddressSize
  split
  · exact .inl rfl
  · exact .inr rfl

def compareTail (a : Int) (n : Nat) (x y : BitVec n) : Walk.Action Unit := do
  Instructions.Operations.CMP n x y
  directed ↑(n/8 : Nat) fun step => do
    addSI a step
    addDI a step

def compared (s : BusCpu) (a : Int) (x y : BitVec n) : BusCpu :=
  let t := setFlags s (cmpSpec x y)
  stepBoth t a (delta t.RFLAGS n)

theorem compareTail_run (s : BusCpu) (ha : AddressSize a) (w : Size n) (x y : BitVec n) :
    (compareTail a n x y).run s = (.ok (),compared s a x y) := by
  unfold compareTail
  rw [specM_bind_run _ _ (cmp_operation s n w x y),
      directed_run _ n,specM_bind_run _ _ (addSI_run _ ha _)]
  exact addDI_run _ ha _

theorem compareTail_step (s : BusCpu) (i : Fin 16) (ha : AddressSize a)
    (w : Size n) (x y : BitVec n) : Iteration i s (compareTail a n x y) := by
  let d := (initial s).status (cmpSpec x y)
  refine ⟨.ok (), (d.index 6 a (delta d.flags n)).index 7 a (delta d.flags n),
    ⟨(fun _ he => nomatch he),.status _ (cmpSpec x y),fun _ hx => (List.not_mem_nil hx).elim⟩,?_⟩
  intro z vz
  rw [compareTail_run _ ha w x y]
  conv => lhs; rw [← initial_apply vz,compared,stepBoth,status_apply,flags_apply,si_apply,di_apply]

variable [inst : Bindings]

theorem compareHead (mode : In64BitMode s) (hf : SourceFirst inst) (ctx : c.is_mode64 = true)
    (w : Size n) :
    (Instructions.Operations.COMPARE_STRING n c).run s =
      (Logical_Mem_Read (effSegment c s.DS) (offset (scanAddressSize c) (rsi.read s)) n
        .Memory_Read .Normal_Alignment false >>= fun x =>
        Logical_Mem_Read (nullDataSegment s.ES) (offset (scanAddressSize c) (rdi.read s)) n
          .Memory_Read .Normal_Alignment false >>= compareTail (scanAddressSize c) n x).run s := by
  have ha := addressSize c
  unfold Instructions.Operations.COMPARE_STRING
  rw [assert_of_true w.valid,pure_bind,specM_bind_run _ _ (addressSize_scan c ctx s),
      specM_bind_run _ _ (get_run s),getEffectiveSegment_run_eff c s.DS ctx]
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ mode).trans ?_
  simp only [↓reduceIte,assert_of_true ha.le,assert_of_true ha.ge,pure_bind]
  rw [specM_bind_run _ _ (get_run s)]
  refine (specM_bind_run _ _ rfl).trans ?_
  simp only [bind_assoc,pure_bind]
  refine (specM_bind_run _ _ (rsi_run s)).trans ?_
  refine (specM_bind_run _ _ (extend_run s ha _)).trans ?_
  refine (specM_bind_run _ _ (rdi_run s)).trans ?_
  refine (specM_bind_run _ _ (extend_run s ha _)).trans ?_
  rw [hf.pair w]
  unfold compareTail directed addSI addDI
  simp only [stdPositiveDivide_eq_pure (by omega : 0 ≤ (n : Int)) (by decide : (0 : Int) < 8),
    show (n : Int) / 8 = (↑(n/8 : Nat) : Int) by omega,
    bind_assoc,pure_bind]
  rfl

theorem cmps {addr : Addr} (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (es : Role s.ES false)
    (hf : SourceFirst inst) (ctx : c.is_mode64 = true)
    (hs : SegmentOK (effSegment c s.DS) (offset (scanAddressSize c) (rsi.read s)) addr)
    (w : Size n) : Iteration i s (Instructions.Operations.COMPARE_STRING n c) := by
  let dst := offset (scanAddressSize c) (rdi.read s)
  refine Iteration.congr ?_ (Iteration.load h holes backed hs w
    (fun x => Logical_Mem_Read (nullDataSegment s.ES) dst n .Memory_Read .Normal_Alignment false
      >>= compareTail (scanAddressSize c) n x) ?_)
  · intro z vz
    have hw := variantHardware h vz
    have mode : In64BitMode z := in64BitMode_of_flatCode64 hw.flat hw.machine.lma
    obtain ⟨_,_,_,_,rfl⟩ := vz
    exact compareHead mode hf ctx w
  intro x
  have hw : UserState.Hardware inst i (dataAccess s "load") := h.transfer rfl (Frame.refl _)
  exact Iteration.load hw holes backed (es_segment s es dst) w _
    (fun y => compareTail_step _ i (addressSize c) w x y)

end Kernel.Proofs.Direct.UserInstr.Strings
