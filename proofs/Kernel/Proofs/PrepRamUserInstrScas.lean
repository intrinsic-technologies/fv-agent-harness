import Kernel.Proofs.PrepRamUserInstrLods
import X86Proofs.Instructions.Cmp.Operation

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.maxSteps 450

variable {i : Fin 16} {s : BusCpu} {a : Int} {n : Nat}

def scanTail (a : Int) (n : Nat) (x y : BitVec n) : Walk.Action Unit := do
  let k ← Std.Integer.Positive_Divide n 8
  directed k fun step => do
    addDI a step
    Instructions.Operations.CMP n x y

def scanned (s : BusCpu) (a : Int) (x y : BitVec n) : BusCpu :=
  setFlags (stepDI s a (delta s.RFLAGS n)) (cmpSpec x y)

theorem scanTail_run (s : BusCpu) (ha : AddressSize a) (w : Size n) (x y : BitVec n) :
    (scanTail a n x y).run s = (.ok (),scanned s a x y) := by
  unfold scanTail
  rw [specM_bind_run _ _ (divide n s),directed_run s n,
      specM_bind_run _ _ (addDI_run s ha _)]
  exact cmp_operation _ n w x y

variable [inst : Bindings]

theorem scanHead (mode : In64BitMode s) (ha : AddressSize a) (w : Size n)
    (c : Instruction_Context) :
    (Instructions.Operations.SCAN_STRING a n c).run s =
      (Logical_Mem_Read (nullDataSegment s.ES) (offset a (rdi.read s)) n
        .Memory_Read .Normal_Alignment false >>=
        scanTail a n ((Operand.reg 0 : Operand n).read s)).run s := by
  unfold Instructions.Operations.SCAN_STRING scanTail Instructions.Operations.CMP
  simp only [assert_of_true ha.valid,assert_of_true w.valid,pure_bind]
  refine (specM_bind_run _ _ mode).trans ?_
  simp only [↓reduceIte]
  rw [specM_bind_run _ _ (get_run s)]
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ (rdi_run s)).trans ?_
  refine (specM_bind_run _ _ (extend_run s ha _)).trans ?_
  refine (specM_bind_run _ _ (rax_run s)).trans ?_
  have hn : (n : Int) ≤ 64 := by unfold Size at w; omega
  rw [bitSliceGet_zero (N := (n : Int)) (by omega) hn]
  simp only [directed,addDI,bind_assoc]
  rfl

theorem scas (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (es : Role s.ES false)
    (ha : AddressSize a) (w : Size n) (c : Instruction_Context) :
    Iteration i s (Instructions.Operations.SCAN_STRING a n c) := by
  let x := (Operand.reg 0 : Operand n).read s
  refine Iteration.congr ?_ (Iteration.load h holes backed
    (es_segment s es (offset a (rdi.read s))) w (scanTail a n x) ?_)
  · intro z vz
    have hw := variantHardware h vz
    have mode : In64BitMode z := in64BitMode_of_flatCode64 hw.flat hw.machine.lma
    obtain ⟨_,_,_,_,rfl⟩ := vz
    exact scanHead mode ha w c
  intro y
  let d := initial (dataAccess s "load")
  refine ⟨.ok (), (d.index 7 a (delta d.flags n)).status (cmpSpec x y),
    ⟨(fun _ he => nomatch he),.status _ (cmpSpec x y),fun _ hx => (List.not_mem_nil hx).elim⟩,?_⟩
  intro z vz
  rw [scanTail_run _ ha w x y]
  conv => lhs; rw [← initial_apply vz,scanned,flags_apply,di_apply,status_apply]

end Kernel.Proofs.Direct.UserInstr.Strings
