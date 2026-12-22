import Kernel.Proofs.FxStateMemory
import Kernel.Proofs.FxStateTags
import X86Proofs.Program.ReadWrite.Sse
import Kernel.Proofs.FxStateImage

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 4096
set_option backward.isDefEq.lazyWhnfCore false

variable {σ : Type}

def stStep (v : Operands) (i : Int) (s : X86.State σ) : X86.State σ :=
  let r := fswTop s.FP87_Status + BitVec.ofInt 3 i
  {dataAccess s "load" with
    FP87_Tag_Word := ftwSet s.FP87_Tag_Word r (x87Tag (v.st i.toNat))
    FP87 := fprSet s.FP87 r (v.st i.toNat)}

def xmReg (i : Int) : Fin 32 := ⟨i.toNat % 32, Nat.mod_lt _ (by decide)⟩

def xmmStep (v : Operands) (i : Int) (s : X86.State σ) : X86.State σ :=
  {dataAccess s "load" with
    ZMM := Vector.set s.ZMM (xmReg i) (xmmMerge (v.xmm i.toNat) s.ZMM[xmReg i])}

def stResult (v : Operands) (s : X86.State σ) : X86.State σ :=
  (Runtime.intRange 0 7).foldl (fun t i => stStep v i t) s

def xmmResult (v : Operands) (s : X86.State σ) : X86.State σ :=
  (Runtime.intRange 0 15).foldl (fun t i => xmmStep v i t) s

theorem xmmStep_fixed (v : Operands) (i : Int) (s : X86.State σ) :
    fixedPart (xmmStep v i s) = fixedPart s := by
  simp only [fixedPart, xmmStep, dataAccess, beforeFetch, resetStepFields]
  rw [zmm_map_xmmClear_write]

theorem xmm_write (s : X86.State σ) (i : Int) (hi : 0 ≤ i ∧ i ≤ 15) (value : BitVec 128) :
    (XMM_write i value).run s =
      (.ok (),{s with ZMM := Vector.set s.ZMM (xmReg i) (xmmMerge value s.ZMM[xmReg i])}) := by
  have h : i < 32 := by omega
  have hh : i.toNat < 32 := by omega
  simp [XMM_write, ZMM.get, ZMM.set, x86_runtime, hi.1, h, xmReg, Nat.mod_eq_of_lt hh, xmmMerge]
  rfl

variable [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s : X86.State σ} {base : Addr} {seg : Segment} {v : Operands}

noncomputable def stBody (seg : Segment) (base : Addr) (i : Int) (_ : PUnit) :
    Runtime.SpecM X86.Exception (X86.State σ) (ForInStep PUnit) := do
  ST_write i (← Logical_Mem_Read seg (← Calculate_Offset base (32+i*16) 64)
    80 .Memory_Read .Normal_Alignment false)
  pure (.yield ())

noncomputable def xmmBody (seg : Segment) (base : Addr) (i : Int) (_ : PUnit) :
    Runtime.SpecM X86.Exception (X86.State σ) (ForInStep PUnit) := do
  XMM_write i (← Logical_Mem_Read seg (← Calculate_Offset base (160+i*16) 64)
    128 .Memory_Read .Normal_Alignment false)
  pure (.yield ())

theorem st_run (h : Mapping s seg base) (image : Loaded s.external base v) :
    (forIn (Runtime.intRange 0 7) PUnit.unit (stBody seg base)).run s =
      (.ok PUnit.unit, stResult v s) := by
  refine specM_forIn_foldl_run _ _ (stStep v) (fun t => Mapping t seg base ∧
    Loaded t.external base v) s ⟨h,image⟩ ?_ ?_
  · intro i hi t ht
    have k := in_loop hi
    have off : (32+i*16 : Int) = ((32+i.toNat*16 : Nat) : Int) := by omega
    have rd := ht.1.read (32+i.toNat*16) (by decide) (by omega) (ht.2.st i.toNat (by omega))
    unfold stBody
    simp only [offset64, off, BitVec.ofInt_natCast, liftM_ok, pure_bind]
    refine (specM_bind_run _ _ rd).trans ?_
    refine (specM_bind_run _ _ (stWrite_run' _ _ (by omega) _)).trans ?_
    rfl
  · intro i _ t ht
    exact ⟨ht.1.transfer rfl rfl,ht.2⟩

theorem xmm_run (h : Mapping s seg base) (image : Loaded s.external base v) :
    (forIn (Runtime.intRange 0 15) PUnit.unit (xmmBody seg base)).run s =
      (.ok PUnit.unit, xmmResult v s) := by
  refine specM_forIn_foldl_run _ _ (xmmStep v) (fun t => Mapping t seg base ∧
    Loaded t.external base v) s ⟨h,image⟩ ?_ ?_
  · intro i hi t ht
    have k := in_loop hi
    have off : (160+i*16 : Int) = ((160+i.toNat*16 : Nat) : Int) := by omega
    have rd := ht.1.read (160+i.toNat*16) (by decide) (by omega) (ht.2.xmm i.toNat (by omega))
    unfold xmmBody
    simp only [offset64, off, BitVec.ofInt_natCast, liftM_ok, pure_bind]
    refine (specM_bind_run _ _ rd).trans ?_
    refine (specM_bind_run _ _ (xmm_write _ i k _)).trans ?_
    rfl
  · intro i _ t ht
    exact ⟨ht.1.transfer (xmmStep_fixed v i t) rfl,ht.2⟩

end Kernel.Proofs.Direct.FxState
